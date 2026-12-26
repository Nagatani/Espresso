use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ast::*;
use crate::bytecode::{ArrayBase, ArrayType, BuiltinId, ClassMeta, TypeTag};
use crate::diagnostic::Diagnostic;
use crate::exceptions;
use crate::functional;
use crate::parser::LOCK_CHECK;
use crate::span::Span;
use crate::types::{push_class_name, qualified_name, reset_tables, BuiltinClass, ElemType, SimpleElemType, Type};

mod closures;
mod flow;
mod boxing;
mod assign;
mod checks;
mod declared;
mod collections;
mod generics;
mod library;
mod signatures;
mod streams;
use boxing::{is_value_type, ArrayKind};
use checks::int_width;
use flow::{pattern_vars, stmt_completes, stmts_complete, SwitchCoverage};
use checks::OwnMethod;
use checks::is_statement_expr;
use generics::{type_params_in_scope, GenericDecl, SuperArgs};
use closures::{is_anon_class_name, AnonClass, AnonFrame, GenericSig};

#[derive(Debug, Clone)]
pub struct TypedProgram {
    pub functions: Vec<TypedFunction>,
    pub classes: Vec<ClassMeta>,
    pub global_count: u16,
    /// 基本型の static フィールドと、その型。初期化の前は 0 や false になる
    pub primitive_globals: Vec<(u16, ElemType)>,
    pub global_owner_class: Vec<Option<u16>>,
    /// func_id ごとの（所属クラス, static か）。ラムダなど、どのクラスにも属さない関数は `None`
    pub function_owners: Vec<Option<(u16, bool)>>,
    pub init_function: Option<u16>,
    pub entry_function: u16,
    pub global_labels: HashMap<u16, GlobalLabel>,
    /// 型引数を付けた型の番号から、元のクラスの番号を引く
    pub class_origins: Vec<u16>,
    /// （クラス, フィールド名）ごとの、書かれているとおりの型の名前（`Deque` など）
    pub field_classes: HashMap<(u16, String), String>,
    /// 本体のないメソッドの func_id
    pub abstract_methods: HashMap<(u16, String), u16>,
}

/// static フィールドやトップレベルの変数の、`NullPointerException` の説明での書き方
#[derive(Debug, Clone)]
pub struct GlobalLabel {
    /// `Main$P.count` や `this.count`
    pub shown: String,
    /// トップレベルの、static でない変数
    pub is_instance: bool,
    pub declared: Option<String>,
}

/// クラスファイルでの、引数の並び
#[derive(Debug, Clone, Default)]
pub struct JvmFrame {
    pub has_this: bool,
    pub is_method_ref: bool,
    /// enum のコンストラクタが受け取る、名前と番号
    pub hidden_params: u16,
    pub captures: Vec<JvmCapture>,
    pub params: Vec<JvmParam>,
}

#[derive(Debug, Clone)]
pub struct JvmCapture {
    pub is_this: bool,
    pub width: u16,
}

#[derive(Debug, Clone)]
pub struct JvmParam {
    /// `java.util.List` や `int[]`
    pub class_name: String,
    /// 変数の番号をいくつ使うか（`long` と `double` は2つ）
    pub width: u16,
    pub declared: Option<String>,
}

#[derive(Debug, Clone)]
pub struct TypedFunction {
    pub name: String,
    /// 引数の数（ラムダでは、捕捉した変数の数を含む）
    pub param_count: u8,
    /// ラムダが捕捉した変数の数。本体では `CAPTURE_SLOT_BASE + i` 番のスロットとして参照する
    pub capture_count: u8,
    pub local_count: u16,
    pub return_type: Type,
    pub body: Vec<TypedStmt>,
    pub frame: JvmFrame,
}

/// ラムダが捕捉した変数に、解析中だけ割り当てる仮のスロット番号の先頭
/// （捕捉する数は本体を解析し終えるまで決まらないため、コンパイル時に実際の番号へ付け替える）
pub const CAPTURE_SLOT_BASE: u16 = 0x8000;

#[derive(Debug, Clone)]
pub struct TypedStmt {
    pub kind: TypedStmtKind,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub enum TypedStmtKind {
    VarDecl {
        slot: u16,
        ty: Type,
        init: Option<TypedExpr>,
        /// クラスファイルで、変数の番号をいくつ使うか
        width: u16,
        /// 書かれているとおりの型の名前（`Deque` など）
        declared: Option<String>,
    },
    Block(Vec<TypedStmt>),
    ExprStmt(TypedExpr),
    If {
        cond: TypedExpr,
        then_branch: Box<TypedStmt>,
        else_branch: Option<Box<TypedStmt>>,
    },
    While {
        cond: TypedExpr,
        body: Box<TypedStmt>,
    },
    DoWhile {
        body: Box<TypedStmt>,
        cond: TypedExpr,
    },
    For {
        init: Vec<TypedStmt>,
        cond: Option<TypedExpr>,
        update: Vec<TypedExpr>,
        body: Box<TypedStmt>,
    },
    ForEach {
        /// `for (int x : list)` のように、`null` かもしれない要素を基本型として受け取る
        unboxes_item: bool,
        iterable: TypedExpr,
        is_list: bool,
        iter_slot: u16,
        idx_slot: u16,
        mod_slot: u16,
        item_slot: u16,
        body: Box<TypedStmt>,
    },
    Switch {
        selector: TypedExpr,
        selector_slot: u16,
        arms: Vec<TypedSwitchArm>,
        /// どの値でも、いずれかの case に入る
        exhaustive: bool,
    },
    TryCatch {
        try_body: Vec<TypedStmt>,
        catches: Vec<TypedCatch>,
        finally_body: Option<Vec<TypedStmt>>,
    },
    Throw(TypedExpr),
    Labeled {
        label: String,
        stmt: Box<TypedStmt>,
    },
    Break(Option<String>),
    Continue(Option<String>),
    Return(Option<TypedExpr>),
    Yield(TypedExpr),
    Empty,
}

#[derive(Debug, Clone)]
pub enum TypedPattern {
    Binding {
        tag: Option<TypeTag>,
        slot: Option<u16>,
    },
    Record {
        tag: TypeTag,
        components: Vec<TypedComponent>,
    },
}

/// `record` パターンの、1つの要素
#[derive(Debug, Clone)]
pub struct TypedComponent {
    pub field: u16,
    pub temp_slot: u16,
    /// 自分で書いたアクセサ。値はこれを呼んで取り出す
    pub accessor: Option<u16>,
    pub pattern: TypedPattern,
}

#[derive(Debug, Clone)]
pub enum TypedSwitchLabel {
    Expr(TypedExpr),
    Null,
    TypePattern {
        tag: TypeTag,
        binding_slot: u16,
        guard: Option<TypedExpr>,
        line: u32,
    },
    RecordPattern {
        pattern: TypedPattern,
        guard: Option<TypedExpr>,
        line: u32,
    },
    Default,
}

#[derive(Debug, Clone)]
pub struct TypedSwitchArm {
    pub labels: Vec<TypedSwitchLabel>,
    pub is_arrow: bool,
    pub body: Vec<TypedStmt>,
}

#[derive(Debug, Clone)]
pub struct TypedCatch {
    pub exception_type: String,
    pub var_slot: u16,
    pub body: Vec<TypedStmt>,
}

#[derive(Debug, Clone)]
pub struct TypedExpr {
    pub kind: TypedExprKind,
    pub ty: Type,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub enum TypedExprKind {
    IntLit(i32),
    LongLit(i64),
    FloatLit(f32),
    DoubleLit(f64),
    CharLit(u16),
    BoolLit(bool),
    StringLit(String),
    NullLit,
    LocalGet(u16),
    /// 変数の Stream を取り出し、変数のほうは使用済みにする
    TakeStream(u16),
    /// Stream の変数を、別の変数や引数に渡す（どちらかで使ったら、もう一方でも使えなくなる）
    ShareStream(u16),
    GlobalGet(u16),
    GlobalSet {
        slot: u16,
        value: Box<TypedExpr>,
    },
    /// 複合代入と `++` / `--`（`calc_ty` で計算し、式の型へ暗黙に縮小変換する）
    CompoundAssign {
        place: TypedPlace,
        op: BinaryOp,
        calc_ty: Type,
        value: Box<TypedExpr>,
        /// 対象が byte / short なら 8 / 16、それ以外は 0
        narrow_bits: u8,
        /// true なら、式の値は変更前の値になる
        is_postfix: bool,
    },
    IntToDouble(Box<TypedExpr>),
    DoubleToInt(Box<TypedExpr>),
    ConvertNum {
        expr: Box<TypedExpr>,
        from: Type,
        to: Type,
    },
    IntToByte(Box<TypedExpr>),
    IntToShort(Box<TypedExpr>),
    CharToInt(Box<TypedExpr>),
    IntToChar(Box<TypedExpr>),
    CheckCast {
        expr: Box<TypedExpr>,
        tag: TypeTag,
    },
    UnboxCheck(Box<TypedExpr>),
    InstanceOf {
        expr: Box<TypedExpr>,
        tag: TypeTag,
        binding_slot: Option<u16>,
    },
    InstanceOfRecord {
        expr: Box<TypedExpr>,
        temp_slot: u16,
        pattern: TypedPattern,
    },
    ToString(Box<TypedExpr>),
    Unary {
        op: UnaryOp,
        operand: Box<TypedExpr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<TypedExpr>,
        right: Box<TypedExpr>,
    },
    Assign {
        slot: u16,
        op: AssignOp,
        value: Box<TypedExpr>,
    },
    Update {
        slot: u16,
        op: UpdateOp,
        is_prefix: bool,
    },
    Ternary {
        cond: Box<TypedExpr>,
        then_expr: Box<TypedExpr>,
        else_expr: Box<TypedExpr>,
    },
    CallUser {
        func_id: u16,
        args: Vec<TypedExpr>,
    },
    CallBuiltin {
        builtin: BuiltinId,
        args: Vec<TypedExpr>,
    },
    CallNative {
        name: String,
        args: Vec<TypedExpr>,
    },
    NewArray {
        elem: ElemType,
        size: Box<TypedExpr>,
    },
    NewArray2D {
        elem: ElemType,
        rows: Box<TypedExpr>,
        cols: Box<TypedExpr>,
    },
    BuildArray(Vec<TypedExpr>),
    /// 作ったばかりの配列に、型を覚えさせる
    TagArray { array: Box<TypedExpr>, array_type: ArrayType },
    BuildList(Vec<TypedExpr>),
    BuildSet(Vec<TypedExpr>),
    BuildMap(Vec<TypedExpr>),
    ArrayGet {
        target: Box<TypedExpr>,
        index: Box<TypedExpr>,
    },
    ArraySet {
        target: Box<TypedExpr>,
        index: Box<TypedExpr>,
        value: Box<TypedExpr>,
    },
    ArrayLen(Box<TypedExpr>),
    NewObject {
        class_id: u16,
        ctor_func_id: u16,
        args: Vec<TypedExpr>,
        /// 匿名クラスが捕捉した外側の値（フィールド番号, 値）
        captures: Vec<(u16, TypedExpr)>,
    },
    GetField {
        target: Box<TypedExpr>,
        field_idx: u16,
    },
    SetField {
        target: Box<TypedExpr>,
        field_idx: u16,
        value: Box<TypedExpr>,
    },
    CallVirtual {
        receiver: Box<TypedExpr>,
        method_name: String,
        args: Vec<TypedExpr>,
        /// 呼び出し先がインターフェースの default メソッドなら、その func_id
        default_func: Option<u16>,
    },
    MakeClosure {
        func_id: u16,
        capture_slots: Vec<u16>,
    },
    CallClosure {
        callee: Box<TypedExpr>,
        args: Vec<TypedExpr>,
    },
    SwitchExpr {
        selector: Box<TypedExpr>,
        selector_slot: u16,
        arms: Vec<TypedSwitchExprArm>,
    },
}

/// 複合代入の対象
#[derive(Debug, Clone)]
pub enum TypedPlace {
    Local(u16),
    Global(u16),
    Field {
        target: Box<TypedExpr>,
        field_idx: u16,
    },
    Array {
        target: Box<TypedExpr>,
        index: Box<TypedExpr>,
    },
}

#[derive(Debug, Clone)]
pub struct TypedSwitchExprArm {
    pub labels: Vec<TypedSwitchLabel>,
    pub body: TypedSwitchExprBody,
}

#[derive(Debug, Clone)]
pub enum TypedSwitchExprBody {
    Expr(TypedExpr),
    Block(Vec<TypedStmt>),
}

#[derive(Debug, Clone)]
struct FieldInfo {
    name: String,
    idx: u16,
    ty: Type,
    narrow_bits: u8,
    /// `Integer` などのラッパー型（既定値は null）
    is_boxed: bool,
    /// 宣言したクラス
    owner: u16,
    is_final: bool,
    has_init: bool,
}

/// 自動で作られるアクセサと同じ、`return this.x;` だけのメソッドか
fn returns_own_field(m: &MethodDecl) -> bool {
    let [Stmt { kind: StmtKind::Return(Some(value)), .. }] = m.body.as_slice() else { return false };
    matches!(&value.kind, ExprKind::FieldAccess { target, name } if *name == m.name && matches!(target.kind, ExprKind::This))
}

#[derive(Debug, Clone)]
struct ClassMethodInfo {
    func_id: u16,
    params: Vec<Type>,
    is_varargs: bool,
    return_type: Type,
    /// 仮想呼び出しの表で使う名前（型引数を消した引数の型を含む）
    key: String,
    /// `Integer` などのラッパー型か型パラメータを返す（null になりうる）
    returns_boxed: bool,
    access: Access,
    throws: Vec<String>,
    is_abstract: bool,
    is_final: bool,
    generic: Option<Rc<GenericSig>>,
}

#[derive(Debug, Clone, Copy)]
struct GlobalVar {
    slot: u16,
    ty: Type,
    is_final: bool,
    narrow_bits: u8,
}

#[derive(Debug, Clone)]
struct CtorInfo {
    is_private: bool,
    func_id: u16,
    params: Vec<Type>,
    is_varargs: bool,
    throws: Vec<String>,
}

#[derive(Debug, Clone)]
struct ClassInfo {
    name: String,
    /// `Box<String>` のように型引数を当てはめたクラスの、元のクラスの番号（元のクラスなら自分）
    origin: u16,
    type_args: Vec<Type>,
    /// `extends` / `implements` に書かれた型引数を当てはめた親
    super_instances: Vec<u16>,
    parent: Option<u16>,
    interfaces: Vec<u16>,
    is_record: bool,
    is_enum: bool,
    is_interface: bool,
    is_abstract: bool,
    is_static_nested: bool,
    is_exception: bool,
    is_final: bool,
    is_comparable: bool,
    enclosing: Option<String>,
    /// 実装している標準の関数型インターフェース
    builtin_interfaces: Vec<String>,
    super_exception: Option<String>,
    fields: Vec<FieldInfo>,
    static_fields: HashMap<String, GlobalVar>,
    constructors: Vec<CtorInfo>,
    methods: HashMap<String, Vec<ClassMethodInfo>>,
    vtable_entries: Vec<(String, u16)>,
    static_methods: HashMap<String, Vec<ClassMethodInfo>>,
    private_fields: Vec<String>,
    nest_host: String,
    jvm_name: String,
    is_sealed: bool,
    permits: Vec<String>,
    type_param_count: usize,
}

#[derive(Debug, Clone)]
struct FuncSig {
    id: u16,
    params: Vec<Type>,
    param_boxed: Vec<bool>,
    enclosing_class: Option<String>,
    is_varargs: bool,
    return_type: Type,
    is_main_with_args: bool,
    throws: Vec<String>,
    generic: Option<Rc<GenericSig>>,
}

#[derive(Debug, Clone, Copy)]
struct LocalVar {
    slot: u16,
    ty: Type,
    is_final: bool,
    initialized: bool,
    reassigned: bool,
    captured: bool,
    boxed_int_group: Option<u32>,
    is_boxed: bool,
    narrow_bits: u8,
    generic_arg0: Option<Type>,
    /// `int` などの基本型として宣言した
    is_primitive: bool,
    /// `Object` 型と書いて宣言した
    is_declared_object: bool,
    /// 型パラメータを使えるところで宣言した変数なら、書かれている型の `written_types` での番号
    written: Option<u32>,
    /// 配列なら、`int[]` と `Integer[]` のどちらで宣言したか
    array_kind: Option<ArrayKind>,
    /// try の途中までで代入されたかもしれない
    maybe_assigned: bool,
    /// 定数式で初期化した final 変数なら、`constants` での番号
    constant: Option<u32>,
    /// 宣言した整数型の幅（`int_width`）
    int_width: u8,
    /// `List<? extends Number>` のように、要素を追加できない型で宣言した
    is_read_only: bool,
}

struct CaptureFrame {
    /// 匿名クラスを置き換えたラムダ式の外側
    is_class: bool,
    scopes: Vec<HashMap<String, LocalVar>>,
    /// （囲む関数でのスロット, 変数名）
    captures: Vec<(u16, String)>,
}

/// 複合代入・`++` / `--` の右辺
struct CompoundRhs {
    assign_op: AssignOp,
    op: BinaryOp,
    value: TypedExpr,
    is_update: bool,
    is_postfix: bool,
}

impl CompoundRhs {
    /// 単純代入なら `None`
    fn assign(op: AssignOp, value: &TypedExpr) -> Option<Self> {
        op.binary_op().map(|bin_op| Self {
            assign_op: op,
            op: bin_op,
            value: value.clone(),
            is_update: false,
            is_postfix: false,
        })
    }

    fn update(op: UpdateOp, is_prefix: bool, line: u32) -> Self {
        let (assign_op, bin_op) = match op {
            UpdateOp::Inc => (AssignOp::AddAssign, BinaryOp::Add),
            UpdateOp::Dec => (AssignOp::SubAssign, BinaryOp::Sub),
        };
        Self {
            assign_op,
            op: bin_op,
            value: TypedExpr {
                kind: TypedExprKind::IntLit(1),
                ty: Type::Int,
                line,
            },
            is_update: true,
            is_postfix: !is_prefix,
        }
    }
}


/// switch 式の値の型
#[derive(Debug, Clone, Copy)]
struct ArmType {
    ty: Type,
    /// `char` に入る整数の定数か
    fits_char: bool,
}

pub struct Analyzer {
    functions: HashMap<String, Vec<FuncSig>>,
    globals: HashMap<String, GlobalVar>,
    next_global_slot: u16,
    primitive_globals: Vec<(u16, ElemType)>,
    next_func_id: u16,
    lambda_functions: Vec<TypedFunction>,
    /// 解析中のラムダを囲む関数のスコープと、そこから捕捉した変数（外側から順に積む）
    capture_stack: Vec<CaptureFrame>,
    next_lambda_is_class: bool,
    /// 次に解析するラムダ式の引数は、`Integer` ではなく `int` などの基本型
    next_lambda_takes_primitive: bool,
    classes: Vec<ClassInfo>,
    class_name_to_id: HashMap<String, u16>,
    active_type_params: Vec<HashMap<String, Type>>,
    /// `<T extends Number>` と書かれた型パラメータ
    number_type_params: HashSet<String>,
    written_types: Vec<TypeRef>,
    later_fields: declared::LaterFields,
    /// `<T extends Comparable>` のように、型引数のない上限がある
    has_raw_comparable: bool,
    /// `<T extends Number & Comparable<T>>` のように、標準の型の上限が2つ以上ある型パラメータの名前
    multi_bound_params: Vec<String>,
    /// 解析しようとしている呼び出しの、代入先の型
    call_expected: Option<Type>,
    /// 箱に入れたり出したりすると、同じくらい合うメソッドが2つ以上ある
    is_boxing_ambiguous: std::cell::Cell<bool>,
    current_class: Option<u16>,
    current_nest_host: Option<String>,
    loop_break_inits: Vec<Vec<Vec<HashMap<String, bool>>>>,
    scopes: Vec<HashMap<String, LocalVar>>,
    next_slot: u16,
    max_slot: u16,
    current_return_type: Type,
    read_only_vars: HashSet<(usize, u32, u32)>,
    /// 書かれた場所ごとの、変数の型の名前（`ArrayList` など、`List` と区別しないもの）
    declared_types: HashMap<(usize, u32, u32), String>,
    global_labels: HashMap<u16, GlobalLabel>,
    field_classes: HashMap<(u16, String), String>,
    /// メソッド参照を、ラムダ式として解析している
    in_method_ref: bool,
    /// そのような型で宣言した static フィールド（番号）・フィールド（クラス, 名前）・メソッドの戻り値（関数番号）
    read_only_globals: HashSet<u16>,
    read_only_fields: HashSet<(u16, String)>,
    read_only_funcs: HashSet<u16>,
    /// 解析中の catch の変数。`throw e` で投げ直す例外は、try の中で起きたものに限られる
    catch_params: Vec<String>,
    /// `Callable` を使っている（`Supplier` と同じ型として扱うので、ラムダ式の中で投げてよい例外が決まらない）
    uses_callable: bool,
    /// `record` の、自分で書いた引数のないメソッド
    custom_accessors: HashSet<u16>,
    /// コンストラクタから、その中の `this(...)` が呼ぶコンストラクタへの対応
    ctor_calls: HashMap<u16, (u16, Span)>,
    current_ctor: u16,
    /// `this(...)`・`super(...)` を呼び終わっていないコンストラクタのクラス
    prologue_of: Option<u16>,
    /// null の引数で、どのオーバーロードを呼ぶか決まらなかった
    is_ambiguous: std::cell::Cell<bool>,
    labels: Vec<flow::LabelContext>,
    loop_depth: u32,
    switch_depth: u32,
    next_boxed_group: u32,
    /// 定数式で初期化した final 変数の、文字列表現
    constants: Vec<String>,
    static_constants: HashMap<u16, String>,
    /// 宣言した整数型の幅（`int_width`）。関数は（戻り値, 引数）
    func_widths: HashMap<u16, (u8, Vec<u8>)>,
    field_widths: HashMap<(u16, String), u8>,
    global_widths: HashMap<u16, u8>,
    return_width: u8,
    /// `byte[] a = {...}` の要素の幅
    literal_width: u8,
    /// 解析中の try の本体ごとの、投げられる可能性のある検査例外
    thrown_exceptions: Vec<Vec<String>>,
    is_compact_source: bool,
    in_static_method: bool,
    comparator_lambda_param: Option<Type>,
    handled_exceptions: Vec<Vec<String>>,
    /// 戻り値の型が決まっていないラムダで、`return` から分かった型
    lambda_return: Option<Type>,
    anon_classes: HashMap<u16, Rc<AnonClass>>,
    /// 解析中の匿名クラス（外側から順に積む）
    anon_stack: Vec<AnonFrame>,
    /// 解析中の匿名クラスのコンストラクタが呼ぶ、親のコンストラクタ
    anon_super_ctor: Option<CtorInfo>,
    /// 初期値のない static final フィールド（スロット → 持ち主のクラスと、代入されたか）
    /// `Cloneable` を実装しているクラス
    cloneable_classes: HashSet<u16>,
    blank_statics: HashMap<u16, (u16, bool)>,
    /// static ブロックを解析中のクラス
    static_init_class: Option<u16>,
    /// 解析中の switch 式の値の型（外側から順に積む）
    yield_types: Vec<Option<Type>>,
    /// 使う側から型が決まらない switch 式の、それぞれの値の型（`yield_types` と同じ順。型が決まっていれば None）
    arm_types: Vec<Option<Vec<ArmType>>>,
    /// 型パラメータを持つクラスの宣言（元のクラスの番号 → 宣言）
    generic_decls: HashMap<u16, Rc<GenericDecl>>,
    /// 外側のクラスの型パラメータを使える、内部クラス
    inner_decls: HashMap<u16, Rc<GenericDecl>>,
    /// `extends` / `implements` に型引数を書いているクラスの、その内容
    super_args: HashMap<u16, Rc<SuperArgs>>,
    /// メソッドの番号ごとの、宣言したクラスと、その中での位置
    method_decls: HashMap<u16, (u16, usize)>,
    /// 型引数を当てはめたクラス
    instances: HashMap<(u16, Vec<Type>), u16>,
    /// メンバーをまだ当てはめていないクラス（宣言の登録が終わるまでの間だけ使う）
    pending_instances: Option<Vec<u16>>,
    /// 宣言の登録が終わるまで、型パラメータの上限の検査を待たせているもの
    pending_bounds: Option<Vec<(u16, Vec<Type>, bool, Span)>>,
    /// コンストラクタの本体を解析しているクラス
    ctor_of: Option<u16>,
    /// `List<クラス>` 型の仮引数（関数番号, 何番目か）
    invariant_params: HashSet<(u16, usize)>,
    /// 基本型でない仮引数（関数番号, 何番目か）
    reference_params: HashSet<(u16, usize)>,
    /// 標準のコレクションを継承したクラスの、中身を作る式
    backing_inits: HashMap<u16, ExprKind>,
    /// `int` など、基本型で宣言した仮引数（可変長引数を含む）
    primitive_params: HashSet<(u16, usize)>,
    /// `Integer` などで宣言した static フィールド
    boxed_globals: HashSet<u16>,
    /// 配列の static フィールド・フィールド・メソッドの戻り値が、基本型の配列かどうか
    global_arrays: HashMap<u16, ArrayKind>,
    field_arrays: HashMap<(u16, String), ArrayKind>,
    func_arrays: HashMap<u16, ArrayKind>,
    /// 解析中の `{1, 2}` を代入する配列の種類
    literal_kind: Option<ArrayKind>,
    /// `PriorityQueue<T>` 型のフィールドの要素型
    queue_fields: HashMap<(u16, String), ElemType>,
    /// 解析中のメソッドが null を返せるか（`Integer` などを返す）
    returns_boxed: bool,
    /// 戻り値が基本型の関数
    primitive_funcs: std::collections::HashSet<u16>,
    /// 解析済みの匿名クラスのメソッド本体
    anon_results: HashMap<u16, TypedFunction>,
    /// ローカルクラスが捕捉した変数（フィールド番号, 変数名）
    local_captures: HashMap<u16, Vec<(u16, String)>>,
    local_classes: HashSet<String>,
    has_prelude: bool,
    diagnostics: Vec<Diagnostic>,
}

impl Analyzer {
    pub fn new() -> Self {
        Self {
            functions: HashMap::new(),
            globals: HashMap::new(),
            next_global_slot: 0,
            primitive_globals: Vec::new(),
            next_func_id: 0,
            lambda_functions: Vec::new(),
            capture_stack: Vec::new(),
            next_lambda_is_class: false,
            next_lambda_takes_primitive: false,
            classes: Vec::new(),
            class_name_to_id: HashMap::new(),
            active_type_params: Vec::new(),
            number_type_params: HashSet::new(),
            written_types: Vec::new(),
            later_fields: Default::default(),
            has_raw_comparable: false,
            multi_bound_params: Vec::new(),
            call_expected: None,
            is_boxing_ambiguous: std::cell::Cell::new(false),
            current_class: None,
            current_nest_host: None,
            loop_break_inits: Vec::new(),
            scopes: Vec::new(),
            next_slot: 0,
            max_slot: 0,
            current_return_type: Type::Void,
            read_only_vars: HashSet::new(),
            declared_types: HashMap::new(),
            global_labels: HashMap::new(),
            field_classes: HashMap::new(),
            in_method_ref: false,
            read_only_globals: HashSet::new(),
            read_only_fields: HashSet::new(),
            read_only_funcs: HashSet::new(),
            catch_params: Vec::new(),
            uses_callable: false,
            custom_accessors: HashSet::new(),
            ctor_calls: HashMap::new(),
            current_ctor: 0,
            prologue_of: None,
            is_ambiguous: std::cell::Cell::new(false),
            labels: Vec::new(),
            loop_depth: 0,
            switch_depth: 0,
            next_boxed_group: 1,
            constants: Vec::new(),
            static_constants: HashMap::new(),
            func_widths: HashMap::new(),
            field_widths: HashMap::new(),
            global_widths: HashMap::new(),
            return_width: 0,
            literal_width: 0,
            thrown_exceptions: Vec::new(),
            is_compact_source: false,
            in_static_method: false,
            comparator_lambda_param: None,
            handled_exceptions: Vec::new(),
            lambda_return: None,
            anon_classes: HashMap::new(),
            anon_stack: Vec::new(),
            anon_super_ctor: None,
            anon_results: HashMap::new(),
            local_captures: HashMap::new(),
            local_classes: HashSet::new(),
            has_prelude: false,
            generic_decls: HashMap::new(),
            inner_decls: HashMap::new(),
            super_args: HashMap::new(),
            method_decls: HashMap::new(),
            instances: HashMap::new(),
            pending_instances: Some(Vec::new()),
            pending_bounds: Some(Vec::new()),
            ctor_of: None,
            invariant_params: HashSet::new(),
            reference_params: HashSet::new(),
            backing_inits: HashMap::new(),
            primitive_params: HashSet::new(),
            boxed_globals: HashSet::new(),
            global_arrays: HashMap::new(),
            field_arrays: HashMap::new(),
            func_arrays: HashMap::new(),
            literal_kind: None,
            queue_fields: HashMap::new(),
            returns_boxed: false,
            primitive_funcs: std::collections::HashSet::new(),
            cloneable_classes: HashSet::new(),
            blank_statics: HashMap::new(),
            static_init_class: None,
            yield_types: Vec::new(),
            arm_types: Vec::new(),
            diagnostics: Vec::new(),
        }
    }

    pub fn analyze(mut self, program: &Program) -> Result<TypedProgram, Vec<Diagnostic>> {
        self.is_compact_source = program.is_compact_source;
        self.has_prelude = program.has_prelude;
        self.uses_callable = program.uses_callable;
        self.local_classes = program.local_classes.iter().cloned().collect();
        self.declared_types =
            program.declared_types.iter().map(|(s, name)| ((s.start, s.line, s.column), name.clone())).collect();
        self.read_only_vars = program.read_only_vars.iter().map(|s| (s.start, s.line, s.column)).collect();
        reset_tables();
        // 0. Register class names first so types can reference any class in any order
        for (i, cls) in program.classes.iter().enumerate() {
            let id = i as u16;
            if self.class_name_to_id.contains_key(&cls.name) {
                self.error(
                    format!("クラス / record '{}' が重複定義されています", cls.name),
                    cls.span,
                );
            } else {
                self.class_name_to_id.insert(cls.name.clone(), id);
            }
            push_class_name(crate::nested_names::displayed(&cls.name));
            self.classes.push(ClassInfo {
                name: cls.name.clone(),
                origin: id,
                type_args: Vec::new(),
                super_instances: Vec::new(),
                parent: None,
                interfaces: Vec::new(),
                is_record: cls.is_record,
                is_enum: cls.is_enum,
                is_interface: cls.is_interface,
                is_abstract: cls.is_abstract,
                is_static_nested: cls.is_static_nested,
                is_exception: false,
                builtin_interfaces: Vec::new(),
                super_exception: None,
                fields: Vec::new(),
                static_fields: HashMap::new(),
                constructors: Vec::new(),
                methods: HashMap::new(),
                vtable_entries: Vec::new(),
                static_methods: HashMap::new(),
                is_final: cls.is_final,
                is_comparable: false,
                enclosing: cls.enclosing_class.clone(),
                private_fields: cls.private_fields.clone(),
                nest_host: cls.name.clone(),
                jvm_name: cls.name.clone(),
                is_sealed: cls.is_sealed,
                permits: if cls.is_sealed && cls.permits.is_empty() {
                    // permits の省略時は、同じファイルの直接の子クラスになる（JLS 8.1.6）
                    program
                        .classes
                        .iter()
                        .filter(|c| c.super_class.as_ref() == Some(&cls.name) || c.interfaces.contains(&cls.name))
                        .map(|c| c.name.clone())
                        .collect()
                } else {
                    cls.permits.clone()
                },
                type_param_count: cls.type_params.len(),
            });
        }

        // Resolve parent classes and implemented interfaces
        for (i, cls) in program.classes.iter().enumerate() {
            // Compute top-level nest host (JLS 6.6.1)
            let mut host = cls.name.clone();
            // `Main$Outer$Inner` のように、囲むクラスを外側から並べた名前
            let mut full_name = cls.name.clone();
            let mut cur_enc = cls.enclosing_class.clone();
            let mut depth = 0usize;
            while let Some(enc) = cur_enc {
                host = enc.clone();
                // ローカルクラスは `Main$1L` のように、番号の付いた名前になる
                full_name = match enc.contains('#') && !enc.contains("#$") {
                    true => format!("Main$1{}${full_name}", source_name(&enc)),
                    false => format!("{enc}${full_name}"),
                };
                depth += 1;
                if depth > 32 {
                    break;
                }
                cur_enc = program
                    .classes
                    .iter()
                    .find(|c| c.name == enc)
                    .and_then(|c| c.enclosing_class.clone());
            }
            self.classes[i].nest_host = host;
            let is_local = |c: &str| (c.contains('#') && !c.contains("#$")) || self.local_classes.contains(c);
            self.classes[i].jvm_name = if is_local(&cls.name) {
                let host = if self.is_compact_source { "Main" } else { cls.enclosing_class.as_deref().unwrap_or("Main") };
                format!("{host}$1{}", source_name(&cls.name))
            } else if let Some((name, outer)) = cls.name.split_once("#$") {
                let host = if self.is_compact_source { "Main$" } else { "" };
                format!("{host}{outer}${name}")
            } else if cls.name.contains('$') {
                cls.name.clone()
            } else if self.is_compact_source && !full_name.starts_with("Main$") {
                format!("Main${full_name}")
            } else {
                full_name
            };

            // 匿名クラスは、囲むクラスごとに書いた順の番号で呼ばれる
            if cls.name.starts_with("__Anon_") {
                let place = |c: &ClassDecl| c.span.start;
                let is_before =
                    |c: &&ClassDecl| c.name.starts_with("__Anon_") && c.enclosing_class == cls.enclosing_class && place(c) <= place(cls);
                let number = program.classes.iter().filter(is_before).count();
                let host = cls.enclosing_class.as_ref().and_then(|e| program.classes.iter().position(|c| c.name == *e));
                let host = host.map_or("Main".to_string(), |h| self.classes[h].jvm_name.clone());
                self.classes[i].jvm_name = format!("{host}${number}");
            }
            // 本体を持つ enum 定数のクラスは、`Op$1` のように番号で呼ばれる
            if let Some(owner) = cls.super_class.as_ref().filter(|s| cls.name.strip_prefix(*s).is_some_and(|r| r.starts_with('$'))) {
                if let Some(e) = program.classes.iter().position(|c| c.name == *owner && c.is_enum) {
                    let is_body = |c: &&ClassDecl| c.super_class.as_ref() == Some(owner);
                    let number = program.classes[..=i].iter().filter(is_body).count();
                    self.classes[i].jvm_name = format!("{}${number}", self.classes[e].jvm_name);
                }
            }

            if let Some(ref sup_name) = cls.super_class {
                match self.class_name_to_id.get(sup_name).copied() {
                    Some(pid) if pid == i as u16 => {
                        self.error(
                            format!("クラス '{}' は自分自身を継承できません", cls.name),
                            cls.span,
                        );
                    }
                    Some(pid) => {
                        let parent_decl = &program.classes[pid as usize];
                        if parent_decl.is_interface {
                            // Anonymous class implementing an interface (`new Greeter() { ... }`)
                            self.classes[i].interfaces.push(pid);
                        } else {
                            self.classes[i].parent = Some(pid);
                        }
                        if parent_decl.is_final && !parent_decl.is_interface {
                            self.error(
                                format!("final クラス '{}' は継承できません", sup_name),
                                cls.span,
                            );
                        }
                        if parent_decl.is_sealed {
                            if !parent_decl.permits.is_empty() && !parent_decl.permits.contains(&cls.name) {
                                self.error(
                                    format!(
                                        "クラス '{}' は sealed クラス '{}' の permits に含まれていません",
                                        cls.name, sup_name
                                    ),
                                    cls.span,
                                );
                            }
                            if !cls.is_final && !cls.is_sealed && !cls.is_non_sealed && !cls.is_record && !cls.is_enum {
                                self.error(
                                    format!(
                                        "sealed クラス '{}' を継承する '{}' には final / sealed / non-sealed のいずれかが必要です",
                                        sup_name, cls.name
                                    ),
                                    cls.span,
                                );
                            }
                        }
                    }
                    None => {
                        if is_builtin_exception_name(sup_name) {
                            self.classes[i].is_exception = true;
                            self.classes[i].super_exception = Some(sup_name.clone());
                        } else if is_anon_class_name(&cls.name) && functional::method_of(sup_name).is_some() {
                            self.classes[i].builtin_interfaces.push(sup_name.clone());
                        } else {
                            self.error(
                                format!("親クラス '{}' が見つかりません", sup_name),
                                cls.span,
                            );
                        }
                    }
                }
            }
            for iname in &cls.interfaces {
                if let Some(&iid) = self.class_name_to_id.get(iname) {
                    if iid != i as u16 {
                        self.classes[i].interfaces.push(iid);
                        let iface_decl = &program.classes[iid as usize];
                        if iface_decl.is_sealed {
                            if !iface_decl.permits.is_empty() && !iface_decl.permits.contains(&cls.name) {
                                self.error(
                                    format!(
                                        "型 '{}' は sealed インターフェース '{}' の permits に含まれていません",
                                        cls.name, iname
                                    ),
                                    cls.span,
                                );
                            }
                            if !cls.is_final && !cls.is_sealed && !cls.is_non_sealed && !cls.is_record && !cls.is_enum {
                                self.error(
                                    format!(
                                        "sealed インターフェース '{}' を実装する '{}' には final / sealed / non-sealed のいずれかが必要です",
                                        iname, cls.name
                                    ),
                                    cls.span,
                                );
                            }
                        }
                    }
                } else if functional::method_of(iname).is_some() {
                    self.classes[i].builtin_interfaces.push(iname.clone());
                } else if matches!(
                    iname.as_str(),
                    "AutoCloseable" | "Closeable" | "Serializable" | "Cloneable" | "Comparable"
                ) {
                    // Built-in standard marker/functional interfaces
                    if iname == "Cloneable" {
                        self.cloneable_classes.insert(i as u16);
                    }
                } else {
                    self.error(
                        format!("インターフェース '{}' が見つかりません", iname),
                        cls.span,
                    );
                }
            }
        }

        // 1. Register top-level method signatures
        let mut entry_function: Option<u16> = None;
        let mut entry_is_top_level = false;
        let mut entry_is_main_class = false;
        let mut next_func_id: u16 = 0;

        let mut top_func_sigs: Vec<FuncSig> = Vec::with_capacity(program.methods.len());
        for method in &program.methods {
            let func_id = next_func_id;
            next_func_id += 1;
            self.push_type_params(&method.type_params);
            let return_type = self.resolve_type_ref(&method.return_type, method.span, true, false);
            let mut param_types = Vec::new();
            let mut is_main_with_args = false;

            if method.name == "main"
                && method.params.len() == 1
                && method.params[0].ty
                    == (TypeRef {
                        base: TypeAnn::String,
                        dims: 1,
                        type_args: Vec::new(),
                    })
            {
                is_main_with_args = true;
                param_types.push(Type::Array(ElemType::String, 1));
            } else {
                for p in &method.params {
                    param_types.push(self.resolve_type_ref(&p.ty, p.span, false, false));
                }
            }
            self.note_invariant_params(func_id, &method.params);
            self.note_return_width(func_id, &method.return_type);
            if self.is_read_only_span(method.span) {
                self.read_only_funcs.insert(func_id);
            }
            self.pop_type_params();
            if method.return_type.dims == 0 && method.return_type.base.is_primitive() {
                self.primitive_funcs.insert(func_id);
            }

            let param_boxed: Vec<bool> = method
                .params
                .iter()
                .map(|p| p.ty.dims == 0 && p.ty.base.is_boxed_primitive())
                .collect();
            let sig = FuncSig {
                id: func_id,
                params: param_types,
                param_boxed,
                enclosing_class: method.enclosing_class.clone(),
                is_varargs: method.params.last().is_some_and(|p| p.is_varargs),
                return_type,
                is_main_with_args,
                throws: method.throws.clone(),
                generic: GenericSig::of(method, &[]),
            };
            top_func_sigs.push(sig.clone());

            let entry = self.functions.entry(method.name.clone()).or_default();
            if entry.iter().any(|existing| {
                existing.enclosing_class == sig.enclosing_class
                    && existing.params == sig.params
                    && existing.param_boxed == sig.param_boxed
                    && !program.methods.get(existing.id as usize).is_some_and(|m| has_other_names(m, method))
            }) {
                self.error(
                    format!(
                        "同じ引数型のメソッド '{}' が重複定義されています",
                        method.name
                    ),
                    method.span,
                );
            } else {
                entry.push(sig);
            }

            if method.name == "main"
                && return_type == Type::Void
                && (method.params.is_empty() || is_main_with_args)
            {
                // compact source file では、トップレベルの main が起動される
                // `main` を持つクラスが複数あれば、`Main` という名前のクラスのものを選ぶ
                let is_main_class = method.enclosing_class.as_deref() == Some("Main");
                let replaces = !entry_is_top_level && (is_main_class || !entry_is_main_class);
                if entry_function.is_none() || replaces || method.enclosing_class.is_none() {
                    entry_function = Some(func_id);
                    entry_is_main_class = is_main_class;
                    entry_is_top_level = method.enclosing_class.is_none();
                }
            }
        }

        // Register top-level global variables (Compact Source Files)
        let mut global_init_list: Vec<(u16, Type, Option<Expr>, Span, String, bool)> = Vec::new();
        let mut global_owner_class: Vec<Option<u16>> = Vec::new();
        let mut constant_inits = Vec::new();
        let mut constant_owners: HashMap<u16, u16> = HashMap::new();
        let mut class_static_inits: Vec<Vec<(u16, Type, Option<Expr>, Span, String)>> =
            vec![Vec::new(); program.classes.len()];
        for (n, g) in program.globals.iter().enumerate() {
            if program.globals[..n].iter().any(|o| o.name == g.name) {
                self.error(format!("フィールド '{}' が重複して宣言されています", g.name), g.span);
            }
            let gty = self.resolve_type_ref(&g.ty, g.span, false, false);
            let slot = self.next_global_slot;
            self.next_global_slot += 1;
            global_owner_class.push(None);
            self.note_global_width(slot, &g.ty, g.is_final);
            let owner = if g.is_static { "Main" } else { "this" };
            let shown = format!("{owner}.{}", g.name);
            let declared = self.declared_name(g.span);
            self.global_labels.insert(slot, GlobalLabel { shown, is_instance: !g.is_static, declared });
            if let Some(kind) = ArrayKind::of(&g.ty) {
                self.global_arrays.insert(slot, kind);
            }
            if !g.ty.base.is_primitive() {
                self.boxed_globals.insert(slot);
            } else if g.ty.dims == 0 {
                self.primitive_globals.extend(ElemType::from_type(gty).map(|e| (slot, e)));
            }
            self.globals.insert(
                g.name.clone(),
                GlobalVar {
                    slot,
                    ty: gty,
                    is_final: g.is_final,
                    narrow_bits: narrow_bits_of(&g.ty),
                },
            );
            global_init_list.push((slot, gty, g.init.clone(), g.span, g.name.clone(), g.is_static));
        }

        // 2. Build class fields (inheriting parent fields first), constructors, and method vtables
        let mut class_method_func_ids: Vec<Vec<u16>> = vec![Vec::new(); program.classes.len()];

        // Resolve own fields & ctor & own methods first
        let mut own_fields_all: Vec<Vec<(String, Type, u8, bool, bool, bool)>> =
            vec![Vec::new(); program.classes.len()];
        let mut own_methods_all: Vec<Vec<OwnMethod>> =
            vec![Vec::new(); program.classes.len()];

        for (i, cls) in program.classes.iter().enumerate() {
            self.push_type_params(&type_params_in_scope(program, cls));
            if cls.constructors.is_empty() {
                let ctor_id = next_func_id;
                next_func_id += 1;
                self.classes[i].constructors.push(CtorInfo {
                    is_private: false,
                    func_id: ctor_id,
                    params: Vec::new(),
                    is_varargs: false,
                    throws: Vec::new(),
                });
            } else {
                for ctor in &cls.constructors {
                    let ctor_id = next_func_id;
                    next_func_id += 1;
                    let mut cparams = Vec::new();
                    for p in &ctor.params {
                        cparams.push(self.resolve_type_ref(&p.ty, p.span, false, false));
                    }
                    self.note_invariant_params(ctor_id, &ctor.params);
                    self.classes[i].constructors.push(CtorInfo {
                        is_private: ctor.is_private,
                        func_id: ctor_id,
                        params: cparams,
                        is_varargs: ctor.params.last().is_some_and(|p| p.is_varargs),
                        throws: ctor.throws.clone(),
                    });
                }
            }

            if self.classes[i].super_exception.is_some() {
                // Throwable の状態。VM は、自作例外のフィールド 0・1 をメッセージと原因として扱う
                own_fields_all[i].push(("__message".to_string(), Type::String, 0, false, false, false));
                own_fields_all[i].push(("__cause".to_string(), Type::THROWABLE, 0, false, false, false));
                own_fields_all[i].push(("__suppressed".to_string(), Type::List(ElemType::Object), 0, false, false, false));
            }
            let mut constant_names: Vec<String> = Vec::new();
            for f in &cls.fields {
                let fty = self.resolve_type_ref(&f.ty, f.span, false, false);
                if f.is_static {
                    if matches!(&f.ty.base, TypeAnn::Named(n) if cls.type_params.iter().any(|(p, _)| p == n)) {
                        self.error(
                            format!("static フィールド '{}' に、クラスの型パラメータは使えません", f.name),
                            f.span,
                        );
                    }
                    let slot = self.next_global_slot;
                    self.next_global_slot += 1;
                    self.note_global_width(slot, &f.ty, f.is_final);
                    let shown = format!("{}.{}", self.classes[i].jvm_name, f.name);
                    let declared = self.declared_name(f.span);
                    self.global_labels.insert(slot, GlobalLabel { shown, is_instance: false, declared });
                    if self.is_read_only_span(f.span) {
                        self.read_only_globals.insert(slot);
                    }
                    if let Some(kind) = ArrayKind::of(&f.ty) {
                        self.global_arrays.insert(slot, kind);
                    }
                    if !f.ty.base.is_primitive() {
                        self.boxed_globals.insert(slot);
                    } else if f.ty.dims == 0 {
                        self.primitive_globals.extend(ElemType::from_type(fty).map(|e| (slot, e)));
                    }
                    self.classes[i].static_fields.insert(
                        f.name.clone(),
                        GlobalVar {
                            slot,
                            ty: fty,
                            is_final: f.is_final,
                            narrow_bits: narrow_bits_of(&f.ty),
                        },
                    );
                    let is_constant_type = f.ty.dims == 0 && (f.ty.base.is_primitive() || fty == Type::String);
                    if f.is_final && is_constant_type {
                        if let Some(text) = f.init.as_ref().and_then(Self::literal_text) {
                            self.static_constants.insert(slot, text);
                        }
                    }
                    if f.is_final && f.init.is_none() {
                        self.blank_statics.insert(slot, (i as u16, false));
                    }
                    let is_constant = f.is_final
                        && is_constant_type
                        && f.init.as_ref().is_some_and(|e| is_constant_expr(e, &constant_names));
                    if is_constant {
                        // 定数を読むだけでは、クラスの static 初期化は動かない（JLS 12.4.1）
                        constant_names.push(f.name.clone());
                        global_owner_class.push(None);
                        constant_inits.push((slot, fty, f.init.clone(), f.span, f.name.clone(), true));
                        constant_owners.insert(slot, i as u16);
                    } else if cls.is_enum {
                        global_owner_class.push(None);
                        global_init_list.push((slot, fty, f.init.clone(), f.span, f.name.clone(), true));
                    } else {
                        global_owner_class.push(Some(i as u16));
                        class_static_inits[i].push((slot, fty, f.init.clone(), f.span, f.name.clone()));
                    }
                } else {
                    if let Some(declared) = self.declared_name(f.span) {
                        self.field_classes.insert((i as u16, f.name.clone()), declared);
                    }
                    let is_boxed = f.ty.dims == 0 && f.ty.base.is_boxed_primitive();
                    if self.is_read_only_span(f.span) {
                        self.read_only_fields.insert((i as u16, f.name.clone()));
                    }
                    if let Some(kind) = ArrayKind::of(&f.ty) {
                        self.field_arrays.insert((i as u16, f.name.clone()), kind);
                    }
                    if let ("__backing", Some(init)) = (f.name.as_str(), &f.init) {
                        self.backing_inits.insert(i as u16, init.kind.clone());
                    }
                    if let (Type::Builtin(BuiltinClass::PriorityQueue), Some(arg)) = (fty, f.ty.type_args.first()) {
                        if let Some(e) = self.resolve_elem_type(arg, f.span) {
                            self.queue_fields.insert((i as u16, f.name.clone()), e);
                        }
                    }
                    let is_final = f.is_final || cls.is_record;
                    let bits = narrow_bits_of(&f.ty);
                    let is_constant = f.is_final && f.init.is_some() && int_width(&f.ty) == 32;
                    let width = if is_constant { 0 } else { int_width(&f.ty) };
                    self.field_widths.insert((i as u16, f.name.clone()), width);
                    own_fields_all[i].push((f.name.clone(), fty, bits, is_boxed, is_final, f.init.is_some()));
                }
            }

            for m in &cls.methods {
                let mid = next_func_id;
                next_func_id += 1;
                self.method_decls.insert(mid, (i as u16, class_method_func_ids[i].len()));
                class_method_func_ids[i].push(mid);
                self.push_type_params(&m.type_params);
                let rty = self.resolve_type_ref(&m.return_type, m.span, true, false);
                let mut ptypes = Vec::new();
                for p in &m.params {
                    ptypes.push(self.resolve_type_ref(&p.ty, p.span, false, false));
                }
                self.note_invariant_params(mid, &m.params);
                self.note_return_width(mid, &m.return_type);
                if self.is_read_only_span(m.span) {
                    self.read_only_funcs.insert(mid);
                }
                self.pop_type_params();
                if m.return_type.dims == 0 && m.return_type.base.is_primitive() {
                    self.primitive_funcs.insert(mid);
                }
                if cls.is_record && m.params.is_empty() && !returns_own_field(m) {
                    self.custom_accessors.insert(mid);
                }
                let minfo = ClassMethodInfo {
                    func_id: mid,
                    key: self.method_key(&m.name, &ptypes, mid),
                    returns_boxed: !m.return_type.base.is_primitive() || m.return_type.dims > 0,
                    params: ptypes,
                    is_varargs: m.params.last().is_some_and(|p| p.is_varargs),
                    return_type: rty,
                    access: m.access,
                    throws: m.throws.clone(),
                    is_abstract: m.is_abstract,
                    is_final: m.is_final,
                    generic: GenericSig::of(m, if m.is_static { &[] } else { &cls.type_params }),
                };
                if m.is_static {
                    self.classes[i]
                        .static_methods
                        .entry(m.name.clone())
                        .or_default()
                        .push(minfo.clone());
                }
                own_methods_all[i].push((m.name.clone(), minfo, m.is_static, m.is_override, m.span));
            }
            self.pop_type_params();
        }

        // Flatten inherited fields and methods by walking parent chain
        for i in 0..program.classes.len() {
            let mut chain = Vec::new();
            let mut cur = Some(i as u16);
            let mut guard = 0;
            while let Some(cid) = cur {
                if guard > 32 {
                    self.error("クラスの継承関係が循環しています", program.classes[i].span);
                    break;
                }
                chain.push(cid as usize);
                cur = self.classes[cid as usize].parent;
                guard += 1;
            }
            chain.reverse(); // root parent first

            let mut flat_fields = Vec::new();
            // Keyed by mangled signature `name(t1,t2)` so overloads coexist while exact overrides replace
            let mut vtable_by_key: HashMap<String, (String, ClassMethodInfo)> = HashMap::new();
            // First collect interface methods (including default methods) for the entire hierarchy
            let mut all_ifaces: Vec<usize> = Vec::new();
            for &cid in &chain {
                for &iid in &self.classes[cid].interfaces {
                    all_ifaces.push(iid as usize);
                }
            }
            let mut idx_q = 0;
            while idx_q < all_ifaces.len() {
                let iid = all_ifaces[idx_q];
                idx_q += 1;
                for &parent_iid in &self.classes[iid].interfaces {
                    if !all_ifaces.contains(&(parent_iid as usize)) {
                        all_ifaces.push(parent_iid as usize);
                    }
                }
            }
            let mut declared_in: HashMap<String, usize> = HashMap::new();
            for &iid in all_ifaces.iter().rev() {
                for (mname, minfo, is_static, _, _) in &own_methods_all[iid] {
                    if !*is_static {
                        let key = minfo.key.clone();
                        // 子インターフェースでの上書きを、親の宣言で戻さない
                        if declared_in.get(&key).is_some_and(|&d| d != iid && self.is_subclass(d as u16, iid as u16)) {
                            continue;
                        }
                        declared_in.insert(key.clone(), iid);
                        vtable_by_key.insert(key, (mname.clone(), minfo.clone()));
                    }
                }
            }

            for &cid in &chain {
                for (fname, fty, narrow_bits, is_boxed, is_final, has_init) in &own_fields_all[cid] {
                    let idx = flat_fields.len() as u16;
                    flat_fields.push(FieldInfo {
                        name: fname.clone(),
                        idx,
                        ty: *fty,
                        narrow_bits: *narrow_bits,
                        is_boxed: *is_boxed,
                        owner: cid as u16,
                        is_final: *is_final,
                        has_init: *has_init,
                    });
                }
                for (mname, minfo, is_static, is_override, span) in &own_methods_all[cid] {
                    if *is_static {
                        continue;
                    }
                    let key = minfo.key.clone();
                    if cid == i && vtable_by_key.get(&key).is_some_and(|(_, m)| m.is_final) {
                        self.error(format!("final メソッド '{}' はオーバーライドできません", mname), *span);
                    }
                    let generic_bridge_keys: Vec<String> = vtable_by_key
                        .iter()
                        .filter(|(_, (pn, pinfo))| {
                            pn == mname
                                && pinfo.params.len() == minfo.params.len()
                                && self.same_boxing(pinfo, minfo)
                                && (pinfo.params.iter().any(|&t| t == Type::Any)
                                    || self.overrides_with_type_args(program, i as u16, pinfo.func_id, minfo.func_id))
                        })
                        .map(|(k, _)| k.clone())
                        .collect();
                    let has_backing = flat_fields.iter().any(|f| f.name == "__backing");
                    if cid == i
                        && *is_override
                        && !vtable_by_key.contains_key(&key)
                        && generic_bridge_keys.is_empty()
                        && !has_backing
                        && !match mname.as_str() {
                            "toString" | "hashCode" | "clone" => minfo.params.is_empty(),
                            "equals" => matches!(minfo.params[..], [Type::Object | Type::Any]),
                            _ => false,
                        }
                        && !chain.iter().any(|&c| {
                            self.classes[c].builtin_interfaces.iter().any(|b| {
                                functional::method_of(b) == Some((mname.as_str(), minfo.params.len()))
                            })
                        })
                        && !self.ancestors(cid as u16).iter().any(|&a| {
                            checks::standard_method(&program.classes[a as usize], mname, &minfo.params).is_some()
                        })
                        && !(matches!(mname.as_str(), "getMessage" | "getLocalizedMessage" | "getCause" | "printStackTrace")
                            && minfo.params.is_empty()
                            && self.exception_root(cid as u16).is_some())
                    {
                        let message = if is_anon_class_name(&program.classes[i].name) {
                            format!(
                                "メソッド '{mname}' は、親クラスまたはインターフェースに存在しません（@Override を付けたメソッドや、<> を使った匿名クラスの private でないメソッドには、オーバーライドするメソッドが必要です）"
                            )
                        } else {
                            format!("@Override が指定されたメソッド '{mname}' は親クラスまたはインターフェースに存在しません")
                        };
                        self.error(message, *span);
                    }
                    for bk in generic_bridge_keys {
                        vtable_by_key.insert(bk, (mname.clone(), minfo.clone()));
                    }
                    vtable_by_key.insert(key, (mname.clone(), minfo.clone()));
                }
            }
            let mut grouped_methods: HashMap<String, Vec<ClassMethodInfo>> = HashMap::new();
            let mut vtable_entries: Vec<(String, u16)> = Vec::new();
            for (key, (mname, minfo)) in vtable_by_key {
                vtable_entries.push((key, minfo.func_id));
                let entry = grouped_methods.entry(mname).or_default();
                if !entry.iter().any(|m| m.func_id == minfo.func_id) {
                    entry.push(minfo);
                }
            }
            self.classes[i].fields = flat_fields;
            self.classes[i].methods = grouped_methods;
            self.classes[i].vtable_entries = vtable_entries;

            // Check unimplemented abstract methods from ancestor classes and implemented interfaces
            let cls_decl = &program.classes[i];
            if !cls_decl.is_abstract && !cls_decl.is_interface && !cls_decl.is_enum {
                // 名前と、それぞれの引数が基本型かどうか（標準のインターフェースでは調べない）
                let is_primitive = |p: &Param| p.ty.dims == 0 && p.ty.base.is_primitive();
                let shape = |m: &MethodDecl| -> Vec<Option<bool>> { m.params.iter().map(|p| Some(is_primitive(p))).collect() };
                let mut required_abstract: Vec<(String, Vec<Option<bool>>)> = Vec::new();
                // Collect abstract methods from ancestor classes
                for &cid in &chain {
                    if cid == i {
                        continue;
                    }
                    for m in &program.classes[cid].methods {
                        if m.is_abstract && !m.is_static {
                            let key = (m.name.clone(), shape(m));
                            if !required_abstract.contains(&key) {
                                required_abstract.push(key);
                            }
                        }
                    }
                }
                for &cid in &chain {
                    for b in &self.classes[cid].builtin_interfaces {
                        if let Some((mname, arity)) = functional::method_of(b) {
                            required_abstract.push((mname.to_string(), vec![None; arity]));
                        }
                    }
                }
                // Collect abstract methods from implemented interfaces (recursively)
                let mut iface_queue: Vec<u16> = Vec::new();
                for &cid in &chain {
                    iface_queue.extend(self.classes[cid].interfaces.iter().copied());
                }
                let mut visited_ifaces = std::collections::HashSet::new();
                while let Some(iid) = iface_queue.pop() {
                    if !visited_ifaces.insert(iid) {
                        continue;
                    }
                    for m in &program.classes[iid as usize].methods {
                        if m.is_abstract && !m.is_static {
                            let key = (m.name.clone(), shape(m));
                            if !required_abstract.contains(&key) {
                                required_abstract.push(key);
                            }
                        }
                    }
                    iface_queue.extend(self.classes[iid as usize].interfaces.iter().copied());
                }
                let supertypes = chain.iter().copied().chain(visited_ifaces.iter().map(|&i| i as usize));
                for name in supertypes.clone().flat_map(|c| &program.classes[c].interfaces) {
                    let method = match name.as_str() {
                        "Comparable" => ("compareTo", 1),
                        "AutoCloseable" | "Closeable" => ("close", 0),
                        _ => continue,
                    };
                    let key = (method.0.to_string(), vec![None; method.1]);
                    if !self.class_name_to_id.contains_key(name) && !required_abstract.contains(&key) {
                        required_abstract.push(key);
                    }
                }
                // Verify each required abstract method has a concrete implementation in `chain`
                let implementors: Vec<usize> = supertypes.collect();
                let has_concrete = |mname: &str, required: &[Option<bool>]| -> bool {
                    implementors.iter().flat_map(|&c| &program.classes[c].methods).any(|m| {
                        !m.is_abstract
                            && !m.is_static
                            && m.name == mname
                            && m.params.len() == required.len()
                            && m.params.iter().zip(required).all(|(p, r)| r.is_none_or(|r| r == is_primitive(p)))
                    })
                };
                for (mname, required) in required_abstract {
                    if !has_concrete(&mname, &required) {
                        self.error(
                            format!(
                                "クラス '{}' は抽象メソッド '{}' を実装する必要があります",
                                cls_decl.name, mname
                            ),
                            cls_decl.span,
                        );
                    }
                }
            }
        }

        self.check_declarations(program, &own_methods_all);

        let entry_id = match entry_function {
            Some(id) => id,
            None => {
                self.error(
                    "エントリポイントとなる 'void main()' または 'public static void main(String[] args)' が見つかりません",
                    Span::new(0, 0, 1, 1),
                );
                return Err(self.diagnostics);
            }
        };

        for (i, cls) in program.classes.iter().enumerate() {
            if is_anon_class_name(&cls.name) || self.local_classes.contains(&cls.name) {
                let infos = own_methods_all[i].iter().map(|m| m.1.clone()).collect();
                self.register_anon_class(i as u16, cls, infos);
            }
        }

        for (i, cls) in program.classes.iter().enumerate() {
            if !cls.type_params.is_empty() {
                self.generic_decls
                    .insert(i as u16, Rc::new(GenericDecl::new(cls, cls.type_params.clone(), class_method_func_ids[i].clone())));
            } else if cls.enclosing_class.is_some() && !cls.is_static_nested {
                let outer_params = type_params_in_scope(program, cls);
                if !outer_params.is_empty() {
                    let decl = GenericDecl::new(cls, outer_params, class_method_func_ids[i].clone());
                    self.inner_decls.insert(i as u16, Rc::new(decl));
                }
            }
            let supers: Vec<(u16, Vec<TypeAnn>)> = cls
                .super_args
                .iter()
                .filter_map(|(name, args)| Some((*self.class_name_to_id.get(name)?, args.clone())))
                .collect();
            if !supers.is_empty() {
                self.push_type_params(&type_params_in_scope(program, cls));
                for (sup, args) in &supers {
                    let args: Vec<Type> = args.iter().map(|a| self.resolve_type_arg(a, cls.span)).collect();
                    self.check_bounds(*sup, &args, true, cls.span);
                }
                self.active_type_params.pop();
                self.super_args.insert(i as u16, Rc::new((type_params_in_scope(program, cls), supers)));
            }
        }
        self.fill_pending_instances();

        // 3. Analyze top-level methods (set next_func_id for any lambdas compiled during analysis)
        self.next_func_id = next_func_id;
        let mut typed_functions = Vec::with_capacity(next_func_id as usize + 8);
        self.current_class = None;
        for (method, sig) in program.methods.iter().zip(top_func_sigs.iter()) {
            self.current_nest_host = method.enclosing_class.clone().map(|enc| {
                self.class_name_to_id
                    .get(&enc)
                    .map(|&cid| self.classes[cid as usize].nest_host.clone())
                    .unwrap_or(enc)
            });
            self.push_type_params(&method.type_params);
            let tf = self.analyze_method(method, sig);
            self.pop_type_params();
            typed_functions.push(tf);
        }

        // 4. Analyze class constructors and instance/static methods
        for (i, cls) in program.classes.iter().enumerate() {
            let cid = i as u16;
            if is_anon_class_name(&cls.name) || self.local_classes.contains(&cls.name) {
                // 本体は `new` や宣言の位置で解析するので、ここでは関数番号の場所だけ取る
                for _ in 0..cls.constructors.len().max(1) + cls.methods.len() {
                    typed_functions.push(TypedFunction {
                        name: cls.name.clone(),
                        param_count: 0,
                        capture_count: 0,
                        local_count: 0,
                        return_type: Type::Void,
                        body: Vec::new(),
                        frame: JvmFrame::default(),
                    });
                }
                continue;
            }
            self.current_class = Some(cid);
            self.current_nest_host = Some(self.classes[i].nest_host.clone());
            self.push_type_params(&type_params_in_scope(program, cls));
            if cls.constructors.is_empty() {
                let ctor_tf = self.analyze_constructor(cls, cid, None, 0);
                typed_functions.push(ctor_tf);
            } else {
                for (c_idx, ctor) in cls.constructors.iter().enumerate() {
                    let ctor_tf = self.analyze_constructor(cls, cid, Some(ctor), c_idx);
                    typed_functions.push(ctor_tf);
                }
            }

            for (m_idx, m) in cls.methods.iter().enumerate() {
                let minfo = own_methods_all[i][m_idx].1.clone();
                let tf = self.analyze_member_method(cls, m, &minfo);
                typed_functions.push(tf);
            }
            self.pop_type_params();
        }
        self.current_class = None;
        self.current_nest_host = None;
        typed_functions.extend(std::mem::take(&mut self.lambda_functions));

        self.check_ctor_cycles();

        // 5. Build <clinit> function if any global/static fields or static initializer blocks exist
        // クラスを書かない形式でも、static フィールドを先に初期化する
        global_init_list.sort_by_key(|&(.., is_static)| !is_static);
        global_init_list.splice(0..0, constant_inits);
        let enum_owners: HashMap<u16, u16> = (0u16..)
            .zip(&program.classes)
            .filter(|(_, c)| c.is_enum)
            .flat_map(|(i, _)| self.classes[i as usize].static_fields.values().map(move |g| (g.slot, i)))
            .collect();
        let init_function = if !global_init_list.is_empty() || !program.static_inits.is_empty() {
            let init_id = typed_functions.len() as u16;
            self.next_func_id = init_id + 1;
            self.scopes.clear();
            self.next_slot = 0;
            self.max_slot = 0;
            self.current_return_type = Type::Void;
            self.push_scope();
            let mut init_body = Vec::new();
            for (slot, gty, init_opt, span, name, is_static) in global_init_list {
                self.in_static_method = is_static || enum_owners.contains_key(&slot);
                self.current_class = constant_owners.get(&slot).or_else(|| enum_owners.get(&slot)).copied();
                self.current_nest_host = self.current_class.map(|c| self.classes[c as usize].nest_host.clone());
                let val_expr = if let Some(expr) = init_opt {
                    self.literal_kind = self.global_arrays.get(&slot).copied();
                    self.later_fields = match self.current_class {
                        Some(c) => declared::LaterFields::new(Some(c), &program.classes[c as usize].fields, &name, true),
                        None => declared::LaterFields::new(None, &program.globals, &name, is_static),
                    };
                    let te = self.analyze_expr_with_expected(&expr, Some(gty));
                    self.later_fields = Default::default();
                    if !gty.is_array() {
                        let width = self.global_widths.get(&slot).copied().unwrap_or(0);
                        self.check_narrowing(&te, width, expr.span);
                    }
                    self.coerce_declared(te, gty, self.boxed_globals.contains(&slot), expr.span, &format!("変数 '{}'", name))
                } else if self.boxed_globals.contains(&slot) {
                    // `static Integer count;` の初期値は、0 ではなく null
                    TypedExpr { kind: TypedExprKind::NullLit, ty: gty, line: span.line }
                } else {
                    default_typed_expr(gty, span.line)
                };
                init_body.push(TypedStmt {
                    kind: TypedStmtKind::ExprStmt(TypedExpr {
                        kind: TypedExprKind::GlobalSet {
                            slot,
                            value: Box::new(val_expr),
                        },
                        ty: gty,
                        line: span.line,
                    }),
                    line: span.line,
                });
            }
            self.in_static_method = true;
            for block in &program.static_inits {
                self.push_scope();
                init_body.extend(self.analyze_stmts(block));
                self.pop_scope();
            }
            for (i, cls) in program.classes.iter().enumerate().filter(|(_, c)| c.is_enum) {
                self.current_class = Some(i as u16);
                self.current_nest_host = Some(self.classes[i].nest_host.clone());
                self.analyze_static_blocks(i as u16, &cls.static_inits, &mut init_body);
            }
            self.current_class = None;
            self.current_nest_host = None;
            self.in_static_method = false;
            self.pop_scope();
            typed_functions.push(TypedFunction {
                name: "<clinit>".to_string(),
                param_count: 0,
                capture_count: 0,
                local_count: self.max_slot,
                return_type: Type::Void,
                body: init_body,
                frame: JvmFrame::default(),
            });
            typed_functions.extend(std::mem::take(&mut self.lambda_functions));
            Some(init_id)
        } else {
            None
        };

        // 5b. Build lazy per-class <clinit> functions (JLS 12.4.1)
        let mut class_clinit_ids: Vec<Option<u16>> = vec![None; program.classes.len()];
        for (i, cls) in program.classes.iter().enumerate() {
            let mut static_fields = std::mem::take(&mut class_static_inits[i]);
            // 初期化子のないフィールドは、初めから 0 や null になっている
            static_fields.retain(|(_, _, init, ..)| init.is_some());
            if cls.is_enum || (static_fields.is_empty() && cls.static_inits.is_empty()) {
                continue;
            }
            let clinit_id = typed_functions.len() as u16;
            self.next_func_id = clinit_id + 1;
            self.scopes.clear();
            self.next_slot = 0;
            self.max_slot = 0;
            self.current_return_type = Type::Void;
            self.current_class = Some(i as u16);
            self.current_nest_host = Some(self.classes[i].nest_host.clone());
            self.push_scope();
            self.in_static_method = true;
            let mut body = Vec::new();
            for (slot, gty, init_opt, span, name) in static_fields {
                let val_expr = if let Some(expr) = init_opt {
                    self.literal_kind = self.global_arrays.get(&slot).copied();
                    self.later_fields = declared::LaterFields::new(Some(i as u16), &cls.fields, &name, true);
                    let te = self.analyze_expr_with_expected(&expr, Some(gty));
                    self.later_fields = Default::default();
                    if !gty.is_array() {
                        let width = self.global_widths.get(&slot).copied().unwrap_or(0);
                        self.check_narrowing(&te, width, expr.span);
                    }
                    self.coerce_declared(te, gty, self.boxed_globals.contains(&slot), expr.span, &format!("変数 '{}'", name))
                } else if self.boxed_globals.contains(&slot) {
                    // `static Integer count;` の初期値は、0 ではなく null
                    TypedExpr { kind: TypedExprKind::NullLit, ty: gty, line: span.line }
                } else {
                    default_typed_expr(gty, span.line)
                };
                body.push(TypedStmt {
                    kind: TypedStmtKind::ExprStmt(TypedExpr {
                        kind: TypedExprKind::GlobalSet {
                            slot,
                            value: Box::new(val_expr),
                        },
                        ty: gty,
                        line: span.line,
                    }),
                    line: span.line,
                });
            }
            self.in_static_method = false;
            self.analyze_static_blocks(i as u16, &cls.static_inits, &mut body);
            self.pop_scope();
            self.current_class = None;
            self.current_nest_host = None;
            typed_functions.push(TypedFunction {
                name: format!("<clinit:{}>", cls.name),
                param_count: 0,
                capture_count: 0,
                local_count: self.max_slot,
                return_type: Type::Void,
                body,
                frame: JvmFrame::default(),
            });
            typed_functions.extend(std::mem::take(&mut self.lambda_functions));
            class_clinit_ids[i] = Some(clinit_id);
        }

        for (i, cls) in program.classes.iter().enumerate() {
            for f in cls.fields.iter().filter(|f| f.is_static) {
                let slot = self.classes[i].static_fields[&f.name].slot;
                if matches!(self.blank_statics.get(&slot), Some((_, false))) {
                    self.error(format!("static final フィールド '{}' が初期化されていません", f.name), f.span);
                }
            }
        }

        for (fid, body) in std::mem::take(&mut self.anon_results) {
            typed_functions[fid as usize] = body;
        }

        let mut function_owners: Vec<Option<(u16, bool)>> = vec![None; typed_functions.len()];
        for (method, sig) in program.methods.iter().zip(top_func_sigs.iter()) {
            let owner = method.enclosing_class.as_ref().and_then(|c| self.class_name_to_id.get(c));
            function_owners[sig.id as usize] = owner.map(|&cid| (cid, method.is_static));
        }
        for (i, cls) in program.classes.iter().enumerate() {
            for ctor in &self.classes[i].constructors {
                function_owners[ctor.func_id as usize] = Some((i as u16, false));
            }
            for (m, &fid) in cls.methods.iter().zip(&class_method_func_ids[i]) {
                function_owners[fid as usize] = Some((i as u16, m.is_static));
            }
        }

        // Build ClassMeta for VM
        let class_metas: Vec<ClassMeta> = self
            .classes
            .iter()
            .take(program.classes.len())
            .enumerate()
            .map(|(i, c)| {
                let field_names = c.fields.iter().map(|f| f.name.clone()).collect();
                let field_defaults = c
                    .fields
                    .iter()
                    .map(|f| if f.is_boxed { ElemType::Object } else { type_to_default_elem(f.ty) })
                    .collect();
                let vtable = c.vtable_entries.clone();
                ClassMeta {
                    name: source_name(&c.name).to_string(),
                    jvm_name: c.jvm_name.clone(),
                    unique_name: c.name.clone(),
                    parent: c.parent,
                    interfaces: c.interfaces.clone(),
                    is_record: c.is_record,
                    is_enum: c.is_enum,
                    is_interface: c.is_interface,
                    is_comparable: c.is_comparable || c.is_enum,
                    field_names,
                    field_defaults,
                    vtable,
                    clinit_func_id: class_clinit_ids[i],
                    super_exception: c.super_exception.clone(),
                    collection_field: c.fields.iter().rev().find(|f| f.name == "__backing").map(|f| f.idx),
                }
            })
            .collect();

        if self.diagnostics.is_empty() {
            self.diagnostics = assign::check(program);
        }
        if self.diagnostics.is_empty() {
            Ok(TypedProgram {
                functions: typed_functions,
                classes: class_metas,
                global_count: self.next_global_slot,
                primitive_globals: std::mem::take(&mut self.primitive_globals),
                global_owner_class,
                function_owners,
                init_function,
                entry_function: entry_id,
                global_labels: std::mem::take(&mut self.global_labels),
                field_classes: std::mem::take(&mut self.field_classes),
                abstract_methods: self.abstract_method_ids(),
                class_origins: self.classes.iter().map(|c| c.origin).collect(),
            })
        } else {
            Err(self.diagnostics)
        }
    }

    fn note_return_width(&mut self, func_id: u16, ty: &TypeRef) {
        if let Some(kind) = ArrayKind::of(ty) {
            self.func_arrays.insert(func_id, kind);
        }
        if let Some(widths) = self.func_widths.get_mut(&func_id) {
            widths.0 = int_width(ty);
        }
    }

    /// 値の分からない `static final int` は、定数かもしれないので幅を記録しない
    fn note_global_width(&mut self, slot: u16, ty: &TypeRef, is_final: bool) {
        let width = int_width(ty);
        self.global_widths.insert(slot, if is_final && width == 32 { 0 } else { width });
    }

    fn analyze_constructor(
        &mut self,
        cls: &ClassDecl,
        cid: u16,
        ctor_opt: Option<&ConstructorDecl>,
        ctor_idx: usize,
    ) -> TypedFunction {
        self.scopes.clear();
        self.next_slot = 0;
        self.max_slot = 0;
        self.current_return_type = Type::Void;
        self.loop_depth = 0;
        self.switch_depth = 0;
        self.in_static_method = false;
        let saved_ctor = self.ctor_of.replace(cid);
        self.current_ctor = self.classes[cid as usize].constructors[ctor_idx].func_id;

        let ctor_throws = self.classes[cid as usize].constructors[ctor_idx].throws.clone();
        self.handled_exceptions.push(ctor_throws);

        self.push_scope();
        let _this_slot = self.declare_var("this", Type::Class(cid), true, true, cls.span);

        let ctor_params = self.classes[cid as usize].constructors[ctor_idx].params.clone();
        let mut body = Vec::new();

        // Bind constructor parameters if explicit constructor exists
        if let Some(ctor) = ctor_opt {
            for (p, &ty) in ctor.params.iter().zip(ctor_params.iter()) {
                self.declare_param(p, ty);
            }
        }

        self.declare_blank_fields(cls);
        // フィールドの初期化子からは、コンストラクタの引数は見えない
        let param_names: Vec<&str> = ctor_opt.iter().flat_map(|c| &c.params).map(|p| p.name.as_str()).collect();
        let mut hidden_params = Vec::new();
        if let Some(scope) = self.scopes.last_mut() {
            for name in param_names.into_iter().filter(|&n| n != "__outer") {
                hidden_params.extend(scope.remove_entry(name));
            }
        }

        let anon_super = self.anon_super_ctor.take();
        let anon_args: Vec<TypedExpr> = match &anon_super {
            Some(sup) => (sup.params.iter().enumerate())
                .map(|(i, &ty)| TypedExpr {
                    kind: TypedExprKind::LocalGet(self.declare_var(&format!("__arg{}", i), ty, true, true, cls.span)),
                    ty,
                    line: cls.span.line,
                })
                .collect(),
            None => Vec::new(),
        };

        // Field initializers for this class's own instance fields
        let instance_fields: Vec<&FieldDecl> = cls.fields.iter().filter(|f| !f.is_static).collect();
        // ローカルクラスでは、宣言したフィールドのあとに、捕捉した変数のフィールドが並んでいる
        let declared_count = self.anon_classes.get(&cid).map(|a| a.field_count());
        let field_count = declared_count.unwrap_or(self.classes[cid as usize].fields.len());
        let own_field_offset = field_count - instance_fields.len();
        let mut field_init_stmts = Vec::new();
        // `super(16, 0.75f, true)` で作った Map を、フィールドの初期化で上書きしない
        let sets_backing = ctor_opt.and_then(|c| c.body.first()).is_some_and(|s| {
            matches!(&s.kind, StmtKind::ExprStmt(Expr { kind: ExprKind::SuperCtorCall { args }, .. }) if !args.is_empty())
        });
        for (idx_in_cls, f) in instance_fields.iter().enumerate() {
            if f.name == "__backing" && sets_backing {
                continue;
            }
            if let Some(ref init_expr) = f.init {
                let field_idx = (own_field_offset + idx_in_cls) as u16;
                let fty = self.classes[cid as usize].fields[field_idx as usize].ty;
                let queue_elem = self.queue_fields.get(&(cid, f.name.clone())).map(|e| e.to_type());
                let saved = std::mem::replace(&mut self.comparator_lambda_param, queue_elem);
                self.literal_kind = ArrayKind::of(&f.ty);
                self.next_lambda_takes_primitive = closures::is_lambda_like(init_expr) && boxing::takes_primitive(&f.ty);
                self.later_fields = declared::LaterFields::new(Some(cid), &cls.fields, &f.name, false);
                let te = self.analyze_expr_with_expected(init_expr, Some(fty));
                self.later_fields = Default::default();
                self.check_declared_lambda(&f.ty, &te);
                self.comparator_lambda_param = saved;
                if !fty.is_array() {
                    self.check_narrowing(&te, int_width(&f.ty), init_expr.span);
                }
                let coerced =
                    self.coerce_declared(te, fty, !f.ty.base.is_primitive(), init_expr.span, &format!("フィールド '{}'", f.name));
                field_init_stmts.push(TypedStmt {
                    kind: TypedStmtKind::ExprStmt(TypedExpr {
                        kind: TypedExprKind::SetField {
                            target: Box::new(TypedExpr {
                                kind: TypedExprKind::LocalGet(0),
                                ty: Type::Class(cid),
                                line: f.span.line,
                            }),
                            field_idx,
                            value: Box::new(coerced),
                        },
                        ty: fty,
                        line: f.span.line,
                    }),
                    line: f.span.line,
                });
            }
        }
        for block in &cls.instance_inits {
            self.push_scope();
            for s in block {
                field_init_stmts.push(self.analyze_stmt(s));
            }
            self.pop_scope();
        }

        if let Some(scope) = self.scopes.last_mut() {
            scope.extend(hidden_params);
        }

        // `super(...)` を省略したときに補う、親クラスのコンストラクタの呼び出し
        let is_ctor_call = |s: &Stmt| {
            matches!(&s.kind, StmtKind::ExprStmt(e)
                if matches!(e.kind, ExprKind::ThisCtorCall { .. } | ExprKind::SuperCtorCall { .. }))
        };
        let calls_ctor = ctor_opt.is_some_and(|c| c.body.iter().any(is_ctor_call));
        let parent = self.classes[cid as usize].parent.filter(|_| !calls_ctor);
        let implicit_super = parent.and_then(|pid| {
            let span = ctor_opt.map_or(cls.span, |c| c.span);
            let line = span.line;
            let outer = self.super_outer_arg(pid, line);
            let outer_ty: Vec<Type> = outer.iter().map(|a| a.ty).collect();
            let p_ctor = match anon_super {
                Some(sup) => sup,
                None => {
                    let ctors = self.classes[pid as usize].constructors.clone();
                    let Some(ctor) = self.resolve_ctor_overload(&ctors, &outer_ty, &[]) else {
                        let needs_outer = self.lookup_class_field(pid, "__outer").is_some() && outer_ty.is_empty();
                        if !needs_outer && !cls.is_enum && !cls.name.contains(INTERSECTION) {
                            let name = &self.classes[pid as usize].name;
                            let message = format!(
                                "親クラス '{name}' に引数なしのコンストラクタがないため、コンストラクタの最初で super(...) を呼び出す必要があります"
                            );
                            self.error(message, span);
                        }
                        return None;
                    };
                    for ex in &ctor.throws {
                        self.check_thrown_exception(ex, span);
                    }
                    ctor
                }
            };
            self.check_super_access(&p_ctor, pid, span);
            let mut args = vec![TypedExpr {
                kind: TypedExprKind::LocalGet(0),
                ty: Type::Class(cid),
                line,
            }];
            args.extend(outer);
            args.extend(anon_args);
            if p_ctor.is_varargs && args.len() == p_ctor.params.len() {
                let ty = p_ctor.params[args.len() - 1];
                args.push(TypedExpr { kind: TypedExprKind::BuildArray(Vec::new()), ty, line });
            }
            Some(TypedStmt {
                kind: TypedStmtKind::ExprStmt(TypedExpr {
                    kind: TypedExprKind::CallUser {
                        func_id: p_ctor.func_id,
                        args,
                    },
                    ty: Type::Void,
                    line,
                }),
                line,
            })
        });

        if let Some(ctor) = ctor_opt {
            let mut stmts_iter = ctor.body.iter().peekable();
            // 内部クラス用に合成した `this.__outer = __outer` は、親のコンストラクタより先に行う
            if let Some(s) = stmts_iter.next_if(|s| {
                matches!(&s.kind, StmtKind::ExprStmt(Expr { kind: ExprKind::FieldAssign { name, .. }, .. })
                    if name == "__outer")
            }) {
                body.push(self.analyze_stmt(s));
            }
            let mut starts_with_this_ctor = false;
            if calls_ctor {
                // `super(...)` の前の文が使う変数を、あとで実行するフィールドの初期化で壊さないようにする
                self.next_slot = self.max_slot;
                for s in stmts_iter.by_ref() {
                    self.prologue_of = Some(cid);
                    body.push(self.analyze_stmt(s));
                    self.prologue_of = None;
                    if is_ctor_call(s) {
                        starts_with_this_ctor =
                            matches!(&s.kind, StmtKind::ExprStmt(e) if matches!(e.kind, ExprKind::ThisCtorCall { .. }));
                        break;
                    }
                }
            } else {
                body.extend(implicit_super);
            }
            if starts_with_this_ctor {
                self.finish_blank_fields();
            } else {
                body.extend(field_init_stmts);
            }
            for s in stmts_iter {
                body.push(self.analyze_stmt(s));
            }
        } else {
            body.extend(implicit_super);
            body.extend(field_init_stmts);
        }
        if stmts_complete(&body) {
            self.check_blank_fields(ctor_opt.map_or(cls.span, |c| c.span));
        }

        self.pop_scope();
        self.handled_exceptions.pop();
        self.ctor_of = saved_ctor;

        TypedFunction {
            name: format!("{}::<init>#{}", cls.name, ctor_idx),
            param_count: (ctor_params.len() + 1) as u8,
            capture_count: 0,
            local_count: self.max_slot,
            return_type: Type::Void,
            body,
            frame: JvmFrame {
                has_this: true,
                hidden_params: if cls.is_enum { 2 } else { 0 },
                params: ctor_opt.map_or(Vec::new(), |c| self.jvm_params(&c.params)),
                ..JvmFrame::default()
            },
        }
    }

    fn has_this(&self) -> bool {
        self.lookup_var("this").is_some() || self.is_outer_capture_var("this")
    }

    /// `this.` を省略したフィールド参照を解決する（内部クラスでは外側のインスタンスも探す）。
    /// 戻り値は（フィールドを持つオブジェクト, フィールド）
    fn resolve_implicit_field(&mut self, name: &str, span: Span) -> Option<(TypedExpr, FieldInfo)> {
        if !self.has_this() {
            return None;
        }
        let mut cid = self.current_class?;
        let mut path = Vec::new();
        let finfo = loop {
            if let Some(f) = self.lookup_class_field(cid, name) {
                self.check_field_access(cid, &f, span);
                let captured = |c: &Vec<(u16, String)>| c.iter().any(|(_, n)| n == name);
                if path.is_empty() && !self.local_captures.get(&cid).is_some_and(captured) {
                    self.check_prologue(&format!("フィールド '{name}'"), span);
                }
                break f;
            }
            if let Some(f) = self.capture_into_anon(cid, name, span) {
                break f;
            }
            let outer = match self.lookup_class_field(cid, "__outer") {
                Some(f) => f,
                None => self.capture_outer_this(cid, span)?,
            };
            let Type::Class(outer_cid) = outer.ty else {
                return None;
            };
            path.push(outer);
            cid = outer_cid;
        };
        let this_slot = self.resolve_this_slot(span);
        let mut target = TypedExpr {
            kind: TypedExprKind::LocalGet(this_slot),
            ty: self.current_class.map_or(Type::Error, Type::Class),
            line: span.line,
        };
        for outer in path {
            target = TypedExpr {
                kind: TypedExprKind::GetField {
                    target: Box::new(target),
                    field_idx: outer.idx,
                },
                ty: outer.ty,
                line: span.line,
            };
        }
        Some((target, finfo))
    }

    /// `new Inner(...)` に渡す外側のインスタンス（`Inner` が内部クラスで、囲むクラスの中にいるとき）
    fn implicit_outer_arg(&mut self, cid: u16, span: Span) -> Option<TypedExpr> {
        let outer_ty = self.lookup_class_field(cid, "__outer")?.ty;
        let Type::Class(outer_cid) = outer_ty else {
            return None;
        };
        let cur = self.current_class.filter(|_| self.has_this())?;
        if self.is_subclass(cur, outer_cid) {
            let slot = self.resolve_this_slot(span);
            return Some(TypedExpr {
                kind: TypedExprKind::LocalGet(slot),
                ty: Type::Class(cur),
                line: span.line,
            });
        }
        self.resolve_outer(span, |a, cid| a.is_subclass(cid, outer_cid)).map(|(outer, _)| outer)
    }

    /// 内部クラスのコンストラクタから、同じく内部クラスである親へ引き渡す外側のインスタンス
    fn super_outer_arg(&self, parent: u16, line: u32) -> Option<TypedExpr> {
        let outer = self.lookup_var("__outer")?;
        self.lookup_class_field(parent, "__outer")
            .filter(|f| f.ty == outer.ty)
            .map(|_| TypedExpr {
                kind: TypedExprKind::LocalGet(outer.slot),
                ty: outer.ty,
                line,
            })
    }

    fn analyze_class_method(
        &mut self,
        cls: &ClassDecl,
        method: &MethodDecl,
        _func_id: u16,
        minfo: &ClassMethodInfo,
    ) -> TypedFunction {
        self.scopes.clear();
        self.next_slot = 0;
        self.max_slot = 0;
        self.current_return_type = minfo.return_type;
        self.returns_boxed = minfo.returns_boxed;
        self.return_width = int_width(&method.return_type);
        self.loop_depth = 0;
        self.switch_depth = 0;
        self.in_static_method = false;

        self.handled_exceptions.push(minfo.throws.clone());
        self.push_scope();
        let cid = self.class_name_to_id[&cls.name];
        let _this_slot = self.declare_var("this", Type::Class(cid), true, true, method.span);

        for (p, &ty) in method.params.iter().zip(minfo.params.iter()) {
            self.declare_param(p, ty);
            if p.ty.base == TypeAnn::BoxedInt && p.ty.dims == 0 {
                let g = self.alloc_boxed_group();
                if let Some(scope) = self.scopes.last_mut() {
                    if let Some(lv) = scope.get_mut(&p.name) {
                        lv.boxed_int_group = Some(g);
                        lv.is_boxed = true;
                    }
                }
            } else if p.ty.base.is_boxed_primitive() {
                if let Some(scope) = self.scopes.last_mut() {
                    if let Some(lv) = scope.get_mut(&p.name) {
                        lv.is_boxed = true;
                    }
                }
            }
        }

        let body = self.analyze_stmts(&method.body);

        self.pop_scope();
        self.handled_exceptions.pop();

        if !method.is_abstract
            && minfo.return_type != Type::Void
            && minfo.return_type != Type::Error
            && stmts_complete(&body)
        {
            self.error(
                format!(
                    "メソッド '{}.{}' は {} 型の値を返す必要がありますが、return 文に到達しない経路があります",
                    cls.name, method.name, minfo.return_type
                ),
                method.span,
            );
        }

        TypedFunction {
            name: format!("{}::{}", cls.name, method.name),
            param_count: (method.params.len() + 1) as u8,
            capture_count: 0,
            local_count: self.max_slot,
            return_type: minfo.return_type,
            body,
            frame: JvmFrame { has_this: true, params: self.jvm_params(&method.params), ..JvmFrame::default() },
        }
    }

    fn analyze_method(&mut self, method: &MethodDecl, sig: &FuncSig) -> TypedFunction {
        self.scopes.clear();
        self.next_slot = 0;
        self.max_slot = 0;
        self.current_return_type = sig.return_type;
        self.returns_boxed = !self.primitive_funcs.contains(&sig.id);
        self.return_width = int_width(&method.return_type);
        self.loop_depth = 0;
        self.switch_depth = 0;
        self.in_static_method = method.is_static;

        self.handled_exceptions.push(sig.throws.clone());
        self.push_scope();
        let mut body = Vec::with_capacity(method.body.len());
        let param_count = if sig.is_main_with_args {
            // 起動時の引数はいつも空なので、引数を空の配列で初期化する
            let ty = Type::Array(ElemType::String, 1);
            let line = method.span.line;
            let slot = self.declare_var(&method.params[0].name, ty, false, true, method.params[0].span);
            let value = TypedExpr { kind: TypedExprKind::BuildArray(Vec::new()), ty, line };
            body.push(TypedStmt {
                kind: TypedStmtKind::ExprStmt(TypedExpr {
                    kind: TypedExprKind::Assign { slot, op: AssignOp::Assign, value: Box::new(value) },
                    ty,
                    line,
                }),
                line,
            });
            0
        } else {
            for (p, &ty) in method.params.iter().zip(sig.params.iter()) {
                self.declare_param(p, ty);
                if p.ty.base == TypeAnn::BoxedInt && p.ty.dims == 0 {
                    let g = self.alloc_boxed_group();
                    if let Some(scope) = self.scopes.last_mut() {
                        if let Some(lv) = scope.get_mut(&p.name) {
                            lv.boxed_int_group = Some(g);
                        }
                    }
                }
            }
            method.params.len() as u8
        };

        body.extend(self.analyze_stmts(&method.body));

        self.pop_scope();
        self.handled_exceptions.pop();

        if sig.return_type != Type::Void
            && sig.return_type != Type::Error
            && stmts_complete(&body)
        {
            self.error(
                format!(
                    "メソッド '{}' は {} 型の値を返す必要がありますが、return 文に到達しない経路があります",
                    method.name, sig.return_type
                ),
                method.span,
            );
        }

        TypedFunction {
            name: method.name.clone(),
            param_count,
            capture_count: 0,
            local_count: self.max_slot,
            return_type: sig.return_type,
            body,
            frame: JvmFrame { has_this: !method.is_static, params: self.jvm_params(&method.params), ..JvmFrame::default() },
        }
    }

    fn analyze_stmt(&mut self, stmt: &Stmt) -> TypedStmt {
        let line = stmt.span.line;
        let kind = match &stmt.kind {
            StmtKind::Empty => TypedStmtKind::Empty,
            StmtKind::LocalClass(name) => {
                self.analyze_local_class(name);
                TypedStmtKind::Empty
            }
            StmtKind::Yield(expr) => {
                let expected = self.yield_types.last().copied().flatten();
                let te = self.analyze_expr_with_expected(expr, expected);
                self.note_arm_type(&te);
                let te = match expected {
                    Some(ty) => self.coerce_for_assignment(te, ty, expr.span, "switch 式の値"),
                    None => te,
                };
                if let Some(top) = self.yield_types.last_mut() {
                    top.get_or_insert(te.ty);
                }
                TypedStmtKind::Yield(te)
            }
            StmtKind::Block(stmts) => {
                self.push_scope();
                let typed = self.analyze_stmts(stmts);
                self.pop_scope();
                TypedStmtKind::Block(typed)
            }
            StmtKind::Multi(stmts) => {
                // 先頭の空文は、`{ }` のブロックと区別するための印（`is_multi_decl`）
                let mut typed = Vec::with_capacity(stmts.len() + 1);
                typed.push(TypedStmt { kind: TypedStmtKind::Empty, line });
                for s in stmts {
                    typed.push(self.analyze_stmt(s));
                }
                TypedStmtKind::Block(typed)
            }
            StmtKind::VarDecl {
                is_final,
                ty,
                name,
                init,
            } => {
                if let Some(init) = init {
                    self.check_lambda_target(ty, init);
                }
                let (resolved_ty, typed_init) = if ty.base == TypeAnn::Var && ty.dims == 0 {
                    match init {
                        None => {
                            self.error(
                                format!("var 宣言 '{}' には初期値が必要です", name),
                                stmt.span,
                            );
                            (Type::Error, None)
                        }
                        Some(expr) => {
                            let te = self.analyze_expr(expr);
                            if te.ty == Type::Void {
                                self.error(
                                    format!("void 型の式で var 変数 '{}' を初期化できません", name),
                                    expr.span,
                                );
                                (Type::Error, None)
                            } else if te.ty == Type::Null {
                                self.error(
                                    format!(
                                        "null だけでは var 変数 '{}' の型を推論できません（String 等を明示してください）",
                                        name
                                    ),
                                    expr.span,
                                );
                                (Type::Error, None)
                            } else {
                                (te.ty, Some(te))
                            }
                        }
                    }
                } else {
                    let declared = self.resolve_type_ref(ty, stmt.span, false, false);
                    let is_boxed_decl = ty.dims == 0 && ty.base.is_boxed_primitive();
                    let is_prim_decl = ty.dims == 0 && ty.base.is_primitive();
                    let is_boxed_array = ty.dims > 0 && ty.base.is_boxed_primitive();
                    let saved_comp_param = self.comparator_lambda_param;
                    let decl_generic_arg0 = if !ty.type_args.is_empty() {
                        Some(self.resolve_type_ann(&ty.type_args[0], stmt.span, false, false))
                    } else {
                        None
                    };
                    if matches!(ty.base, TypeAnn::Named(ref n) if n == "PriorityQueue")
                        || matches!(declared, Type::Class(cid) if self.classes[cid as usize].is_interface)
                    {
                        self.comparator_lambda_param = decl_generic_arg0;
                    }
                    self.literal_width = match ty.dims {
                        0 => 0,
                        _ if is_boxed_array => 0,
                        _ => int_width(ty),
                    };
                    self.literal_kind = ArrayKind::of(ty);
                    let typed_init = init.as_ref().map(|expr| {
                        self.next_lambda_takes_primitive = closures::is_lambda_like(expr) && boxing::takes_primitive(ty);
                        let te = if is_boxed_array {
                            if let ExprKind::ArrayLiteral { elem_ty: None, elements } = &expr.kind {
                                let elem_expected = declared.array_element_type();
                                let mut typed_elems = Vec::with_capacity(elements.len());
                                for el in elements {
                                    let is_nested = matches!(el.kind, ExprKind::ArrayLiteral { .. });
                                    self.literal_kind = if is_nested { Some(ArrayKind::Boxed) } else { None };
                                    let el_te = self.analyze_expr_with_expected(el, elem_expected);
                                    let el_te = if el_te.ty == Type::Null {
                                        el_te
                                    } else if let Some(et) = elem_expected {
                                        self.coerce_for_assignment(el_te, et, el.span, "配列要素")
                                    } else {
                                        el_te
                                    };
                                    typed_elems.push(el_te);
                                }
                                TypedExpr {
                                    kind: TypedExprKind::BuildArray(typed_elems),
                                    ty: declared,
                                    line: expr.span.line,
                                }
                            } else {
                                self.analyze_expr_with_expected(expr, Some(declared))
                            }
                        } else {
                            self.analyze_expr_with_expected(expr, Some(declared))
                        };
                        if is_boxed_decl && te.ty == Type::Null {
                            te
                        } else {
                            if is_boxed_decl {
                                self.check_boxing(&te, declared, expr.span);
                            }
                            if ty.dims == 0 {
                                self.check_narrowing(&te, int_width(ty), expr.span);
                            }
                            let coerced = self.coerce_declared(te, declared, !is_prim_decl, expr.span, &format!("変数 '{}'", name));
                            if is_prim_decl && self.may_be_null_boxed(&coerced) {
                                let l = coerced.line;
                                let cty = coerced.ty;
                                TypedExpr {
                                    kind: TypedExprKind::UnboxCheck(Box::new(coerced)),
                                    ty: cty,
                                    line: l,
                                }
                            } else {
                                coerced
                            }
                        }
                    });
                    self.comparator_lambda_param = saved_comp_param;
                    self.literal_width = 0;
                    (declared, typed_init)
                };

                // `boolean b = o instanceof P p;` の p は、次の文からは使えない
                if let Some(init) = init {
                    self.hide_vars(&pattern_vars(init, true));
                    self.hide_vars(&pattern_vars(init, false));
                }
                let slot = self.declare_var(
                    name,
                    resolved_ty,
                    *is_final,
                    typed_init.is_some(),
                    stmt.span,
                );
                if !ty.type_args.is_empty() {
                    let g0 = self.resolve_type_ann(&ty.type_args[0], stmt.span, false, false);
                    if let Some(scope) = self.scopes.last_mut() {
                        if let Some(lv) = scope.get_mut(name) {
                            lv.generic_arg0 = Some(g0);
                        }
                    }
                }
                self.mark_primitive(name, ty);
                if let Some(value) = &typed_init {
                    self.check_declared_lambda(ty, value);
                }
                if let (TypeAnn::Var, Some(e)) = (&ty.base, &typed_init) {
                    let width = self.int_width_of(e);
                    let is_read_only = self.is_read_only(e);
                    let kind = init.as_ref().and_then(|raw| self.inferred_array_kind(raw, e));
                    let iterated = self.iterated_type(e);
                    if let Some(v) = self.scopes.last_mut().and_then(|s| s.get_mut(name)) {
                        v.generic_arg0 = v.generic_arg0.or(iterated);
                        v.int_width = width;
                        v.array_kind = kind;
                        v.is_read_only = is_read_only;
                    }
                }
                let is_constant_type = ty.dims == 0 && (ty.base.is_primitive() || resolved_ty == Type::String);
                if *is_final && is_constant_type {
                    let text = typed_init.as_ref().and_then(|e| self.constant_text(e));
                    if let (Some(text), Some(var)) = (text, self.scopes.last_mut().and_then(|s| s.get_mut(name))) {
                        var.constant = Some(self.constants.len() as u32);
                        self.constants.push(text);
                    }
                }
                let bits = narrow_bits_of(ty);
                if bits != 0 {
                    if let Some(scope) = self.scopes.last_mut() {
                        if let Some(lv) = scope.get_mut(name) {
                            lv.narrow_bits = bits;
                        }
                    }
                }
                let is_wrapper_var = ty.base == TypeAnn::Var
                    && typed_init.as_ref().zip(init.as_ref()).is_some_and(|(e, source)| self.is_wrapper_object(e, source));
                if ty.base == TypeAnn::BoxedInt && ty.dims == 0 {
                    let group = match typed_init.as_ref().and_then(|e| self.boxed_int_group_of(e)) {
                        Some(Some(g)) => g,
                        _ => self.alloc_boxed_group(),
                    };
                    if let Some(scope) = self.scopes.last_mut() {
                        if let Some(lv) = scope.get_mut(name) {
                            lv.boxed_int_group = Some(group);
                            lv.is_boxed = true;
                        }
                    }
                } else if ty.base.is_boxed_primitive() || is_wrapper_var {
                    if let Some(scope) = self.scopes.last_mut() {
                        if let Some(lv) = scope.get_mut(name) {
                            lv.is_boxed = true;
                        }
                    }
                }
                TypedStmtKind::VarDecl {
                    slot,
                    ty: resolved_ty,
                    init: typed_init,
                    width: match resolved_ty {
                        // try-with-resources のために作った変数は、JDK にはない
                        _ if name.starts_with("__primary") => 0,
                        Type::Long | Type::Double if ty.dims == 0 && !ty.base.is_boxed_primitive() => 2,
                        _ => 1,
                    },
                    declared: self.declared_name(stmt.span),
                }
            }
            StmtKind::ExprStmt(expr) => {
                let te = self.analyze_expr(expr);
                TypedStmtKind::ExprStmt(te)
            }
            StmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let pre_init = self.snapshot_initialized();
                self.push_scope();
                let tc = self.analyze_condition(cond, "if 文の条件");
                // `if (!(o instanceof P p)) return;` の p は、then 節では使えず、else 節と後続の文で使える
                let when_false = self.hide_vars(&pattern_vars(cond, false));
                let tt = Box::new(self.analyze_stmt(then_branch));
                let then_init = self.snapshot_initialized();
                self.restore_initialized(&pre_init);
                let when_true = self.hide_vars(&pattern_vars(cond, true));
                self.show_vars(when_false.clone());
                let te = else_branch.as_ref().map(|b| Box::new(self.analyze_stmt(b)));
                self.show_vars(when_true);
                self.pop_scope();
                if let Some(ref else_stmt) = te {
                    let else_init = self.snapshot_initialized();
                    let then_exits = !stmt_completes(&tt);
                    let else_exits = !stmt_completes(else_stmt);
                    self.merge_initialized(&pre_init, &then_init, &else_init, then_exits, else_exits);
                } else if !stmt_completes(&tt) {
                    self.show_vars(when_false);
                }
                TypedStmtKind::If {
                    cond: tc,
                    then_branch: tt,
                    else_branch: te,
                }
            }
            StmtKind::While { cond, body } => {
                let pre_init = self.snapshot_initialized();
                self.push_scope();
                let tc = self.analyze_condition(cond, "while 文の条件");
                let is_const_true = matches!(tc.kind, TypedExprKind::BoolLit(true));
                if matches!(tc.kind, TypedExprKind::BoolLit(false)) {
                    self.error("while の条件が常に false なので、中の文は実行されません（unreachable statement）", cond.span);
                }
                // `while (!(o instanceof P p))` の p は、本体では使えず、ループのあとで使える
                let when_false = self.hide_vars(&pattern_vars(cond, false));
                self.loop_depth += 1;
                self.loop_break_inits.push(Vec::new());
                let tb = Box::new(self.analyze_stmt(body));
                let breaks = self.loop_break_inits.pop().unwrap_or_default();
                self.loop_depth -= 1;
                self.pop_scope();
                self.restore_initialized(&pre_init);
                if is_const_true && !breaks.is_empty() {
                    self.apply_intersection_initialized(&breaks);
                }
                if breaks.is_empty() {
                    self.show_vars(when_false);
                }
                TypedStmtKind::While { cond: tc, body: tb }
            }
            StmtKind::DoWhile { body, cond } => {
                let pre_init = self.snapshot_initialized();
                self.loop_depth += 1;
                self.loop_break_inits.push(Vec::new());
                let tb = Box::new(self.analyze_stmt(body));
                let breaks = self.loop_break_inits.pop().unwrap_or_default();
                self.loop_depth -= 1;
                self.push_scope();
                let tc = self.analyze_condition(cond, "do-while 文の条件");
                let when_false = self.hide_vars(&pattern_vars(cond, false));
                self.pop_scope();
                if breaks.is_empty() {
                    self.show_vars(when_false);
                } else {
                    // 条件が false になって終わるときと、break で抜けるとき
                    let mut ends = breaks;
                    let reaches_cond = stmt_completes(&tb) || flow::has_continue(&tb);
                    if reaches_cond && !matches!(tc.kind, TypedExprKind::BoolLit(true)) {
                        ends.push(self.snapshot_initialized());
                    }
                    self.restore_initialized(&pre_init);
                    self.apply_intersection_initialized(&ends);
                }
                TypedStmtKind::DoWhile { body: tb, cond: tc }
            }
            StmtKind::For {
                init,
                cond,
                update,
                body,
            } => {
                self.push_scope();
                let ti: Vec<TypedStmt> = init.iter().map(|s| self.analyze_stmt(s)).collect();
                let pre_init = self.snapshot_initialized();
                let tc = cond.as_ref().map(|c| self.analyze_condition(c, "for 文の条件"));
                let is_const_true = tc
                    .as_ref()
                    .map_or(true, |c| matches!(c.kind, TypedExprKind::BoolLit(true)));
                if let (Some(c), Some(TypedExpr { kind: TypedExprKind::BoolLit(false), .. })) = (cond, &tc) {
                    self.error("for の条件が常に false なので、中の文は実行されません（unreachable statement）", c.span);
                }
                let when_false = cond.as_ref().map(|c| self.hide_vars(&pattern_vars(c, false))).unwrap_or_default();
                let initial = init.iter().filter_map(|s| match &s.kind {
                    StmtKind::ExprStmt(e) => Some(e),
                    _ => None,
                });
                for e in initial.chain(update) {
                    self.check_for_part(e);
                }
                let tu: Vec<TypedExpr> = update.iter().map(|u| self.analyze_expr(u)).collect();
                self.loop_depth += 1;
                self.loop_break_inits.push(Vec::new());
                let tb = Box::new(self.analyze_stmt(body));
                let breaks = self.loop_break_inits.pop().unwrap_or_default();
                self.loop_depth -= 1;
                self.restore_initialized(&pre_init);
                if is_const_true && !breaks.is_empty() {
                    self.apply_intersection_initialized(&breaks);
                }
                self.pop_scope();
                if breaks.is_empty() {
                    self.show_vars(when_false);
                }
                TypedStmtKind::For {
                    init: ti,
                    cond: tc,
                    update: tu,
                    body: tb,
                }
            }
            StmtKind::ForEach {
                is_final,
                ty,
                name,
                iterable,
                body,
            } => {
                let ti = self.analyze_expr(iterable);
                let iterable_id = self.class_name_to_id.get("Iterable").copied();
                if matches!((ti.ty, iterable_id), (Type::Class(cid), Some(id)) if self.is_subclass(cid, id)) {
                    let (is_final, ty, name) = (*is_final, ty.clone(), name.clone());
                    let element = Stmt { kind: StmtKind::VarDecl { is_final, ty, name, init: None }, span: stmt.span };
                    let rewritten = self.iterator_loop(iterable, element, body, stmt.span);
                    return self.analyze_stmt(&rewritten);
                }
                let ti = self.loop_source(ti);
                let (ti, is_list, inferred_elem) = match ti.ty {
                    Type::Array(_, _) => {
                        let elem = ti.ty.array_element_type().unwrap_or(Type::Error);
                        (ti, false, elem)
                    }
                    Type::List(elem) => (ti, true, elem.to_type()),
                    Type::Builtin(BuiltinClass::PriorityQueue) => {
                        let elem = self.priority_queue_elem(&ti);
                        (TypedExpr { ty: Type::List(elem), ..ti }, true, elem.to_type())
                    }
                    Type::Set(elem) | Type::Collection(elem) => {
                        let l = ti.line;
                        let as_list = TypedExpr {
                            kind: TypedExprKind::CallBuiltin {
                                builtin: BuiltinId::SetToList,
                                args: vec![ti],
                            },
                            ty: Type::List(elem),
                            line: l,
                        };
                        (as_list, true, elem.to_type())
                    }
                    Type::Error => (ti, false, Type::Error),
                    other => {
                        self.error(
                            format!(
                                "拡張 for 文の対象には配列・List・Set が必要です（実際は {} 型です）",
                                self.format_type(other)
                            ),
                            iterable.span,
                        );
                        (ti, false, Type::Error)
                    }
                };

                let item_ty = if ty.base == TypeAnn::Var && ty.dims == 0 {
                    inferred_elem
                } else {
                    let declared = self.resolve_type_ref(ty, stmt.span, false, false);
                    if !self.is_assignable(inferred_elem, declared) {
                        self.error(
                            format!(
                                "拡張 for 文の変数 '{}'（{} 型）に要素型 {} は代入できません",
                                name, declared, inferred_elem
                            ),
                            stmt.span,
                        );
                    }
                    declared
                };

                let iter_slot = self.next_slot;
                let idx_slot = self.next_slot + 1;
                let mod_slot = self.next_slot + 2;
                self.next_slot += 3;
                if self.next_slot > self.max_slot {
                    self.max_slot = self.next_slot;
                }

                let pre_init = self.snapshot_initialized();
                self.push_scope();
                let item_slot = self.declare_var(name, item_ty, *is_final, true, stmt.span);
                let row_kind = ArrayKind::of(ty).or_else(|| self.array_kind(&ti)).filter(|_| item_ty.is_array());
                let item_width = match (&ty.base, ti.ty) {
                    (TypeAnn::Var, Type::Array(_, 1)) if ty.dims == 0 => self.int_width_of(&ti),
                    _ => checks::int_width(ty),
                };
                if let Some(lv) = self.scopes.last_mut().and_then(|s| s.get_mut(name)) {
                    lv.array_kind = row_kind;
                    lv.int_width = item_width;
                    lv.narrow_bits = if item_ty == Type::Int && item_width < 32 { item_width } else { 0 };
                }
                let is_boxed_item = ty.dims == 0 && (ty.base.is_boxed_primitive() || (ty.base == TypeAnn::Var && is_list));
                if let Some(lv) = self.scopes.last_mut().and_then(|s| s.get_mut(name)).filter(|_| is_boxed_item) {
                    lv.is_boxed = true;
                }
                self.loop_depth += 1;
                let tb = Box::new(self.analyze_stmt(body));
                self.loop_depth -= 1;
                self.pop_scope();
                self.restore_initialized(&pre_init);
                self.next_slot -= 3;

                let unboxes_item =
                    ty.dims == 0 && ty.base.is_primitive() && (is_list || self.array_kind(&ti) == Some(ArrayKind::Boxed));
                TypedStmtKind::ForEach {
                    unboxes_item,
                    iterable: ti,
                    is_list,
                    iter_slot,
                    idx_slot,
                    mod_slot,
                    item_slot,
                    body: tb,
                }
            }
            StmtKind::Switch { selector, arms } => {
                let ts = self.analyze_expr(selector);
                self.check_switch_selector(&ts, selector.span);
                let sel_ty = ts.ty;
                let is_enum_sel = matches!(sel_ty, Type::Class(cid) if self.classes[cid as usize].is_enum);
                let _ = is_enum_sel;
                if !sel_ty.is_reference() && !matches!(sel_ty, Type::Int | Type::Char | Type::Double | Type::Boolean | Type::Error) {
                    self.error(
                        format!(
                            "switch 文の対象には使用できない型です（{} 型）",
                            self.format_type(sel_ty)
                        ),
                        selector.span,
                    );
                }

                // Allocate a dedicated hidden slot for the switch selector
                let selector_slot = self.next_slot;
                self.next_slot += 1;
                if self.next_slot > self.max_slot {
                    self.max_slot = self.next_slot;
                }

                let pre_init = self.snapshot_initialized();
                self.switch_depth += 1;
                self.loop_break_inits.push(Vec::new());
                self.push_scope();
                let mut typed_arms = Vec::with_capacity(arms.len());
                let mut has_default = false;
                let mut coverage = SwitchCoverage::default();
                let mut seen_case_keys = std::collections::HashSet::new();
                let mut arm_inits: Vec<Vec<HashMap<String, bool>>> = Vec::new();
                for arm in arms {
                    self.restore_initialized(&pre_init);
                    let has_pattern = arm.labels.iter().any(|l| {
                        matches!(l, SwitchLabel::TypePattern { .. } | SwitchLabel::RecordPattern { .. })
                    });
                    if arm.is_arrow || has_pattern {
                        self.push_scope();
                    }
                    let mut typed_labels = Vec::with_capacity(arm.labels.len());
                    for lbl in &arm.labels {
                        self.check_dominated(&mut coverage, lbl, has_default, arm.span);
                        match lbl {
                            SwitchLabel::Default => {
                                if has_default {
                                    self.error("switch 文に default ラベルが重複しています", arm.span);
                                }
                                has_default = true;
                                typed_labels.push(TypedSwitchLabel::Default);
                            }
                            SwitchLabel::Expr(e) => {
                                if matches!(e.kind, ExprKind::NullLit) {
                                    coverage.is_enhanced = true;
                                    if !seen_case_keys.insert("null".to_string()) {
                                        self.error("switch の case ラベルが重複しています", e.span);
                                    }
                                    self.check_null_label(&ts, e.span);
                                    typed_labels.push(TypedSwitchLabel::Null);
                                } else {
                                    let qualified = Self::qualify_case_label(sel_ty, e);
                                    let e = qualified.as_ref().unwrap_or(e);
                                    let tl = if let (Type::Class(cid), ExprKind::Ident(cname)) = (sel_ty, &e.kind) {
                                        if let Some(&gvar) = self.classes[cid as usize].static_fields.get(cname) {
                                            coverage.enum_slots.insert(gvar.slot);
                                            TypedExpr {
                                                kind: TypedExprKind::GlobalGet(gvar.slot),
                                                ty: gvar.ty,
                                                line: e.span.line,
                                            }
                                        } else {
                                            self.analyze_expr(e)
                                        }
                                    } else {
                                        self.analyze_expr(e)
                                    };
                                    self.check_dominated_constant(&coverage, tl.ty, e.span);
                                    self.check_case_constant(&tl, e.span);
                                    let tl = self.coerce_for_assignment(tl, sel_ty, e.span, "case ラベル");
                                    if let Some(k) = switch_label_key(&tl) {
                                        if matches!(sel_ty, Type::Builtin(_)) {
                                            coverage.builtin_consts.insert(k.clone());
                                        }
                                        if !seen_case_keys.insert(k) {
                                            self.error("switch の case ラベルが重複しています", e.span);
                                        }
                                    }
                                    typed_labels.push(TypedSwitchLabel::Expr(tl));
                                }
                            }
                            SwitchLabel::TypePattern { ty, var_name, guard } => {
                                let target = self.resolve_type_ref(ty, arm.span, false, false);
                                coverage.is_enhanced = true;
                                // `Object` の値に対する `case Number n` だけでは、すべてを受けない
                                let is_partial = self.is_object_like_ref(ty) && self.is_declared_object(selector);
                                if guard.is_none() && !is_partial {
                                    coverage.add_type_pattern(self, target, sel_ty);
                                }
                                self.check_related(sel_ty, target, arm.span);
                                let tag = self.type_ref_to_tag(ty, target, arm.span);
                                let binding_slot = self.next_slot;
                                self.next_slot += 1;
                                if self.next_slot > self.max_slot {
                                    self.max_slot = self.next_slot;
                                }
                                if let Some(scope) = self.scopes.last_mut() {
                                    scope.insert(
                                        var_name.clone(),
                                        LocalVar {
                                            slot: binding_slot,
                                            ty: target,
                                            is_final: false,
                                            initialized: true,
                                            reassigned: false,
                                            captured: false,
                                            boxed_int_group: None,
                                            is_boxed: ty.base.is_boxed_primitive(),
                                            narrow_bits: 0,
                                            generic_arg0: None,
                                            is_primitive: false,
                    is_declared_object: false,
                    written: None,
                    array_kind: None,
                                            maybe_assigned: false,
                                            constant: None,
                                            int_width: 0,
                                            is_read_only: false,
                                        },
                                    );
                                }
                                let typed_guard = guard
                                    .as_ref()
                                    .map(|g| self.analyze_condition(g, "when ガード条件"));
                                typed_labels.push(TypedSwitchLabel::TypePattern {
                                    tag,
                                    binding_slot,
                                    guard: typed_guard,
                                    line: arm.span.line,
                                });
                            }
                            SwitchLabel::RecordPattern { pattern, guard } => {
                                coverage.is_enhanced = true;
                                if guard.is_none() {
                                    coverage.records.push(pattern.clone());
                                }
                                let typed_pat = self.analyze_pattern(pattern, Some(sel_ty), false, arm.span);
                                let typed_guard = guard
                                    .as_ref()
                                    .map(|g| self.analyze_condition(g, "when ガード条件"));
                                typed_labels.push(TypedSwitchLabel::RecordPattern {
                                    pattern: typed_pat,
                                    guard: typed_guard,
                                    line: arm.span.line,
                                });
                            }
                        }
                    }
                    let typed_body = self.analyze_stmts(&arm.body);
                    if arm.is_arrow || has_pattern {
                        self.pop_scope();
                    }
                    if stmts_complete(&typed_body) && !typed_body.is_empty()
                        || typed_body.iter().any(|s| matches!(s.kind, TypedStmtKind::Break(_)))
                    {
                        arm_inits.push(self.snapshot_initialized());
                    }
                    typed_arms.push(TypedSwitchArm {
                        labels: typed_labels,
                        is_arrow: arm.is_arrow,
                        body: typed_body,
                    });
                }
                self.check_pattern_flow(arms, &typed_arms);
                self.pop_scope();
                let _ = self.loop_break_inits.pop();
                self.switch_depth -= 1;
                self.next_slot -= 1;
                self.restore_initialized(&pre_init);
                if has_default && !arm_inits.is_empty() {
                    for (si, scope) in self.scopes.iter_mut().enumerate() {
                        for (k, lv) in scope.iter_mut() {
                            if !lv.initialized
                                && arm_inits
                                    .iter()
                                    .all(|snap| snap.get(si).and_then(|m| m.get(k)).copied().unwrap_or(false))
                            {
                                lv.initialized = true;
                            }
                        }
                    }
                }

                let exhaustive = has_default || (coverage.is_enhanced && self.covers_all(sel_ty, &coverage));
                if coverage.is_enhanced && !exhaustive && sel_ty != Type::Error {
                    self.error(
                        "パターンを使う switch 文が、すべての場合を網羅していません（足りない case か default を追加してください）",
                        stmt.span,
                    );
                }
                TypedStmtKind::Switch {
                    selector: ts,
                    selector_slot,
                    arms: typed_arms,
                    exhaustive,
                }
            }
            StmtKind::TryCatch {
                try_body,
                catches,
                finally_body,
            } => {
                let mut caught_types = Vec::new();
                for c in catches {
                    for part in c.exception_type.split('|') {
                        let t = part.trim();
                        if !t.is_empty() {
                            caught_types.push(t.to_string());
                        }
                    }
                }
                let before = self.snapshot_initialized();
                // try と各 catch のうち、最後まで進んだものの、代入済みの変数
                let mut ends = Vec::new();
                self.handled_exceptions.push(caught_types.clone());
                self.thrown_exceptions.push(Vec::new());
                self.push_scope();
                let mut typed_try = Vec::with_capacity(try_body.len());
                for s in try_body {
                    typed_try.push(self.analyze_stmt(s));
                }
                self.pop_scope();
                self.handled_exceptions.pop();
                let thrown = self.thrown_exceptions.pop().unwrap_or_default();
                for caught in &caught_types {
                    let related = |t: &String| {
                        self.exception_is_subtype_of(t, caught) || self.exception_is_subtype_of(caught, t)
                    };
                    let is_general = matches!(caught.as_str(), "Exception" | "Throwable");
                    let is_known = is_builtin_exception_name(caught) || self.class_name_to_id.contains_key(caught);
                    if is_known && !is_general && self.is_checked_exception(caught) && !thrown.iter().any(related) {
                        let message = format!("検査例外 '{caught}' は、対応する try の中で投げられることがありません");
                        self.error(message, catches[0].span);
                    }
                }
                if let Some(outer) = self.thrown_exceptions.last_mut() {
                    outer.extend(thrown);
                }
                let after_try = self.snapshot_initialized();
                self.mark_maybe_assigned(&after_try);
                if stmts_complete(&typed_try) {
                    ends.push(after_try);
                }

                let mut typed_catches = Vec::with_capacity(catches.len());
                let mut seen_catch_types: Vec<String> = Vec::new();
                for c in catches {
                    let parts: Vec<&str> = c
                        .exception_type
                        .split('|')
                        .map(|p| p.trim())
                        .filter(|p| !p.is_empty())
                        .collect();
                    for &p in &parts {
                        if let Some(prev) = seen_catch_types
                            .iter()
                            .find(|prev| self.exception_is_subtype_of(p, prev))
                        {
                            self.error(
                                format!(
                                    "例外 '{}' は前の catch 節 '{}' で既に捕捉されているため到達できません",
                                    p, prev
                                ),
                                c.span,
                            );
                        }
                    }
                    for (i, &p) in parts.iter().enumerate() {
                        let mut others = parts.iter().enumerate().filter(|&(j, _)| j != i).map(|(_, &q)| q);
                        if let Some(q) = others.find(|q| self.exception_is_subtype_of(p, q)) {
                            self.error(format!("'{p}' は '{q}' に含まれるので、並べて catch することはできません"), c.span);
                        }
                    }
                    for &p in &parts {
                        seen_catch_types.push(p.to_string());
                    }
                    for &p in &parts {
                        let is_user_exception =
                            self.class_name_to_id.get(p).is_some_and(|&cid| self.exception_root(cid).is_some());
                        if !is_user_exception && !is_builtin_exception_name(p) {
                            self.error(format!("'{}' は例外クラスではないため catch できません", p), c.span);
                        }
                    }
                    // 自作例外なら、そのクラスのメソッドやフィールドを使えるようにする
                    let caught = parts.iter().filter_map(|p| {
                        self.class_name_to_id.get(*p).map(|&cid| Type::Class(cid)).or_else(|| Type::exception(p))
                    });
                    let var_ty = caught.reduce(|a, b| self.common_type(a, b, None)).unwrap_or(Type::THROWABLE);
                    self.restore_initialized(&before);
                    self.push_scope();
                    let var_slot = self.declare_var(&c.var_name, var_ty, parts.len() > 1, true, c.span);
                    self.catch_params.push(c.var_name.clone());
                    let mut typed_body = Vec::with_capacity(c.body.len());
                    for s in &c.body {
                        typed_body.push(self.analyze_stmt(s));
                    }
                    self.catch_params.pop();
                    self.pop_scope();
                    let after_catch = self.snapshot_initialized();
                    self.mark_maybe_assigned(&after_catch);
                    if stmts_complete(&typed_body) {
                        ends.push(after_catch);
                    }
                    typed_catches.push(TypedCatch {
                        exception_type: c.exception_type.clone(),
                        var_slot,
                        body: typed_body,
                    });
                }

                self.restore_initialized(&before);
                let typed_finally = finally_body.as_ref().map(|fb| {
                    self.push_scope();
                    let mut out = Vec::with_capacity(fb.len());
                    for s in fb {
                        out.push(self.analyze_stmt(s));
                    }
                    self.pop_scope();
                    out
                });
                self.apply_intersection_initialized(&ends);

                TypedStmtKind::TryCatch {
                    try_body: typed_try,
                    catches: typed_catches,
                    finally_body: typed_finally,
                }
            }
            StmtKind::Assert { cond, message } => {
                let pre_init = self.snapshot_initialized();
                self.analyze_condition(cond, "assert の条件");
                if let Some(message) = message {
                    if self.analyze_expr(message).ty == Type::Void {
                        self.error("assert のメッセージには、値を返す式を書いてください", message.span);
                    }
                }
                self.restore_initialized(&pre_init);
                TypedStmtKind::Empty
            }
            StmtKind::Throw(expr) => {
                let value = self.analyze_expr(expr);
                let is_rethrow = matches!(&expr.kind, ExprKind::Ident(n) if n.starts_with("__") || self.catch_params.contains(n));
                if is_rethrow && matches!(value.ty, Type::Exception(_)) {
                    // try の中でどの例外が起きたかまでは調べない
                    self.note_thrown("Throwable");
                } else if let ExprKind::NewObject { class_name, .. } = &expr.kind {
                    self.check_thrown_exception(class_name, stmt.span);
                } else if let Some(name) = self.exception_name(value.ty) {
                    self.check_thrown_exception(&name, stmt.span);
                }
                if !self.is_throwable_type(value.ty) && !matches!(value.ty, Type::Null | Type::Any | Type::Error) {
                    self.error(
                        format!(
                            "throw できるのは例外オブジェクトだけです（{} 型が指定されました）",
                            self.format_type(value.ty)
                        ),
                        expr.span,
                    );
                }
                TypedStmtKind::Throw(value)
            }
            StmtKind::Labeled { label, stmt } => self.analyze_labeled(label, stmt),
            StmtKind::Break(label) => {
                if let Some(label) = label {
                    self.check_label(label, false, stmt.span);
                } else if self.loop_depth == 0 && self.switch_depth == 0 {
                    self.error(
                        "break 文はループまたは switch 文の中でのみ使用できます",
                        stmt.span,
                    );
                }
                if label.is_none() {
                    let snap = self.snapshot_initialized();
                    if let Some(top) = self.loop_break_inits.last_mut() {
                        top.push(snap);
                    }
                }
                TypedStmtKind::Break(label.clone())
            }
            StmtKind::Continue(label) => {
                if self.loop_depth == 0 {
                    self.error("continue 文はループ（for / while / do-while）の中でのみ使用できます", stmt.span);
                } else if let Some(label) = label {
                    self.check_label(label, true, stmt.span);
                }
                TypedStmtKind::Continue(label.clone())
            }
            StmtKind::Return(expr_opt) => match (self.current_return_type, expr_opt) {
                (Type::Void, None) => {
                    self.check_blank_fields(stmt.span);
                    TypedStmtKind::Return(None)
                }
                (Type::Void, Some(expr)) => {
                    self.error("void 型のメソッドは値を返せません", expr.span);
                    let _ = self.analyze_expr(expr);
                    TypedStmtKind::Return(None)
                }
                (expected, None) => {
                    if expected != Type::Error {
                        self.error(
                            format!("{} 型の戻り値が必要です", expected),
                            stmt.span,
                        );
                    }
                    TypedStmtKind::Return(None)
                }
                (expected, Some(expr)) => {
                    let te = self.analyze_expr_with_expected(expr, Some(expected));
                    if !expected.is_array() {
                        self.check_narrowing(&te, self.return_width, expr.span);
                    }
                    if expected == Type::Object {
                        self.lambda_return = match self.lambda_return {
                            Some(t) if t != te.ty => Some(Type::Object),
                            _ => Some(te.ty),
                        };
                    }
                    let coerced = if te.ty == Type::Null && self.returns_boxed {
                        te
                    } else {
                        let te = if self.returns_boxed { te } else { self.unbox(te) };
                        let te = self.coerce_for_assignment(te, expected, expr.span, "return 文");
                        if !self.returns_boxed && is_value_type(te.ty) && self.is_boxed_value(&te) {
                            let (ty, line) = (te.ty, te.line);
                            TypedExpr { kind: TypedExprKind::UnboxCheck(Box::new(te)), ty, line }
                        } else {
                            te
                        }
                    };
                    TypedStmtKind::Return(Some(coerced))
                }
            },
        };

        TypedStmt { kind, line }
    }

    fn analyze_condition(&mut self, expr: &Expr, context: &str) -> TypedExpr {
        let te = self.analyze_expr(expr);
        if te.ty != Type::Boolean && te.ty != Type::Error {
            self.error(
                format!(
                    "{}は boolean 型である必要があります（実際は {} 型です）",
                    context, te.ty
                ),
                expr.span,
            );
        }
        self.unbox(te)
    }

    fn analyze_expr(&mut self, expr: &Expr) -> TypedExpr {
        self.analyze_expr_with_expected(expr, None)
    }

    fn analyze_expr_with_expected(&mut self, expr: &Expr, expected: Option<Type>) -> TypedExpr {
        if !matches!(expr.kind, ExprKind::ArrayLiteral { .. }) {
            self.literal_kind = None;
        }
        // 深く入れ子になりやすい式は、スタックを多く使う analyze_expr_inner を通さない
        let te = match &expr.kind {
            ExprKind::MethodCall { name, args, .. } if name == LOCK_CHECK => self.analyze_lock(&args[0]),
            ExprKind::MethodCall { target, name, args } => {
                let reported = self.diagnostics.len();
                let call = self.analyze_method_call(target.as_deref(), name, args, expected, expr.span);
                if self.diagnostics.len() == reported {
                    self.check_library_args(target.as_deref(), name, args.len(), &call, expr.span);
                }
                self.check_ambiguous(args, expr.span);
                self.check_lambda_args(name, &call);
                call
            }
            ExprKind::Binary { op, left, right } => self.analyze_binary(*op, left, right, expr.span),
            ExprKind::Ident(name) => {
                if self.lookup_var(name).is_none() {
                    self.check_blank_read(name, expr.span);
                    self.check_later_field(name, expr.span);
                }
                self.analyze_expr_inner(expr, expected)
            }
            ExprKind::FieldAccess { target, name } if matches!(target.kind, ExprKind::This) => {
                self.check_blank_read(name, expr.span);
                self.analyze_expr_inner(expr, expected)
            }
            ExprKind::NewObject { args, .. } => {
                let object = self.analyze_expr_inner(expr, expected);
                self.check_ambiguous(args, expr.span);
                object
            }
            _ => self.analyze_expr_inner(expr, expected),
        };
        match expected {
            Some(target) if matches!(te.ty, Type::Class(_)) => self.to_expected_functional(te, target, expr.span),
            _ => te,
        }
    }

    fn check_ambiguous(&mut self, args: &[Expr], span: Span) {
        if self.is_ambiguous.take() && args.iter().any(|a| matches!(a.kind, ExprKind::NullLit)) {
            self.error("null を渡しているため、どのメソッドを呼ぶのか決められません（(String) null のように型を書いてください）", span);
        }
        if self.is_boxing_ambiguous.take() {
            self.error("引数に合うメソッドが2つ以上あり、どれを呼ぶのか決められません（int と Integer の組み合わせを見直してください）", span);
        }
    }

    fn analyze_expr_inner(&mut self, expr: &Expr, expected: Option<Type>) -> TypedExpr {
        let line = expr.span.line;
        match &expr.kind {
            ExprKind::IntLit(v) => TypedExpr {
                kind: TypedExprKind::IntLit(*v),
                ty: Type::Int,
                line,
            },
            ExprKind::LongLit(v) => TypedExpr {
                kind: TypedExprKind::LongLit(*v),
                ty: Type::Long,
                line,
            },
            ExprKind::FloatLit(v) => TypedExpr {
                kind: TypedExprKind::FloatLit(*v),
                ty: Type::Float,
                line,
            },
            ExprKind::DoubleLit(v) => TypedExpr {
                kind: TypedExprKind::DoubleLit(*v),
                ty: Type::Double,
                line,
            },
            ExprKind::CharLit(c) => TypedExpr {
                kind: TypedExprKind::CharLit(*c),
                ty: Type::Char,
                line,
            },
            ExprKind::BoolLit(b) => TypedExpr {
                kind: TypedExprKind::BoolLit(*b),
                ty: Type::Boolean,
                line,
            },
            ExprKind::StringLit(s) => TypedExpr {
                kind: TypedExprKind::StringLit(self.enum_constant_message(s).unwrap_or_else(|| s.clone())),
                ty: Type::String,
                line,
            },
            ExprKind::ClassLit(name) if self.lookup_type_param(name.trim_end_matches("[]")).is_some() => {
                self.error("型パラメータに .class は付けられません", expr.span);
                error_typed_expr(line)
            }
            ExprKind::ClassLit(name) if name.ends_with("[]") => {
                let base = name.trim_end_matches("[]");
                let dims = ((name.len() - base.len()) / 2) as u8;
                let ty = self.resolve_type_ann(&type_ann_of_name(base), expr.span, false, false);
                let elem = type_to_elem_opt(ty).unwrap_or(ElemType::Object);
                self.class_object(self.format_array_jvm_prefix(elem, dims), line)
            }
            ExprKind::ClassLit(name) => {
                let class = match self.class_name_to_id.get(name) {
                    Some(&cid) => self.classes[cid as usize].jvm_name.clone(),
                    None if name.starts_with(|c: char| c.is_ascii_lowercase()) => name.clone(),
                    None => qualified_name(name),
                };
                self.class_object(class, line)
            }
            ExprKind::NullLit => TypedExpr {
                kind: TypedExprKind::NullLit,
                ty: Type::Null,
                line,
            },
            ExprKind::This => match self.current_class {
                Some(cid) => {
                    self.check_prologue("this", expr.span);
                    let slot = self.resolve_this_slot(expr.span);
                    TypedExpr {
                        kind: TypedExprKind::LocalGet(slot),
                        ty: Type::Class(cid),
                        line,
                    }
                }
                None => {
                    self.error("this はインスタンスメソッドまたはコンストラクタ内でのみ使用できます", expr.span);
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Error,
                        line,
                    }
                }
            },
            // 文法上、ここに来るのは `super.フィールド` のとき
            ExprKind::Super => {
                let parent = self.current_class.filter(|_| self.has_this()).and_then(|cid| self.classes[cid as usize].parent);
                let Some(parent) = parent else {
                    self.error("super は、親クラスを持つクラスのメソッドまたはコンストラクタ内でのみ使用できます", expr.span);
                    return error_typed_expr(line);
                };
                let slot = self.resolve_this_slot(expr.span);
                TypedExpr { kind: TypedExprKind::LocalGet(slot), ty: Type::Class(parent), line }
            }
            ExprKind::Ident(name) => {
                if let Some(var) = self.lookup_var(name) {
                    if !var.initialized {
                        self.error(
                            format!("変数 '{}' は初期化される前に参照されています", name),
                            expr.span,
                        );
                    }
                    TypedExpr {
                        kind: TypedExprKind::LocalGet(var.slot),
                        ty: var.ty,
                        line,
                    }
                } else if let Some((slot, ty)) = self.try_capture_outer_var(name, expr.span) {
                    TypedExpr {
                        kind: TypedExprKind::LocalGet(slot),
                        ty,
                        line,
                    }
                } else if let Some((target, finfo)) = self.resolve_implicit_field(name, expr.span) {
                    TypedExpr {
                        kind: TypedExprKind::GetField {
                            target: Box::new(target),
                            field_idx: finfo.idx,
                        },
                        ty: finfo.ty,
                        line,
                    }
                } else if let Some(gvar) = self.lookup_global_or_static_field(name) {
                    TypedExpr {
                        kind: TypedExprKind::GlobalGet(gvar.slot),
                        ty: gvar.ty,
                        line,
                    }
                } else {
                    if !self.has_this()
                        && self.classes.iter().any(|c| c.fields.iter().any(|f| f.name == *name))
                    {
                        self.error(
                            format!(
                                "static でないフィールド '{}' は static メソッドから直接参照できません（フィールドに static を付けるか、インスタンス経由で参照してください）",
                                name
                            ),
                            expr.span,
                        );
                    } else {
                        self.error(format!("未定義の変数 '{}' です", name), expr.span);
                    }
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Error,
                        line,
                    }
                }
            }
            ExprKind::Cast { target_ty, expr: inner }
                if matches!(inner.kind, ExprKind::Lambda { .. } | ExprKind::MethodRef { .. }) =>
            {
                let ty = TypeRef::scalar(target_ty.clone());
                self.check_lambda_target(&ty, inner);
                let target = self.resolve_type_ref(&ty, expr.span, false, false);
                self.analyze_expr_with_expected(inner, Some(target))
            }
            ExprKind::Cast { target_ty, expr: inner } => {
                let target = self.resolve_type_ann(target_ty, expr.span, false, false);
                // `List.<Number>of(1, 2.5)` は、構文解析で `(List<Number>) List.of(1, 2.5)` にしてある
                let is_explicit = expr.span == inner.span && matches!(inner.kind, ExprKind::MethodCall { .. });
                let ti = self.analyze_expr_with_expected(inner, is_explicit.then_some(target));
                if is_explicit && self.is_assignable(ti.ty, target) {
                    return TypedExpr { ty: target, ..ti };
                }
                if ti.ty == Type::Error || target == Type::Error {
                    return ti;
                }
                let is_primitive = |t: Type| t.is_numeric() || matches!(t, Type::Char | Type::Boolean);
                if target_ty.is_boxed_primitive() && is_primitive(ti.ty) && is_primitive(target) && ti.ty != target {
                    let shown = ElemType::from_type(target).map_or_else(String::new, |e| e.boxed_display_name());
                    let given = self.format_type(ti.ty);
                    self.error(
                        format!("{given} 型の値を {shown} 型にキャストすることはできません（({}) と書いて変換してください）", self.format_type(target)),
                        expr.span,
                    );
                    return error_typed_expr(line);
                }
                // `Optional.<String>empty()` は、構文解析で `(Optional<String>) Optional.empty()` にしてある
                let is_empty = matches!(&inner.kind, ExprKind::MethodCall { args, .. } if args.is_empty())
                    && matches!(
                        (ti.ty, target),
                        (Type::Optional(ElemType::Object), Type::Optional(_)) | (Type::Stream(ElemType::Object), Type::Stream(_))
                    );
                if is_empty {
                    return TypedExpr { ty: target, ..ti };
                }
                if let (Type::Class(_), Type::Class(_)) = (ti.ty, target) {
                    self.check_related(ti.ty, target, expr.span);
                }
                let written = TypeRef::scalar(target_ty.clone());
                if matches!(ti.ty, Type::Object | Type::Any) && self.is_object_like_ref(&written) {
                    let tag = self.type_ref_to_tag(&written, target, expr.span);
                    return TypedExpr { kind: TypedExprKind::CheckCast { expr: Box::new(ti), tag }, ty: target, line };
                }
                let converted = if target_ty == &TypeAnn::Int && ti.ty == Type::Int && matches!(self.int_width_of(&ti), 8 | 16) {
                    // `(int) b` は、もう `byte` ではない
                    let kind = match self.const_value(&ti) {
                        Some(n) => TypedExprKind::IntLit(n),
                        None => TypedExprKind::ConvertNum { expr: Box::new(ti), from: Type::Int, to: Type::Int },
                    };
                    TypedExpr { kind, ty: target, line }
                } else if ti.ty == target {
                    ti
                } else {
                    match (ti.ty, target) {
                        (Type::Null, t) if t.is_reference() || target_ty.is_boxed_primitive() => TypedExpr { kind: ti.kind, ty: t, line },
                        (Type::Object | Type::Any, t)
                            if !matches!(t, Type::Class(_)) && self.expected_lambda_signature(Some(t)).is_some() =>
                        {
                            TypedExpr { kind: ti.kind, ty: t, line }
                        }
                        (a, b) if a.is_numeric() && b.is_numeric() => convert_numeric(ti, b),
                        (Type::Object | Type::Any, Type::Int) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Int,
                            },
                            ty: Type::Int,
                            line,
                        },
                        (Type::Object | Type::Any, Type::Long) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Long,
                            },
                            ty: Type::Long,
                            line,
                        },
                        (Type::Object | Type::Any, Type::Float) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Float,
                            },
                            ty: Type::Float,
                            line,
                        },
                        (Type::Object | Type::Any, Type::Double) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Double,
                            },
                            ty: Type::Double,
                            line,
                        },
                        (Type::Object | Type::Any, Type::Char) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Char,
                            },
                            ty: Type::Char,
                            line,
                        },
                        (Type::Object | Type::Any, Type::Boolean) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Boolean,
                            },
                            ty: Type::Boolean,
                            line,
                        },
                        (Type::Object | Type::Any, Type::Collection(_))
                        | (Type::Collection(_), Type::List(_) | Type::Set(_)) => TypedExpr {
                            kind: TypedExprKind::CheckCast { expr: Box::new(ti), tag: self.type_to_tag(target, expr.span) },
                            ty: target,
                            line,
                        },
                        (from, Type::Collection(_)) if self.fits_prelude(from, target) => {
                            TypedExpr { kind: ti.kind, ty: target, line }
                        }
                        (Type::Object | Type::Any, Type::Set(e)) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Set,
                            },
                            ty: Type::Set(e),
                            line,
                        },
                        (Type::Object | Type::Any, Type::Map(k, v)) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Map,
                            },
                            ty: Type::Map(k, v),
                            line,
                        },
                        (Type::Object | Type::Any, Type::Optional(e)) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Optional,
                            },
                            ty: Type::Optional(e),
                            line,
                        },
                        (Type::Object, Type::Any) => TypedExpr { kind: ti.kind, ty: Type::Any, line },
                        (Type::Object | Type::Any, Type::String) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::String,
                            },
                            ty: Type::String,
                            line,
                        },
                        (from, Type::Exception(_)) if from == Type::Object || self.is_throwable_type(from) => {
                            let written = TypeRef::scalar(target_ty.clone());
                            TypedExpr {
                                kind: TypedExprKind::CheckCast {
                                    expr: Box::new(ti),
                                    tag: self.type_ref_to_tag(&written, target, expr.span),
                                },
                                ty: target,
                                line,
                            }
                        }
                        (from, to) if self.backing_fits(from, to) => TypedExpr { kind: ti.kind, ty: target, line },
                        (from, Type::Class(cid))
                            if matches!(from, Type::Object | Type::Any | Type::Exception(_) | Type::Class(_))
                                || self.backing_fits(target, from) =>
                        TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Class(self.origin(cid)),
                            },
                            ty: Type::Class(cid),
                            line,
                        },
                        (Type::Array(_, 1), Type::Array(ElemType::Object, 1)) if !self.is_primitive_array(&ti) => {
                            TypedExpr { kind: ti.kind, ty: target, line }
                        }
                        (Type::Array(ElemType::Object, d1), Type::Array(e, d2)) if d1 == d2 => TypedExpr {
                            kind: ti.kind,
                            ty: Type::Array(e, d2),
                            line,
                        },
                        (Type::Object | Type::Any, Type::Array(e, d)) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::Array(self.written_array_type(target_ty, target)),
                            },
                            ty: Type::Array(e, d),
                            line,
                        },
                        (Type::Object | Type::Any, Type::List(e)) => TypedExpr {
                            kind: TypedExprKind::CheckCast {
                                expr: Box::new(ti),
                                tag: TypeTag::List,
                            },
                            ty: Type::List(e),
                            line,
                        },
                        (Type::List(e), Type::List(_)) => TypedExpr {
                            kind: ti.kind,
                            ty: Type::List(e),
                            line,
                        },
                        (Type::Set(e), Type::Set(_)) => TypedExpr {
                            kind: ti.kind,
                            ty: Type::Set(e),
                            line,
                        },
                        (Type::Map(k, v), Type::Map(_, _)) => TypedExpr {
                            kind: ti.kind,
                            ty: Type::Map(k, v),
                            line,
                        },
                        (_, Type::Object) => TypedExpr {
                            kind: ti.kind,
                            ty: Type::Object,
                            line,
                        },
                        (Type::Builtin(BuiltinClass::NumberFormat), Type::Builtin(BuiltinClass::DecimalFormat)) => TypedExpr {
                            kind: TypedExprKind::CheckCast { expr: Box::new(ti), tag: TypeTag::Builtin(BuiltinClass::DecimalFormat) },
                            ty: target,
                            line,
                        },
                        (Type::Builtin(BuiltinClass::DecimalFormat), Type::Builtin(BuiltinClass::NumberFormat)) => {
                            TypedExpr { kind: ti.kind, ty: target, line }
                        }
                        // `(T) e` は、実行時には何も調べない
                        (from, Type::Any)
                            if (from.is_numeric() && from != Type::Char
                                || !matches!(target_ty, TypeAnn::Named(n) if self.number_type_params.contains(n)))
                                && (!is_value_type(from)
                                    || self.is_boxed_value(&ti)
                                    || matches!(&inner.kind, ExprKind::MethodCall { name, .. } if name == "valueOf")) =>
                        {
                            TypedExpr { kind: ti.kind, ty: Type::Any, line }
                        }
                        _ => {
                            self.error(
                                format!(
                                    "{} 型を {} 型にキャストできません",
                                    self.format_type(ti.ty),
                                    self.format_type(target)
                                ),
                                expr.span,
                            );
                            return TypedExpr {
                                kind: TypedExprKind::NullLit,
                                ty: Type::Error,
                                line,
                            };
                        }
                    }
                };
                match target_ty {
                    TypeAnn::Byte => TypedExpr {
                        kind: TypedExprKind::IntToByte(Box::new(converted)),
                        ty: Type::Int,
                        line,
                    },
                    TypeAnn::Short => TypedExpr {
                        kind: TypedExprKind::IntToShort(Box::new(converted)),
                        ty: Type::Int,
                        line,
                    },
                    // `(Integer) 5` は、`f(int)` より `f(Integer)` に合う
                    ann if ann.is_boxed_primitive() && !matches!(converted.kind, TypedExprKind::CheckCast { .. }) => {
                        TypedExpr {
                            ty: converted.ty,
                            kind: TypedExprKind::CheckCast {
                                tag: self.type_to_tag(converted.ty, expr.span),
                                expr: Box::new(converted),
                            },
                            line,
                        }
                    }
                    ann if ann.is_primitive()
                        && (matches!(converted.kind, TypedExprKind::CheckCast { .. }) || self.is_nullable_boxed(&converted)) =>
                    {
                        TypedExpr {
                            ty: converted.ty,
                            kind: TypedExprKind::UnboxCheck(Box::new(converted)),
                            line,
                        }
                    }
                    _ => converted,
                }
            }
            ExprKind::InstanceOf { expr: inner, target_ty, binding, record_pattern } => {
                let ti = self.analyze_expr(inner);
                if let Some(pat) = record_pattern {
                    let temp_slot = self.next_slot;
                    self.next_slot += 1;
                    if self.next_slot > self.max_slot {
                        self.max_slot = self.next_slot;
                    }
                    let typed_pat = self.analyze_pattern(pat, Some(ti.ty), false, expr.span);
                    return TypedExpr {
                        kind: TypedExprKind::InstanceOfRecord {
                            expr: Box::new(ti),
                            temp_slot,
                            pattern: typed_pat,
                        },
                        ty: Type::Boolean,
                        line,
                    };
                }
                let target = self.resolve_type_ref(target_ty, expr.span, false, false);
                self.check_primitive_pattern(target_ty, expr.span);
                self.check_related(ti.ty, target, expr.span);
                if self.is_declared_object(inner) && matches!(&target_ty.base, TypeAnn::Named(n) if self.lookup_type_param(n).is_some()) {
                    self.error("型パラメータの型かどうかは、実行時に調べられません", expr.span);
                }
                if self.is_declared_object(inner) && target_ty.type_args.iter().any(|a| *a != TypeAnn::Object) {
                    self.error("Object 型の値の型引数は実行時に調べられません（List<?> のように書いてください）", expr.span);
                }
                let tag = self.type_ref_to_tag(target_ty, target, expr.span);
                let binding_slot = if let Some(var_name) = binding {
                    if var_name == "_" {
                        None
                    } else {
                        let slot = self.next_slot;
                        self.next_slot += 1;
                        if self.next_slot > self.max_slot {
                            self.max_slot = self.next_slot;
                        }
                        if let Some(scope) = self.scopes.last_mut() {
                            scope.insert(
                                var_name.clone(),
                                LocalVar {
                                    slot,
                                    ty: target,
                                    is_final: false,
                                    initialized: true,
                                    reassigned: false,
                                    captured: false,
                                    boxed_int_group: None,
                                    is_boxed: target_ty.base.is_boxed_primitive(),
                                    narrow_bits: 0,
                                    generic_arg0: None,
                                    is_primitive: false,
                    is_declared_object: false,
                    written: None,
                    array_kind: None,
                                    maybe_assigned: false,
                                    constant: None,
                                    int_width: 0,
                                    is_read_only: false,
                                },
                            );
                        }
                        Some(slot)
                    }
                } else {
                    None
                };
                TypedExpr {
                    kind: TypedExprKind::InstanceOf {
                        expr: Box::new(ti),
                        tag,
                        binding_slot,
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            ExprKind::Unary { op, operand } => {
                let to = self.analyze_expr(operand);
                let to = self.unbox(to);
                match op {
                    UnaryOp::Neg | UnaryOp::Pos => {
                        if !to.ty.is_numeric() && to.ty != Type::Error {
                            self.error(
                                format!("単項演算子は数値型（int / double / char）にのみ使用できます（実際は {} 型です）", to.ty),
                                expr.span,
                            );
                        }
                        let to = if to.ty == Type::Char {
                            promote_char_to_int(to)
                        } else {
                            to
                        };
                        let ty = to.ty;
                        TypedExpr {
                            kind: TypedExprKind::Unary {
                                op: *op,
                                operand: Box::new(to),
                            },
                            ty,
                            line,
                        }
                    }
                    UnaryOp::Not => {
                        if to.ty != Type::Boolean && to.ty != Type::Error {
                            self.error(
                                format!("'!' 演算子は boolean 型にのみ使用できます（実際は {} 型です）", to.ty),
                                expr.span,
                            );
                        }
                        TypedExpr {
                            kind: TypedExprKind::Unary {
                                op: UnaryOp::Not,
                                operand: Box::new(to),
                            },
                            ty: Type::Boolean,
                            line,
                        }
                    }
                    UnaryOp::BitNot => {
                        let to = if to.ty == Type::Char { promote_char_to_int(to) } else { to };
                        if to.ty != Type::Int && to.ty != Type::Error {
                            self.error(
                                format!("'~' 演算子は整数型にのみ使用できます（実際は {} 型です）", to.ty),
                                expr.span,
                            );
                        }
                        TypedExpr {
                            kind: TypedExprKind::Unary {
                                op: UnaryOp::BitNot,
                                operand: Box::new(to),
                            },
                            ty: Type::Int,
                            line,
                        }
                    }
                }
            }
            ExprKind::Update {
                name,
                name_span,
                op,
                is_prefix,
            } => match self.lookup_var(name) {
                Some(var) => {
                    if var.is_final {
                        self.error(
                            format!("final 変数 '{}' の値は変更できません", name),
                            *name_span,
                        );
                    }
                    if !var.initialized {
                        self.error(
                            format!("変数 '{}' は初期化される前に変更されています", name),
                            *name_span,
                        );
                    }
                    if var.captured {
                        self.error(
                            format!(
                                "ラムダ式や匿名クラスから参照するローカル変数 '{}' は final または実質的に final である必要があります",
                                name
                            ),
                            *name_span,
                        );
                    }
                    if let Some(v) = self.lookup_var_mut(name) {
                        v.reassigned = true;
                    }
                    if !var.ty.is_numeric() && var.ty != Type::Error {
                        self.error(
                            format!(
                                "'++' / '--' は数値型（int / double）の変数にのみ使用できます（'{}' は {} 型です）",
                                name, var.ty
                            ),
                            expr.span,
                        );
                    }
                    if var.narrow_bits != 0 {
                        return self.build_compound_assign(
                            TypedPlace::Local(var.slot),
                            var.ty,
                            var.narrow_bits,
                            CompoundRhs::update(*op, *is_prefix, line),
                            expr.span,
                        );
                    }
                    TypedExpr {
                        kind: TypedExprKind::Update {
                            slot: var.slot,
                            op: *op,
                            is_prefix: *is_prefix,
                        },
                        ty: var.ty,
                        line,
                    }
                }
                None => {
                    if let Some((target, finfo)) = self.resolve_implicit_field(name, expr.span) {
                        self.reject_captured_assign(&target, &finfo, *name_span);
                        self.check_final_field(&finfo, false, *name_span);
                        return self.build_compound_assign(
                            TypedPlace::Field {
                                target: Box::new(target),
                                field_idx: finfo.idx,
                            },
                            finfo.ty,
                            finfo.narrow_bits,
                            CompoundRhs::update(*op, *is_prefix, line),
                            expr.span,
                        );
                    }
                    if let Some(gvar) = self.lookup_global_or_static_field(name) {
                        if gvar.is_final {
                            self.error(
                                format!("final 変数 '{}' の値は変更できません", name),
                                *name_span,
                            );
                        }
                        return self.build_compound_assign(
                            TypedPlace::Global(gvar.slot),
                            gvar.ty,
                            gvar.narrow_bits,
                            CompoundRhs::update(*op, *is_prefix, line),
                            expr.span,
                        );
                    }
                    if self.is_outer_capture_var(name) {
                        self.error(
                            format!(
                                "ラムダ式の中からは、外のローカル変数 '{}' に代入できません（final または実質的に final である必要があります）",
                                name
                            ),
                            *name_span,
                        );
                    } else if !self.has_this()
                        && self.classes.iter().any(|c| c.fields.iter().any(|f| f.name == *name))
                    {
                        self.error(
                            format!(
                                "static でないフィールド '{}' は static メソッドから直接参照できません（フィールドに static を付けるか、インスタンス経由で参照してください）",
                                name
                            ),
                            *name_span,
                        );
                    } else {
                        self.error(format!("未定義の変数 '{}' です", name), *name_span);
                    }
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Error,
                        line,
                    }
                }
            },
            ExprKind::UpdatePlace { target, op, is_prefix } => {
                let rhs = CompoundRhs::update(*op, *is_prefix, line);
                match &target.kind {
                    ExprKind::FieldAccess { target, name } => {
                        self.analyze_field_compound_assign(target, name, rhs, expr.span)
                    }
                    ExprKind::Index { target, index } => {
                        self.analyze_index_compound_assign(target, index, rhs, expr.span)
                    }
                    _ => {
                        self.error("'++' / '--' は変数に対してのみ使用できます", expr.span);
                        error_typed_expr(line)
                    }
                }
            }
            ExprKind::Assign {
                name,
                name_span,
                op,
                value,
            } => {
                let target_ty = (*op == AssignOp::Assign).then(|| self.assign_target_type(name)).flatten();
                let tv = self.analyze_expr_with_expected(value, target_ty);
                let var = match self.lookup_var_mut(name) {
                    Some(v) => v.clone(),
                    None => {
                        let prologue = if *op == AssignOp::Assign { self.prologue_of.take() } else { None };
                        let place = self.resolve_implicit_field(name, *name_span);
                        self.prologue_of = self.prologue_of.or(prologue);
                        if let Some((target, finfo)) = place {
                            self.reject_captured_assign(&target, &finfo, *name_span);
                            self.check_final_field(&finfo, *op == AssignOp::Assign, *name_span);
                            if let Some(rhs) = CompoundRhs::assign(*op, &tv) {
                                return self.build_compound_assign(
                                    TypedPlace::Field {
                                        target: Box::new(target),
                                        field_idx: finfo.idx,
                                    },
                                    finfo.ty,
                                    finfo.narrow_bits,
                                    rhs,
                                    expr.span,
                                );
                            }
                            self.check_narrowing(&tv, finfo.narrow_bits, value.span);
                            let coerced = self.coerce_declared(
                                tv,
                                finfo.ty,
                                finfo.is_boxed,
                                value.span,
                                &format!("フィールド '{}'", name),
                            );
                            return TypedExpr {
                                kind: TypedExprKind::SetField {
                                    target: Box::new(target),
                                    field_idx: finfo.idx,
                                    value: Box::new(coerced),
                                },
                                ty: finfo.ty,
                                line,
                            };
                        }
                        if let Some(gvar) = self.lookup_global_or_static_field(name) {
                            if gvar.is_final && !(*op == AssignOp::Assign && self.assigns_blank_static(gvar.slot)) {
                                self.error(
                                    format!("final 変数 '{}' に再代入することはできません", name),
                                    *name_span,
                                );
                            }
                            if let Some(rhs) = CompoundRhs::assign(*op, &tv) {
                                return self.build_compound_assign(
                                    TypedPlace::Global(gvar.slot),
                                    gvar.ty,
                                    gvar.narrow_bits,
                                    rhs,
                                    expr.span,
                                );
                            }
                            self.check_narrowing(&tv, gvar.narrow_bits, value.span);
                            let coerced =
                                self.coerce_declared(tv, gvar.ty, self.boxed_globals.contains(&gvar.slot), value.span, &format!("変数 '{}'", name));
                            return TypedExpr {
                                kind: TypedExprKind::GlobalSet {
                                    slot: gvar.slot,
                                    value: Box::new(coerced),
                                },
                                ty: gvar.ty,
                                line,
                            };
                        }
                        if self.is_outer_capture_var(name) {
                            self.error(
                                format!(
                                    "ラムダ式の中からは、外のローカル変数 '{}' に代入できません（final または実質的に final である必要があります）",
                                    name
                                ),
                                *name_span,
                            );
                        } else if !self.has_this()
                            && self.classes.iter().any(|c| c.fields.iter().any(|f| f.name == *name))
                        {
                            self.error(
                                format!(
                                    "static でないフィールド '{}' は static メソッドから直接参照できません（フィールドに static を付けるか、インスタンス経由で参照してください）",
                                    name
                                ),
                                *name_span,
                            );
                        } else {
                            self.error(format!("未定義の変数 '{}' です", name), *name_span);
                        }
                        return TypedExpr {
                            kind: TypedExprKind::NullLit,
                            ty: Type::Error,
                            line,
                        };
                    }
                };

                if var.is_final && (var.initialized || var.maybe_assigned || *op != AssignOp::Assign) {
                    self.error(
                        format!("final 変数 '{}' に再代入することはできません", name),
                        *name_span,
                    );
                }

                if *op != AssignOp::Assign && !var.initialized {
                    self.error(
                        format!("変数 '{}' は初期化される前に複合代入されています", name),
                        *name_span,
                    );
                }

                if var.captured {
                    self.error(
                        format!(
                            "ラムダ式や匿名クラスから参照するローカル変数 '{}' は final または実質的に final である必要があります",
                            name
                        ),
                        *name_span,
                    );
                }
                if var.initialized || var.maybe_assigned || *op != AssignOp::Assign {
                    if let Some(v) = self.lookup_var_mut(name) {
                        v.reassigned = true;
                    }
                }

                if let Some(rhs) = CompoundRhs::assign(*op, &tv) {
                    return self.build_compound_assign(
                        TypedPlace::Local(var.slot),
                        var.ty,
                        var.narrow_bits,
                        rhs,
                        expr.span,
                    );
                }
                if let Some(v) = self.lookup_var_mut(name) {
                    v.initialized = true;
                }
                let coerced = if var.is_boxed && tv.ty == Type::Null {
                    tv
                } else {
                    if var.is_boxed {
                        self.check_boxing(&tv, var.ty, value.span);
                    }
                    if !var.ty.is_array() {
                        self.check_narrowing(&tv, var.int_width, value.span);
                    }
                    let coerced = self.coerce_declared(tv, var.ty, !var.is_primitive, value.span, &format!("変数 '{}'", name));
                    if !var.is_boxed
                        && matches!(
                            var.ty,
                            Type::Int | Type::Long | Type::Float | Type::Double | Type::Char | Type::Boolean
                        )
                        && self.may_be_null_boxed(&coerced)
                    {
                        let l = coerced.line;
                        let cty = coerced.ty;
                        TypedExpr {
                            kind: TypedExprKind::UnboxCheck(Box::new(coerced)),
                            ty: cty,
                            line: l,
                        }
                    } else {
                        coerced
                    }
                };

                TypedExpr {
                    kind: TypedExprKind::Assign {
                        slot: var.slot,
                        op: *op,
                        value: Box::new(coerced),
                    },
                    ty: var.ty,
                    line,
                }
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.push_scope();
                let tc = self.analyze_condition(cond, "三項演算子 '? :' の条件");
                let when_false = self.hide_vars(&pattern_vars(cond, false));
                let tt = self.analyze_expr_with_expected(then_expr, expected);
                let when_true = self.hide_vars(&pattern_vars(cond, true));
                self.show_vars(when_false);
                let te = self.analyze_expr_with_expected(else_expr, expected);
                self.show_vars(when_true);
                self.pop_scope();
                // `Integer` と `int` のどちらかになる式の型は `int` なので、`Integer` の方の `null` は例外になる
                let (tt, te) = match (is_value_type(tt.ty) && is_value_type(te.ty), tt.ty == te.ty) {
                    (true, true) => self.unbox_operands(BinaryOp::Eq, tt, te),
                    (true, false) => (self.unbox(tt), self.unbox(te)),
                    _ => (tt, te),
                };
                let (result_ty, tt, te) = if tt.ty == Type::Error || te.ty == Type::Error {
                    (Type::Error, tt, te)
                } else if tt.ty == te.ty {
                    (tt.ty, tt, te)
                } else if tt.ty == Type::Char
                    && matches!(te.kind, TypedExprKind::IntLit(n) if (0..=65535).contains(&n))
                {
                    let n = match te.kind {
                        TypedExprKind::IntLit(n) => n as u16,
                        _ => 0,
                    };
                    (
                        Type::Char,
                        tt,
                        TypedExpr {
                            kind: TypedExprKind::CharLit(n),
                            ty: Type::Char,
                            line: te.line,
                        },
                    )
                } else if te.ty == Type::Char
                    && matches!(tt.kind, TypedExprKind::IntLit(n) if (0..=65535).contains(&n))
                {
                    let n = match tt.kind {
                        TypedExprKind::IntLit(n) => n as u16,
                        _ => 0,
                    };
                    (
                        Type::Char,
                        TypedExpr {
                            kind: TypedExprKind::CharLit(n),
                            ty: Type::Char,
                            line: tt.line,
                        },
                        te,
                    )
                } else if tt.ty.is_numeric() && te.ty.is_numeric() {
                    let (ty, tt, te) = unify_numeric(tt, te);
                    (ty, tt, te)
                } else if (tt.ty == Type::String && te.ty == Type::Null)
                    || (tt.ty == Type::Null && te.ty == Type::String)
                {
                    (Type::String, tt, te)
                } else if let (Type::List(a), Type::List(b)) = (tt.ty, te.ty) {
                    let elem = if a == ElemType::Object { b } else { a };
                    (Type::List(elem), tt, te)
                } else if let (Type::Set(a), Type::Set(b)) = (tt.ty, te.ty) {
                    let elem = if a == ElemType::Object { b } else { a };
                    (Type::Set(elem), tt, te)
                } else if let (Type::Map(k1, v1), Type::Map(k2, v2)) = (tt.ty, te.ty) {
                    let k = if k1 == ElemType::Object { k2 } else { k1 };
                    let v = if v1 == ElemType::Object { v2 } else { v1 };
                    (Type::Map(k, v), tt, te)
                } else if let (Type::Optional(a), Type::Optional(b)) = (tt.ty, te.ty) {
                    let elem = if a == ElemType::Object { b } else { a };
                    (Type::Optional(elem), tt, te)
                } else if tt.ty.is_reference() && te.ty == Type::Null {
                    (tt.ty, tt, te)
                } else if tt.ty == Type::Null && te.ty.is_reference() {
                    (te.ty, tt, te)
                } else if te.ty == Type::Null && tt.ty != Type::Void {
                    (tt.ty, tt, te)
                } else if tt.ty == Type::Null && te.ty != Type::Void {
                    (te.ty, tt, te)
                } else if tt.ty != Type::Void && te.ty != Type::Void {
                    (self.common_type(tt.ty, te.ty, expected), tt, te)
                } else {
                    self.error(
                        format!(
                            "三項演算子 '? :' の両分岐の型が一致しません（{} 型 と {} 型）",
                            tt.ty, te.ty
                        ),
                        expr.span,
                    );
                    (Type::Error, tt, te)
                };
                TypedExpr {
                    kind: TypedExprKind::Ternary {
                        cond: Box::new(tc),
                        then_expr: Box::new(tt),
                        else_expr: Box::new(te),
                    },
                    ty: result_ty,
                    line,
                }
            }
            ExprKind::FieldAccess { target, name } if name == "this" => match self.class_of_path(target) {
                Some(cid) => self.qualified_this(cid, expr.span),
                None => {
                    self.error("'.this' の前には、囲んでいるクラスの名前が必要です", expr.span);
                    error_typed_expr(line)
                }
            },
            ExprKind::FieldAccess { target, name } => {
                if self.is_compact_this(target) {
                    if let Some(&gvar) = self.globals.get(name) {
                        return TypedExpr {
                            kind: TypedExprKind::GlobalGet(gvar.slot),
                            ty: gvar.ty,
                            line,
                        };
                    }
                }
                let nested = self.class_of_path(target).map(|cid| self.classes[cid as usize].name.clone());
                if let Some(q) = nested.or_else(|| extract_java_qualified_class(target)) {
                    let q = &q;
                    if let Some(&cid) = self.class_name_to_id.get(q) {
                        if let Some(gvar) = self.find_static_field(cid, name) {
                            self.check_static_access(cid, name, expr.span);
                            return TypedExpr {
                                kind: TypedExprKind::GlobalGet(gvar.slot),
                                ty: gvar.ty,
                                line,
                            };
                        }
                    }
                    if q == "String" && name == "CASE_INSENSITIVE_ORDER" {
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "String::CASE_INSENSITIVE_ORDER".to_string(),
                                args: Vec::new(),
                            },
                            ty: Type::Comparator(ElemType::String),
                            line,
                        };
                    }
                    if q == "Math" && name == "PI" {
                        return TypedExpr {
                            kind: TypedExprKind::DoubleLit(std::f64::consts::PI),
                            ty: Type::Double,
                            line,
                        };
                    }
                    if q == "Math" && name == "E" {
                        return TypedExpr {
                            kind: TypedExprKind::DoubleLit(std::f64::consts::E),
                            ty: Type::Double,
                            line,
                        };
                    }
                    if q == "Boolean" && matches!(name.as_str(), "TRUE" | "FALSE") {
                        return TypedExpr { kind: TypedExprKind::BoolLit(name == "TRUE"), ty: Type::Boolean, line };
                    }
                    let small = match (q.as_str(), name.as_str()) {
                        ("Short", "MAX_VALUE") => Some(i32::from(i16::MAX)),
                        ("Short", "MIN_VALUE") => Some(i32::from(i16::MIN)),
                        ("Byte", "MAX_VALUE") => Some(i32::from(i8::MAX)),
                        ("Byte", "MIN_VALUE") => Some(i32::from(i8::MIN)),
                        _ => None,
                    };
                    if let Some(value) = small {
                        return TypedExpr { kind: TypedExprKind::IntLit(value), ty: Type::Int, line };
                    }
                    if let Some(value) = library::character_type(name).filter(|_| q == "Character") {
                        return TypedExpr { kind: TypedExprKind::IntLit(value), ty: Type::Int, line };
                    }
                    if q == "Character" && matches!(name.as_str(), "MAX_VALUE" | "MIN_VALUE") {
                        let value = if name == "MAX_VALUE" { u16::MAX } else { 0 };
                        return TypedExpr { kind: TypedExprKind::CharLit(value), ty: Type::Char, line };
                    }
                    if q == "Long" && name == "MAX_VALUE" {
                        return TypedExpr { kind: TypedExprKind::LongLit(i64::MAX), ty: Type::Long, line };
                    }
                    if q == "Long" && name == "MIN_VALUE" {
                        return TypedExpr { kind: TypedExprKind::LongLit(i64::MIN), ty: Type::Long, line };
                    }
                    if q == "Float" && name == "MAX_VALUE" {
                        return TypedExpr { kind: TypedExprKind::FloatLit(f32::MAX), ty: Type::Float, line };
                    }
                    if q == "Float" && name == "MIN_VALUE" {
                        return TypedExpr { kind: TypedExprKind::FloatLit(f32::from_bits(1)), ty: Type::Float, line };
                    }
                    if q == "Float" && name == "NaN" {
                        return TypedExpr { kind: TypedExprKind::FloatLit(f32::NAN), ty: Type::Float, line };
                    }
                    if q == "Float" && name == "POSITIVE_INFINITY" {
                        return TypedExpr { kind: TypedExprKind::FloatLit(f32::INFINITY), ty: Type::Float, line };
                    }
                    if q == "Float" && name == "NEGATIVE_INFINITY" {
                        return TypedExpr { kind: TypedExprKind::FloatLit(f32::NEG_INFINITY), ty: Type::Float, line };
                    }
                    if q == "System" && matches!(name.as_str(), "in" | "out" | "err") {
                        let class = if name == "in" { BuiltinClass::InputStream } else { BuiltinClass::PrintStream };
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: format!("System::{name}"),
                                args: vec![],
                            },
                            ty: Type::Builtin(class),
                            line,
                        };
                    }
                    if q == "Locale" {
                        let Some(tag) = crate::types::locale_constant(name) else {
                            self.error(format!("Locale に定数 '{name}' は存在しません"), expr.span);
                            return error_typed_expr(line);
                        };
                        let tag = TypedExpr { kind: TypedExprKind::StringLit(tag.to_string()), ty: Type::String, line };
                        return TypedExpr {
                            kind: TypedExprKind::CallNative { name: "Locale::const".to_string(), args: vec![tag] },
                            ty: Type::Builtin(BuiltinClass::Locale),
                            line,
                        };
                    }
                    if let Some((class, names)) = match q.as_str() {
                        "TextStyle" => Some((BuiltinClass::TextStyle, &crate::types::TEXT_STYLES[..])),
                        "FormatStyle" => Some((BuiltinClass::FormatStyle, &crate::types::FORMAT_STYLES[..])),
                        _ => None,
                    } {
                        let Some(index) = names.iter().position(|s| s == name) else {
                            self.error(format!("{q} に定数 '{name}' は存在しません"), expr.span);
                            return error_typed_expr(line);
                        };
                        let index = TypedExpr { kind: TypedExprKind::IntLit(index as i32), ty: Type::Int, line };
                        return TypedExpr {
                            kind: TypedExprKind::CallNative { name: format!("{q}::const"), args: vec![index] },
                            ty: Type::Builtin(class),
                            line,
                        };
                    }
                    if q == "ResolverStyle" {
                        return TypedExpr {
                            kind: TypedExprKind::StringLit(name.clone()),
                            ty: Type::String,
                            line,
                        };
                    }
                    if name == "BYTES" || name == "SIZE" {
                        let bytes = match q.as_str() {
                            "Byte" => Some(1),
                            "Short" | "Character" => Some(2),
                            "Integer" | "Float" => Some(4),
                            "Long" | "Double" => Some(8),
                            _ => None,
                        };
                        if let Some(n) = bytes {
                            let n = if name == "SIZE" { n * 8 } else { n };
                            return TypedExpr { kind: TypedExprKind::IntLit(n), ty: Type::Int, line };
                        }
                    }
                    if q == "LocalTime" && matches!(name.as_str(), "NOON" | "MIDNIGHT") {
                        let int = |n| TypedExpr { kind: TypedExprKind::IntLit(n), ty: Type::Int, line };
                        let hour = if name == "NOON" { 12 } else { 0 };
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "LocalTime::of".to_string(),
                                args: vec![int(hour), int(0)],
                            },
                            ty: Type::Builtin(BuiltinClass::LocalTime),
                            line,
                        };
                    }
                    if q == "Integer" && name == "MAX_VALUE" {
                        return TypedExpr { kind: TypedExprKind::IntLit(i32::MAX), ty: Type::Int, line };
                    }
                    if q == "Integer" && name == "MIN_VALUE" {
                        return TypedExpr { kind: TypedExprKind::IntLit(i32::MIN), ty: Type::Int, line };
                    }
                    if q == "Double" && name == "MAX_VALUE" {
                        return TypedExpr { kind: TypedExprKind::DoubleLit(f64::MAX), ty: Type::Double, line };
                    }
                    if q == "Double" && name == "MIN_VALUE" {
                        return TypedExpr { kind: TypedExprKind::DoubleLit(f64::from_bits(1)), ty: Type::Double, line };
                    }
                    if q == "Double" && name == "NaN" {
                        return TypedExpr { kind: TypedExprKind::DoubleLit(f64::NAN), ty: Type::Double, line };
                    }
                    if q == "Double" && name == "POSITIVE_INFINITY" {
                        return TypedExpr { kind: TypedExprKind::DoubleLit(f64::INFINITY), ty: Type::Double, line };
                    }
                    if q == "Double" && name == "NEGATIVE_INFINITY" {
                        return TypedExpr { kind: TypedExprKind::DoubleLit(f64::NEG_INFINITY), ty: Type::Double, line };
                    }
                    if q == "BigDecimal" && matches!(name.as_str(), "ZERO" | "ONE" | "TWO" | "TEN") {
                        let s = match name.as_str() {
                            "ZERO" => "0",
                            "ONE" => "1",
                            "TWO" => "2",
                            "TEN" => "10",
                            _ => "0",
                        };
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "BigDecimal::new".to_string(),
                                args: vec![TypedExpr { kind: TypedExprKind::StringLit(s.to_string()), ty: Type::String, line }],
                            },
                            ty: Type::Builtin(BuiltinClass::BigDecimal),
                            line,
                        };
                    }
                    if q == "BigInteger" && matches!(name.as_str(), "ZERO" | "ONE" | "TWO" | "TEN") {
                        let s = match name.as_str() {
                            "ZERO" => "0",
                            "ONE" => "1",
                            "TWO" => "2",
                            "TEN" => "10",
                            _ => "0",
                        };
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "BigInteger::new".to_string(),
                                args: vec![TypedExpr { kind: TypedExprKind::StringLit(s.to_string()), ty: Type::String, line }],
                            },
                            ty: Type::Builtin(BuiltinClass::BigInteger),
                            line,
                        };
                    }
                    if q == "RoundingMode"
                        && matches!(
                            name.as_str(),
                            "HALF_UP" | "HALF_DOWN" | "HALF_EVEN" | "UP" | "DOWN" | "CEILING" | "FLOOR" | "UNNECESSARY"
                        )
                    {
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "RoundingMode::const".to_string(),
                                args: vec![TypedExpr { kind: TypedExprKind::StringLit(name.clone()), ty: Type::String, line }],
                            },
                            ty: Type::Builtin(BuiltinClass::RoundingMode),
                            line,
                        };
                    }
                    if q == "ZoneOffset" && matches!(name.as_str(), "UTC" | "MIN" | "MAX") {
                        let hours = match name.as_str() {
                            "MIN" => -18,
                            "MAX" => 18,
                            _ => 0,
                        };
                        let hours = TypedExpr { kind: TypedExprKind::IntLit(hours), ty: Type::Int, line };
                        let kind = TypedExprKind::CallNative { name: "ZoneOffset::ofHours".to_string(), args: vec![hours] };
                        return TypedExpr { kind, ty: Type::Builtin(BuiltinClass::ZoneOffset), line };
                    }
                    if matches!(q.as_str(), "Duration" | "Period") && name == "ZERO" {
                        let zero = TypedExpr { kind: TypedExprKind::IntLit(0), ty: Type::Int, line };
                        let class = if q == "Period" { BuiltinClass::Period } else { BuiltinClass::Duration };
                        let kind = TypedExprKind::CallNative { name: format!("{q}::ofDays"), args: vec![zero] };
                        return TypedExpr { kind, ty: Type::Builtin(class), line };
                    }
                    if q == "DayOfWeek" {
                        let d = match name.as_str() {
                            "MONDAY" => Some(1),
                            "TUESDAY" => Some(2),
                            "WEDNESDAY" => Some(3),
                            "THURSDAY" => Some(4),
                            "FRIDAY" => Some(5),
                            "SATURDAY" => Some(6),
                            "SUNDAY" => Some(7),
                            _ => None,
                        };
                        if let Some(dv) = d {
                            return TypedExpr {
                                kind: TypedExprKind::CallNative {
                                    name: "DayOfWeek::const".to_string(),
                                    args: vec![TypedExpr { kind: TypedExprKind::IntLit(dv), ty: Type::Int, line }],
                                },
                                ty: Type::Builtin(BuiltinClass::DayOfWeek),
                                line,
                            };
                        }
                        self.error(format!("DayOfWeek に定数 '{name}' は存在しません"), expr.span);
                        return error_typed_expr(line);
                    }
                    if q == "Month" {
                        let m = match name.as_str() {
                            "JANUARY" => Some(1),
                            "FEBRUARY" => Some(2),
                            "MARCH" => Some(3),
                            "APRIL" => Some(4),
                            "MAY" => Some(5),
                            "JUNE" => Some(6),
                            "JULY" => Some(7),
                            "AUGUST" => Some(8),
                            "SEPTEMBER" => Some(9),
                            "OCTOBER" => Some(10),
                            "NOVEMBER" => Some(11),
                            "DECEMBER" => Some(12),
                            _ => None,
                        };
                        if let Some(mv) = m {
                            return TypedExpr {
                                kind: TypedExprKind::CallNative {
                                    name: "Month::const".to_string(),
                                    args: vec![TypedExpr { kind: TypedExprKind::IntLit(mv), ty: Type::Int, line }],
                                },
                                ty: Type::Builtin(BuiltinClass::Month),
                                line,
                            };
                        }
                        self.error(format!("Month に定数 '{name}' は存在しません"), expr.span);
                        return error_typed_expr(line);
                    }
                    if q == "ChronoUnit"
                        && matches!(
                            name.as_str(),
                            "NANOS" | "MICROS" | "MILLIS" | "SECONDS" | "MINUTES" | "HOURS" | "HALF_DAYS" | "DAYS" | "WEEKS" | "MONTHS"
                                | "YEARS" | "DECADES" | "CENTURIES"
                        )
                    {
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "ChronoUnit::const".to_string(),
                                args: vec![TypedExpr { kind: TypedExprKind::StringLit(name.clone()), ty: Type::String, line }],
                            },
                            ty: Type::Builtin(BuiltinClass::ChronoUnit),
                            line,
                        };
                    }
                    let time_constant = match (q.as_str(), name.as_str()) {
                        ("LocalDate", "MIN") => Some((BuiltinClass::LocalDate, vec![-999_999_999, 1, 1])),
                        ("LocalDate", "MAX") => Some((BuiltinClass::LocalDate, vec![999_999_999, 12, 31])),
                        ("Instant", "EPOCH") => {
                            let zero = TypedExpr { kind: TypedExprKind::LongLit(0), ty: Type::Long, line };
                            let kind = TypedExprKind::CallNative { name: "Instant::ofEpochSecond".to_string(), args: vec![zero] };
                            return TypedExpr { kind, ty: Type::Builtin(BuiltinClass::Instant), line };
                        }
                        ("LocalDate", "EPOCH") => Some((BuiltinClass::LocalDate, vec![1970, 1, 1])),
                        ("LocalTime", "MIN" | "MIDNIGHT") => Some((BuiltinClass::LocalTime, vec![0, 0])),
                        ("LocalTime", "NOON") => Some((BuiltinClass::LocalTime, vec![12, 0])),
                        ("LocalTime", "MAX") => Some((BuiltinClass::LocalTime, vec![23, 59, 59, 999_999_999])),
                        _ => None,
                    };
                    if let Some((class, parts)) = time_constant {
                        let part = |n| TypedExpr { kind: TypedExprKind::IntLit(n), ty: Type::Int, line };
                        let args = parts.into_iter().map(part).collect();
                        let kind = TypedExprKind::CallNative { name: format!("{}::of", class.display_name()), args };
                        return TypedExpr { kind, ty: Type::Builtin(class), line };
                    }
                    if q == "StandardCharsets" {
                        let cs = match name.as_str() {
                            "UTF_8" => Some("UTF-8"),
                            "US_ASCII" => Some("US-ASCII"),
                            "ISO_8859_1" => Some("ISO-8859-1"),
                            "UTF_16" => Some("UTF-16"),
                            "UTF_16BE" => Some("UTF-16BE"),
                            "UTF_16LE" => Some("UTF-16LE"),
                            _ => None,
                        };
                        if let Some(c) = cs {
                            return TypedExpr {
                                kind: TypedExprKind::CallNative {
                                    name: "Charset::const".to_string(),
                                    args: vec![TypedExpr { kind: TypedExprKind::StringLit(c.to_string()), ty: Type::String, line }],
                                },
                                ty: Type::Builtin(BuiltinClass::Charset),
                                line,
                            };
                        }
                    }
                    if q == "Pattern" {
                        let f = match name.as_str() {
                            "CASE_INSENSITIVE" => Some(2),
                            "MULTILINE" => Some(8),
                            "DOTALL" => Some(32),
                            "UNIX_LINES" => Some(1),
                            "COMMENTS" => Some(4),
                            "LITERAL" => Some(16),
                            "UNICODE_CASE" => Some(64),
                            "CANON_EQ" => Some(128),
                            "UNICODE_CHARACTER_CLASS" => Some(256),
                            _ => None,
                        };
                        if let Some(fv) = f {
                            return TypedExpr {
                                kind: TypedExprKind::IntLit(fv),
                                ty: Type::Int,
                                line,
                            };
                        }
                    }
                    if q == "DateTimeFormatter" {
                        let pat = match name.as_str() {
                            "ISO_LOCAL_DATE" => Some("\u{2}uuuu-MM-dd"),
                            "ISO_DATE" => Some("\u{2}uuuu-MM-dd\u{4}"),
                            // 制御文字は、必要なときだけ付ける部分（VM の `OPTIONAL_FRACTION` など）
                            "ISO_LOCAL_TIME" => Some("HH:mm:ss\u{3}"),
                            "ISO_TIME" => Some("HH:mm:ss\u{3}\u{4}"),
                            "ISO_LOCAL_DATE_TIME" => Some("\u{2}uuuu-MM-dd'T'HH:mm:ss\u{3}"),
                            "ISO_DATE_TIME" => Some("\u{2}uuuu-MM-dd'T'HH:mm:ss\u{3}\u{4}\u{5}"),
                            "ISO_OFFSET_DATE_TIME" => Some("\u{2}uuuu-MM-dd'T'HH:mm:ss\u{3}XXXXX"),
                            "ISO_ZONED_DATE_TIME" => Some("\u{2}uuuu-MM-dd'T'HH:mm:ss\u{3}XXXXX\u{5}"),
                            "BASIC_ISO_DATE" => Some("\u{2}uuuuMMdd"),
                            _ => None,
                        };
                        if let Some(p) = pat {
                            return TypedExpr {
                                kind: TypedExprKind::CallNative {
                                    name: "DateTimeFormatter::ofPattern".to_string(),
                                    args: vec![TypedExpr { kind: TypedExprKind::StringLit(p.to_string()), ty: Type::String, line }],
                                },
                                ty: Type::Builtin(BuiltinClass::DateTimeFormatter),
                                line,
                            };
                        }
                    }
                    if let Some(&cid) = self.class_name_to_id.get(q) {
                        if let Some(gvar) = self.find_static_field(cid, name) {
                            self.check_static_access(cid, name, expr.span);
                            return TypedExpr {
                                kind: TypedExprKind::GlobalGet(gvar.slot),
                                ty: gvar.ty,
                                line,
                            };
                        }
                    }
                }
                if self.report_missing_static(target, name, false, expr.span) {
                    return error_typed_expr(line);
                }
                let tt = self.analyze_expr(target);
                if tt.ty.is_array() && name == "length" {
                    return TypedExpr {
                        kind: TypedExprKind::ArrayLen(Box::new(tt)),
                        ty: Type::Int,
                        line,
                    };
                }
                if let Type::Class(cid) = tt.ty {
                    if let Some(finfo) = self.lookup_class_field(cid, name) {
                        self.check_field_access(cid, &finfo, expr.span);
                        return TypedExpr {
                            kind: TypedExprKind::GetField {
                                target: Box::new(tt),
                                field_idx: finfo.idx,
                            },
                            ty: finfo.ty,
                            line,
                        };
                    }
                }
                if let Type::Class(cid) = tt.ty {
                    if let Some(gvar) = self.find_static_field(cid, name) {
                        self.check_static_access(cid, name, expr.span);
                        return TypedExpr {
                            kind: TypedExprKind::GlobalGet(gvar.slot),
                            ty: gvar.ty,
                            line,
                        };
                    }
                }
                if tt.ty != Type::Error {
                    let msg = if tt.ty == Type::String && name == "length" {
                        "String 型にフィールド '.length' は存在しません（文字列の長さは length ではなく length() メソッドで取得します）".to_string()
                    } else if matches!(tt.ty, Type::List(_) | Type::Set(_) | Type::Map(_, _))
                        && name == "length"
                    {
                        format!(
                            "{} 型にフィールド '.length' は存在しません（要素数は length ではなく size() メソッドで取得します）",
                            self.format_type(tt.ty)
                        )
                    } else {
                        format!(
                            "{} 型にフィールド '.{}' は存在しません",
                            self.format_type(tt.ty),
                            name
                        )
                    };
                    self.error(msg, expr.span);
                }
                TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Error,
                    line,
                }
            }
            ExprKind::FieldAssign {
                target,
                name,
                op,
                value,
            } => {
                if *op != AssignOp::Assign {
                    let place = self.analyze_field_place(target, name, expr.span);
                    let tv = self.analyze_expr(value);
                    return match (place, CompoundRhs::assign(*op, &tv)) {
                        (Some((place, ty, bits)), Some(rhs)) => {
                            self.build_compound_assign(place, ty, bits, rhs, expr.span)
                        }
                        _ => error_typed_expr(line),
                    };
                }
                {
                    {
                        if let Some((q, gvar)) = self.static_place(target, name) {
                            if let Some(cid) = self.class_of_path(target) {
                                self.check_static_access(cid, name, expr.span);
                            }
                            let tv = self.analyze_expr_with_expected(value, Some(gvar.ty));
                            if gvar.is_final {
                                self.error(
                                    format!("final フィールド '{}.{}' に再代入することはできません", q, name),
                                    expr.span,
                                );
                            }
                            self.check_narrowing(&tv, gvar.narrow_bits, value.span);
                            let coerced =
                                self.coerce_declared(tv, gvar.ty, self.boxed_globals.contains(&gvar.slot), value.span, &format!("フィールド '{}.{}'", q, name));
                            return TypedExpr {
                                kind: TypedExprKind::GlobalSet {
                                    slot: gvar.slot,
                                    value: Box::new(coerced),
                                },
                                ty: gvar.ty,
                                line,
                            };
                        }
                    }
                }
                // `super(...)` の前でも、フィールドへの代入はできる
                let prologue = if matches!(target.kind, ExprKind::This) { self.prologue_of.take() } else { None };
                let tt = self.analyze_expr(target);
                self.prologue_of = self.prologue_of.or(prologue);
                let field_ty = match tt.ty {
                    Type::Class(cid) => self.lookup_class_field(cid, name).map(|f| f.ty),
                    _ => None,
                };
                let tv = self.analyze_expr_with_expected(value, field_ty);
                if let Type::Class(cid) = tt.ty {
                    if let Some(finfo) = self.lookup_class_field(cid, name) {
                        self.check_field_access(cid, &finfo, expr.span);
                        self.check_final_field(&finfo, true, expr.span);
                        self.check_narrowing(&tv, finfo.narrow_bits, value.span);
                        let coerced = self.coerce_declared(
                            tv,
                            finfo.ty,
                            finfo.is_boxed,
                            value.span,
                            &format!("フィールド '{}'", name),
                        );
                        return TypedExpr {
                            kind: TypedExprKind::SetField {
                                target: Box::new(tt),
                                field_idx: finfo.idx,
                                value: Box::new(coerced),
                            },
                            ty: finfo.ty,
                            line,
                        };
                    }
                }
                self.report_missing_field(tt.ty, name, expr.span);
                error_typed_expr(line)
            }
            ExprKind::SuperCtorCall { args } => {
                let cid = match self.current_class {
                    Some(c) => c,
                    None => {
                        self.error("super(...) はサブクラスのコンストラクタ内でのみ使用できます", expr.span);
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                    }
                };
                let pid = match self.classes[cid as usize].parent {
                    Some(p) => p,
                    None => {
                        if self.classes[cid as usize].is_exception {
                            return self.analyze_exception_super_call(cid, args, expr.span);
                        }
                        let backing = self.lookup_class_field(cid, "__backing").map(|f| f.ty);
                        if let (Some(_), [init, rest @ ..]) = (backing, &args[..]) {
                            if rest.len() <= 2 {
                                return self.reset_backing(cid, init, rest.get(1), expr.span);
                            }
                        }
                        // 親が `Object` なら、`super()` は何もしない
                        if args.is_empty() && !self.classes[cid as usize].is_record {
                            return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Null, line };
                        }
                        self.error("親クラスが存在しないため super(...) を呼び出せません", expr.span);
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                    }
                };
                let outer = self.super_outer_arg(pid, line);
                let outer_count = usize::from(outer.is_some());
                let ctors = self.classes[pid as usize].constructors.clone();
                let own_args = self.analyze_call_args(args, &ctors, outer_count);
                let typed_args: Vec<TypedExpr> = outer.into_iter().chain(own_args).collect();
                let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                let matched = match self.resolve_ctor_overload(&ctors, &arg_types, &self.boxed_args(&typed_args)) {
                    Some(c) => c,
                    None => {
                        self.error(
                            format!("引数に一致する親クラスのコンストラクタ super(...) が見つかりません"),
                            expr.span,
                        );
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                    }
                };
                let mut call_args = vec![TypedExpr {
                    kind: TypedExprKind::LocalGet(0),
                    ty: Type::Class(cid),
                    line,
                }];
                self.check_super_access(&matched, pid, expr.span);
                let spans = std::iter::repeat_n(expr.span, outer_count).chain(args.iter().map(|a| a.span)).collect();
                call_args.extend(self.coerce_ctor_args(typed_args, spans, &matched, "super(...) の引数", line));
                TypedExpr {
                    kind: TypedExprKind::CallUser {
                        func_id: matched.func_id,
                        args: call_args,
                    },
                    ty: Type::Void,
                    line,
                }
            }
            ExprKind::ThisCtorCall { args } => {
                let cid = match self.current_class {
                    Some(c) => c,
                    None => {
                        self.error("this(...) はコンストラクタ内でのみ使用できます", expr.span);
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                    }
                };
                let ctors = self.classes[cid as usize].constructors.clone();
                let typed_args = self.analyze_call_args(args, &ctors, 0);
                let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                let matched = match self.resolve_ctor_overload(&ctors, &arg_types, &self.boxed_args(&typed_args)) {
                    Some(c) => c,
                    None => {
                        self.error(
                            format!("引数に一致するコンストラクタ this(...) が見つかりません"),
                            expr.span,
                        );
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                    }
                };
                self.ctor_calls.insert(self.current_ctor, (matched.func_id, expr.span));
                let mut call_args = vec![TypedExpr {
                    kind: TypedExprKind::LocalGet(0),
                    ty: Type::Class(cid),
                    line,
                }];
                let spans = args.iter().map(|a| a.span).collect();
                call_args.extend(self.coerce_ctor_args(typed_args, spans, &matched, "this(...) の引数", line));
                TypedExpr {
                    kind: TypedExprKind::CallUser {
                        func_id: matched.func_id,
                        args: call_args,
                    },
                    ty: Type::Void,
                    line,
                }
            }
            ExprKind::NewObject { class_name, args, type_args } => {
                if class_name == "String" {
                    let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                    self.check_exception_args(class_name, &typed_args, expr.span);
                    self.check_null_constructor(class_name, &typed_args, expr.span);
                    // `new String(bytes, "UTF-8")` の、文字コードの名前
                    if typed_args.len() > 1 && typed_args.last().is_some_and(|a| a.ty == Type::String) {
                        self.check_thrown_exception("UnsupportedEncodingException", expr.span);
                    }
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "String::fromBytesOrChars".to_string(),
                            args: typed_args,
                        },
                        ty: Type::String,
                        line,
                    };
                }
                if !self.class_name_to_id.contains_key(class_name) {
                    if let Some(bc) = BuiltinClass::from_name(class_name) {
                        return self.analyze_builtin_new(bc, args, type_args, expected, expr.span);
                    }
                }
                if class_name == "Object" && args.is_empty() {
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Object::new".to_string(),
                            args: Vec::new(),
                        },
                        ty: Type::Object,
                        line,
                    };
                }
                if let Some(ty) = Type::exception(class_name) {
                    let mut typed: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                    self.check_exception_args(class_name, &typed, expr.span);
                    let (msg, cause) = match args.len() {
                        0 => (
                            TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Null, line },
                            TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Null, line },
                        ),
                        1 => {
                            let te = typed.swap_remove(0);
                            let is_index = matches!(te.ty, Type::Int | Type::Long | Type::Char)
                                && class_name.ends_with("IndexOutOfBoundsException");
                            if is_index || self.is_throwable_type(te.ty) {
                                let native = if is_index { "Exception::newFromIndex" } else { "Exception::newFromCause" };
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: native.to_string(),
                                        args: vec![
                                            TypedExpr {
                                                kind: TypedExprKind::StringLit(class_name.clone()),
                                                ty: Type::String,
                                                line,
                                            },
                                            te,
                                        ],
                                    },
                                    ty,
                                    line,
                                };
                            } else {
                                (
                                    to_string_if_needed(te),
                                    TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Null, line },
                                )
                            }
                        }
                        _ => {
                            let c = typed.swap_remove(1);
                            (to_string_if_needed(typed.swap_remove(0)), c)
                        }
                    };
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Exception::new".to_string(),
                            args: vec![
                                TypedExpr {
                                    kind: TypedExprKind::StringLit(class_name.clone()),
                                    ty: Type::String,
                                    line,
                                },
                                msg,
                                cause,
                            ],
                        },
                        ty,
                        line,
                    };
                }
                let cid = match self.class_name_to_id.get(class_name).copied() {
                    Some(id) => id,
                    None if class_name.starts_with("Simple") && class_name.ends_with("Entry") && args.len() == 2 => {
                        return self.analyze_new_entry(args, type_args, class_name != "SimpleEntry", expected, expr.span);
                    }
                    None => {
                        self.error(format!("未定義のクラス '{}' です", class_name), expr.span);
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                    }
                };
                if self.classes[cid as usize].is_interface || self.classes[cid as usize].is_abstract {
                    self.error(
                        format!("抽象クラス / インターフェース '{}' は直接 new できません", class_name),
                        expr.span,
                    );
                }
                if is_anon_class_name(class_name) {
                    return self.analyze_new_anon(cid, args, expr.span);
                }
                self.check_compact_static_new(class_name, expr.span);
                let mut cid = cid;
                if !type_args.is_empty() {
                    let args: Vec<Type> = type_args.iter().map(|a| self.resolve_type_arg(a, expr.span)).collect();
                    self.check_bounds(cid, &args, true, expr.span);
                    cid = self.instantiate(cid, args);
                } else if let Some(Type::Class(e)) = expected.filter(|_| self.is_generic(cid)) {
                    if self.origin(e) == cid {
                        cid = e;
                    }
                }
                let ctors = self.classes[cid as usize].constructors.clone();
                let is_local = self.local_classes.contains(class_name);
                let has_outer = !is_local && self.lookup_class_field(cid, "__outer").is_some();
                // 外側のメソッドの中の `new Inner(...)` は `this.new Inner(...)` と同じ
                // （`outer.new Inner(...)` では、構文解析時に outer が先頭の引数になっている）
                let mut arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
                let outer_given = args.first().is_some_and(|a| a.span.start == expr.span.start);
                let skip = usize::from(has_outer && !outer_given);
                let mut typed_args = self.analyze_call_args(args, &ctors, skip);
                if !outer_given && !is_local {
                    if let Some(outer) = self.implicit_outer_arg(cid, expr.span) {
                        typed_args.insert(0, outer);
                        arg_spans.insert(0, expr.span);
                    } else if has_outer {
                        self.error(
                            format!("内部クラス '{class_name}' を new するには、外側のクラスのインスタンスが必要です（outer.new {class_name}(...) とするか、クラスに static を付けてください）"),
                            expr.span,
                        );
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Class(cid), line };
                    }
                }
                let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                let matched = match self.resolve_ctor_overload(&ctors, &arg_types, &self.boxed_args(&typed_args)) {
                    Some(c) => c,
                    None => {
                        self.error(
                            format!("引数に一致するコンストラクタ '{}' が見つかりません", class_name),
                            expr.span,
                        );
                        return TypedExpr {
                            kind: TypedExprKind::NullLit,
                            ty: Type::Class(cid),
                            line,
                        };
                    }
                };
                if matched.is_private && !self.can_access_private(cid) {
                    self.error(
                        format!("コンストラクタ '{class_name}' は private なので、クラス外から new できません"),
                        expr.span,
                    );
                }
                self.check_invariance(matched.func_id, &matched.params, &typed_args, expr.span);
                for ex in &matched.throws {
                    self.check_thrown_exception(ex, expr.span);
                }
                if self.is_generic(cid) && self.origin(cid) == cid {
                    cid = self.infer_instance(cid, matched.func_id, &arg_types, expr.span);
                }
                let ctx = format!("new {} の引数", class_name);
                let checked_args = self.coerce_ctor_args(typed_args, arg_spans, &matched, &ctx, line);
                let class_id = self.origin(cid);
                TypedExpr {
                    kind: TypedExprKind::NewObject {
                        class_id,
                        ctor_func_id: matched.func_id,
                        args: checked_args,
                        captures: self.local_capture_values(class_id, expr.span),
                    },
                    ty: Type::Class(cid),
                    line,
                }
            }
            ExprKind::MethodCall { .. } | ExprKind::Binary { .. } => {
                unreachable!("analyze_expr_with_expected で処理済み")
            }
            ExprKind::NewList { elem_ty, init, stack, deque, named } => {
                let typed_init = init.as_ref().map(|e| {
                    let value = self.analyze_expr_with_expected(e, expected);
                    self.as_collection(value)
                });
                self.check_collection_source("ArrayList", typed_init.as_ref(), expr.span);
                let resolved_elem = if let Some(ann) = elem_ty {
                    self.resolve_elem_type(ann, expr.span)
                } else if let Some(Type::List(e)) = expected {
                    Some(e)
                } else if let Some(ref ti) = typed_init {
                    match ti.ty {
                        Type::List(e) | Type::Collection(e) | Type::Set(e) => Some(e),
                        Type::Error => None,
                        // `new ArrayList<>(5)` の容量
                        _ => Some(ElemType::Object),
                    }
                } else {
                    Some(ElemType::Object)
                };
                let ty = match resolved_elem {
                    Some(e) => Type::List(e),
                    None => Type::Error,
                };
                let created = if *stack {
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Stack::new".to_string(),
                            args: vec![],
                        },
                        ty,
                        line,
                    }
                } else if *deque {
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "ArrayDeque::new".to_string(),
                            args: typed_init.into_iter().collect(),
                        },
                        ty,
                        line,
                    }
                } else if let Some(ti) = typed_init {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::ListCopy,
                            args: vec![ti],
                        },
                        ty,
                        line,
                    }
                } else {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::ListNew,
                            args: vec![],
                        },
                        ty,
                        line,
                    }
                };
                match named {
                    // ほかは `ArrayList` と同じなので、作ったリストに名前だけ付ける
                    Some(class) => TypedExpr {
                        kind: TypedExprKind::CallNative { name: format!("{class}::of"), args: vec![created] },
                        ty,
                        line,
                    },
                    None => created,
                }
            }
            ExprKind::NewSet { elem_ty, init, linked, sorted } => {
                // TreeSet の引数は、コレクションのほかに Comparator のこともある
                let init_expected = if *sorted {
                    let elem = match (elem_ty, expected) {
                        (Some(ann), _) => self.resolve_elem_type(ann, expr.span),
                        (None, Some(Type::Set(e))) => Some(e),
                        _ => None,
                    };
                    Some(Type::Comparator(elem.unwrap_or(ElemType::Object)))
                } else {
                    expected
                };
                let typed_init = init.as_ref().map(|e| {
                    let value = self.analyze_expr_with_expected(e, init_expected);
                    self.as_collection(value)
                });
                let resolved_elem = if let Some(ann) = elem_ty {
                    self.resolve_elem_type(ann, expr.span)
                } else if let Some(Type::Set(e)) = expected {
                    Some(e)
                } else if let Some(ref ti) = typed_init {
                    match ti.ty {
                        Type::List(e) | Type::Collection(e) | Type::Set(e) | Type::Comparator(e) => Some(e),
                        Type::Class(_) | Type::Builtin(BuiltinClass::PriorityQueue) => Some(ElemType::Object),
                        _ => None,
                    }
                } else {
                    Some(ElemType::Object)
                };
                let ty = match resolved_elem {
                    Some(e) => Type::Set(e),
                    None => Type::Error,
                };
                if *sorted {
                    let args = typed_init.into_iter().collect();
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "TreeSet::new".to_string(),
                            args,
                        },
                        ty,
                        line,
                    }
                } else if *linked {
                    let args = typed_init.into_iter().collect();
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "LinkedHashSet::new".to_string(),
                            args,
                        },
                        ty,
                        line,
                    }
                } else if let Some(ti) = typed_init {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::SetCopy,
                            args: vec![ti],
                        },
                        ty,
                        line,
                    }
                } else {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::SetNew,
                            args: vec![],
                        },
                        ty,
                        line,
                    }
                }
            }
            ExprKind::NewMap { key_ty, val_ty, init, access_order, linked, sorted, legacy, concurrent, is_enum_map } => {
                // TreeMap の引数は、Map のほかに Comparator のこともある
                let init_expected = if *sorted {
                    let key = match (key_ty, expected) {
                        (Some(ann), _) => self.resolve_elem_type(ann, expr.span),
                        (None, Some(Type::Map(k, _))) => Some(k),
                        _ => None,
                    };
                    Some(Type::Comparator(key.unwrap_or(ElemType::Object)))
                } else {
                    None
                };
                let typed_init = init.as_ref().map(|e| {
                    let value = self.analyze_expr_with_expected(e, init_expected);
                    self.as_collection(value)
                });
                self.check_collection_source("HashMap", typed_init.as_ref(), expr.span);
                let resolved = match (key_ty, val_ty) {
                    (Some(k), Some(v)) => {
                        match (
                            self.resolve_elem_type(k, expr.span),
                            self.resolve_elem_type(v, expr.span),
                        ) {
                            (Some(ke), Some(ve)) => Some((ke, ve)),
                            _ => None,
                        }
                    }
                    _ => match expected {
                        Some(Type::Map(ke, ve)) => Some((ke, ve)),
                        _ => match typed_init.as_ref().map(|t| t.ty) {
                            Some(Type::Map(ke, ve)) => Some((ke, ve)),
                            _ => Some((ElemType::Object, ElemType::Object)),
                        },
                    },
                };
                let ty = match resolved {
                    Some((ke, ve)) => Type::Map(ke, ve),
                    None => Type::Error,
                };
                if *sorted {
                    let args = typed_init.into_iter().collect();
                    let map = TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "TreeMap::new".to_string(),
                            args,
                        },
                        ty,
                        line,
                    };
                    if *is_enum_map {
                        let kind = TypedExprKind::CallNative { name: "EnumMap::of".to_string(), args: vec![map] };
                        TypedExpr { kind, ty, line }
                    } else {
                        map
                    }
                } else if *concurrent {
                    let args = typed_init.into_iter().filter(|i| matches!(i.ty, Type::Map(..))).collect();
                    TypedExpr {
                        kind: TypedExprKind::CallNative { name: "ConcurrentHashMap::new".to_string(), args },
                        ty,
                        line,
                    }
                } else if *linked || *legacy {
                    let args = match (typed_init, access_order) {
                        (_, Some(order)) => {
                            let order_span = order.span;
                            let order = self.analyze_expr(order);
                            vec![self.coerce_to_primitive(order, Type::Boolean, order_span, "accessOrder の引数")]
                        }
                        (Some(ti), None) if matches!(ti.ty, Type::Map(_, _)) => vec![ti],
                        _ => vec![],
                    };
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: if *legacy { "Hashtable::new" } else { "LinkedHashMap::new" }.to_string(),
                            args,
                        },
                        ty,
                        line,
                    }
                } else if let Some(ti) = typed_init {
                    if matches!(ti.ty, Type::Map(_, _)) {
                        TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "Map::copy".to_string(),
                                args: vec![ti],
                            },
                            ty,
                            line,
                        }
                    } else if ti.ty == Type::Int {
                        TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "HashMap::new".to_string(),
                                args: vec![ti],
                            },
                            ty,
                            line,
                        }
                    } else {
                        // e.g. `new EnumMap<>(Day.class)` where arg is a Class token string
                        TypedExpr {
                            kind: TypedExprKind::CallBuiltin {
                                builtin: BuiltinId::MapNew,
                                args: vec![],
                            },
                            ty,
                            line,
                        }
                    }
                } else {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::MapNew,
                            args: vec![],
                        },
                        ty,
                        line,
                    }
                }
            }
            ExprKind::NewStringBuilder { init } => {
                if let Some(expr) = init {
                    let te = self.analyze_expr(expr);
                    self.check_exception_args("StringBuilder", std::slice::from_ref(&te), expr.span);
                    if te.ty == Type::Int {
                        // 容量の指定
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "StringBuilder::withCapacity".to_string(),
                                args: vec![te],
                            },
                            ty: Type::StringBuilder,
                            line,
                        };
                    }
                    let te = to_string_if_needed(te);
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::SbNewFromStr,
                            args: vec![te],
                        },
                        ty: Type::StringBuilder,
                        line,
                    }
                } else {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::SbNew,
                            args: vec![],
                        },
                        ty: Type::StringBuilder,
                        line,
                    }
                }
            }
            ExprKind::SwitchExpr { selector, arms } => {
                let expected = expected.filter(|&t| t != Type::Error);
                let before = (self.diagnostics.len(), self.next_slot);
                let scopes = expected.is_none().then(|| self.scopes.clone());
                let ts = self.analyze_expr(selector);
                self.check_switch_selector(&ts, selector.span);
                let sel_ty = ts.ty;
                let selector_slot = self.next_slot;
                self.next_slot += 1;
                if self.next_slot > self.max_slot {
                    self.max_slot = self.next_slot;
                }
                self.yield_types.push(expected);
                self.arm_types.push(expected.is_none().then(Vec::new));
                let mut typed_arms = Vec::with_capacity(arms.len());
                let mut has_default = false;
                let mut seen_case_keys = std::collections::HashSet::new();
                let mut coverage = SwitchCoverage::default();
                let mut open_arm = None;
                for arm in arms {
                    self.push_scope();
                    let mut typed_labels = Vec::with_capacity(arm.labels.len());
                    for lbl in &arm.labels {
                        self.check_dominated(&mut coverage, lbl, has_default, arm.span);
                        match lbl {
                            SwitchLabel::Default => {
                                if has_default {
                                    self.error("switch 式に default ラベルが重複しています", arm.span);
                                }
                                has_default = true;
                                typed_labels.push(TypedSwitchLabel::Default);
                            }
                            SwitchLabel::Expr(e) => {
                                if matches!(e.kind, ExprKind::NullLit) {
                                    if !seen_case_keys.insert("null".to_string()) {
                                        self.error("switch の case ラベルが重複しています", e.span);
                                    }
                                    self.check_null_label(&ts, e.span);
                                    typed_labels.push(TypedSwitchLabel::Null);
                                } else {
                                    let qualified = Self::qualify_case_label(sel_ty, e);
                                    let e = qualified.as_ref().unwrap_or(e);
                                    let tl = if let (Type::Class(cid), ExprKind::Ident(cname)) = (sel_ty, &e.kind) {
                                        if let Some(&gvar) = self.classes[cid as usize].static_fields.get(cname) {
                                            coverage.enum_slots.insert(gvar.slot);
                                            TypedExpr {
                                                kind: TypedExprKind::GlobalGet(gvar.slot),
                                                ty: gvar.ty,
                                                line: e.span.line,
                                            }
                                        } else {
                                            self.analyze_expr(e)
                                        }
                                    } else {
                                        self.analyze_expr(e)
                                    };
                                    self.check_dominated_constant(&coverage, tl.ty, e.span);
                                    self.check_case_constant(&tl, e.span);
                                    let coerced_lbl = self.coerce_for_assignment(tl, sel_ty, e.span, "case ラベル");
                                    if let TypedExprKind::BoolLit(b) = coerced_lbl.kind {
                                        if b { coverage.bools.0 = true; } else { coverage.bools.1 = true; }
                                    }
                                    if let Some(k) = switch_label_key(&coerced_lbl) {
                                        if matches!(sel_ty, Type::Builtin(_)) {
                                            coverage.builtin_consts.insert(k.clone());
                                        }
                                        if !seen_case_keys.insert(k) {
                                            self.error("switch の case ラベルが重複しています", e.span);
                                        }
                                    }
                                    typed_labels.push(TypedSwitchLabel::Expr(coerced_lbl));
                                }
                            }
                            SwitchLabel::TypePattern { ty, var_name, guard } => {
                                let target = self.resolve_type_ref(ty, arm.span, false, false);
                                // `Object` の値に対する `case Number n` だけでは、すべてを受けない
                                let is_partial = self.is_object_like_ref(ty) && self.is_declared_object(selector);
                                if guard.is_none() && !is_partial {
                                    coverage.add_type_pattern(self, target, sel_ty);
                                }
                                self.check_related(sel_ty, target, arm.span);
                                let tag = self.type_ref_to_tag(ty, target, arm.span);
                                let binding_slot = self.next_slot;
                                self.next_slot += 1;
                                if self.next_slot > self.max_slot {
                                    self.max_slot = self.next_slot;
                                }
                                if let Some(scope) = self.scopes.last_mut() {
                                    scope.insert(
                                        var_name.clone(),
                                        LocalVar {
                                            slot: binding_slot,
                                            ty: target,
                                            is_final: false,
                                            initialized: true,
                                            reassigned: false,
                                            captured: false,
                                            boxed_int_group: None,
                                            is_boxed: ty.base.is_boxed_primitive(),
                                            narrow_bits: 0,
                                            generic_arg0: None,
                                            is_primitive: false,
                    is_declared_object: false,
                    written: None,
                    array_kind: None,
                                            maybe_assigned: false,
                                            constant: None,
                                            int_width: 0,
                                            is_read_only: false,
                                        },
                                    );
                                }
                                let typed_guard = guard
                                    .as_ref()
                                    .map(|g| self.analyze_condition(g, "when ガード条件"));
                                typed_labels.push(TypedSwitchLabel::TypePattern {
                                    tag,
                                    binding_slot,
                                    guard: typed_guard,
                                    line: arm.span.line,
                                });
                            }
                            SwitchLabel::RecordPattern { pattern, guard } => {
                                if guard.is_none() {
                                    coverage.records.push(pattern.clone());
                                }
                                let typed_pat = self.analyze_pattern(pattern, Some(sel_ty), false, arm.span);
                                let typed_guard = guard
                                    .as_ref()
                                    .map(|g| self.analyze_condition(g, "when ガード条件"));
                                typed_labels.push(TypedSwitchLabel::RecordPattern {
                                    pattern: typed_pat,
                                    guard: typed_guard,
                                    line: arm.span.line,
                                });
                            }
                        }
                    }
                    let typed_body = match &arm.body {
                        SwitchExprBody::Expr(e) => {
                            let known = self.yield_types.last().copied().flatten();
                            let te = self.analyze_expr_with_expected(e, known);
                            self.note_arm_type(&te);
                            let te = match known {
                                Some(ty) => self.coerce_for_assignment(te, ty, e.span, "switch 式の値"),
                                None => te,
                            };
                            if let Some(top) = self.yield_types.last_mut().filter(|_| te.ty != Type::Error) {
                                top.get_or_insert(te.ty);
                            }
                            TypedSwitchExprBody::Expr(te)
                        }
                        SwitchExprBody::Block(stmts) => {
                            let tstmts = self.analyze_stmts(stmts);
                            if stmts_complete(&tstmts) {
                                open_arm = Some(arm.span);
                            }
                            TypedSwitchExprBody::Block(tstmts)
                        }
                    };
                    self.pop_scope();
                    typed_arms.push(TypedSwitchExprArm {
                        labels: typed_labels,
                        body: typed_body,
                    });
                }
                self.next_slot -= 1;
                if let Some(span) = open_arm {
                    self.error("switch 式の case が、値を返さずに終わることがあります（yield で値を返してください）", span);
                }
                if !has_default && !self.covers_all(sel_ty, &coverage) {
                    let message = match sel_ty {
                        Type::Class(cid) if self.classes[cid as usize].is_enum => {
                            "switch 式が enum のすべての定数を網羅していません（不足している case または default が必要です）"
                        }
                        Type::Class(cid) if self.classes[cid as usize].is_sealed => {
                            "switch 式がすべてのケースを網羅していません（不足している case または default が必要です）"
                        }
                        _ => "switch 式にはすべての値を網羅するために default が必要です",
                    };
                    self.error(message, expr.span);
                }
                let result_ty = self.yield_types.pop().flatten().unwrap_or(Type::Error);
                let arm_types = self.arm_types.pop().flatten().unwrap_or_default();
                if let (Some(common), Some(scopes)) = (self.common_arm_type(&arm_types), scopes) {
                    // 最初の値の型に合わせられないので、全体の型を決めてから、もう一度解析する
                    self.diagnostics.truncate(before.0);
                    self.next_slot = before.1;
                    self.scopes = scopes;
                    return self.analyze_expr_with_expected(expr, Some(common));
                }
                TypedExpr {
                    kind: TypedExprKind::SwitchExpr {
                        selector: Box::new(ts),
                        selector_slot,
                        arms: typed_arms,
                    },
                    ty: result_ty,
                    line,
                }
            }
            ExprKind::Lambda { params, param_types, is_class, body } => {
                self.next_lambda_is_class = *is_class;
                self.analyze_lambda(params, param_types, body, expected, expr.span)
            }
            ExprKind::MethodRef { target, method, receiver: Some(receiver) } => {
                // `式::メソッド` の式は、ここで1回だけ計算する
                let value = self.analyze_expr(receiver);
                let ty = value.ty;
                self.declare_var(&target[0], ty, false, true, expr.span);
                let Some(slot) = self.scopes.last().and_then(|s| s.get(&target[0])).map(|v| v.slot) else {
                    return error_typed_expr(line);
                };
                let assign = TypedExpr {
                    kind: TypedExprKind::Assign { slot, op: AssignOp::Assign, value: Box::new(value) },
                    ty,
                    line,
                };
                let closure = self.analyze_method_ref(target, method, expected, expr.span);
                let ty = closure.ty;
                let name = "MethodRef::bind".to_string();
                TypedExpr { kind: TypedExprKind::CallNative { name, args: vec![assign, closure] }, ty, line }
            }
            ExprKind::MethodRef { target, method, .. } => {
                self.analyze_method_ref(target, method, expected, expr.span)
            }
            ExprKind::NewArray { elem_ty, sizes, empty_dims } => {
                if matches!(elem_ty, TypeAnn::Named(n) if self.lookup_type_param(n).is_some()) {
                    self.error("型パラメータの配列は作れません（(T[]) new Object[n] のように書いてください）", expr.span);
                }
                let elem = match self.resolve_elem_type(elem_ty, expr.span) {
                    Some(e) => e,
                    None => {
                        return TypedExpr {
                            kind: TypedExprKind::NullLit,
                            ty: Type::Error,
                            line,
                        }
                    }
                };
                // `new Integer[3]` の要素は、0 ではなく null で始まる
                let initial = if elem_ty.is_boxed_primitive() { ElemType::Object } else { elem };
                let created = match (sizes.len(), *empty_dims) {
                    (1, 0) => {
                        let s0 = self.analyze_expr(&sizes[0]);
                        let s0 = self.coerce_to_primitive(s0, Type::Int, sizes[0].span, "配列サイズ");
                        TypedExpr {
                            kind: TypedExprKind::NewArray {
                                elem: initial,
                                size: Box::new(s0),
                            },
                            ty: Type::Array(elem, 1),
                            line,
                        }
                    }
                    (1, 1) => {
                        let s0 = self.analyze_expr(&sizes[0]);
                        let s0 = self.coerce_to_primitive(s0, Type::Int, sizes[0].span, "配列の行数");
                        TypedExpr {
                            kind: TypedExprKind::NewArray {
                                elem: ElemType::Object,
                                size: Box::new(s0),
                            },
                            ty: Type::Array(elem, 2),
                            line,
                        }
                    }
                    (2, 0) => {
                        let s0 = self.analyze_expr(&sizes[0]);
                        let s0 = self.coerce_to_primitive(s0, Type::Int, sizes[0].span, "配列の行数");
                        let s1 = self.analyze_expr(&sizes[1]);
                        let s1 = self.coerce_to_primitive(s1, Type::Int, sizes[1].span, "配列の列数");
                        TypedExpr {
                            kind: TypedExprKind::NewArray2D {
                                elem: initial,
                                rows: Box::new(s0),
                                cols: Box::new(s1),
                            },
                            ty: Type::Array(elem, 2),
                            line,
                        }
                    }
                    (n, empty) => {
                        let dims = n as u8 + *empty_dims;
                        // 大きさを書かなかった次元の要素は null
                        let initial = if empty > 0 || elem.to_type().is_reference() || initial == ElemType::Object {
                            TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Null, line }
                        } else {
                            default_typed_expr(elem.to_type(), line)
                        };
                        let mut args = vec![initial];
                        for size in sizes {
                            let value = self.analyze_expr(size);
                            args.push(self.coerce_to_primitive(value, Type::Int, size.span, "配列のサイズ"));
                        }
                        TypedExpr {
                            kind: TypedExprKind::CallNative { name: "Array::newMulti".to_string(), args },
                            ty: Type::Array(elem, dims),
                            line,
                        }
                    }
                };
                let array_type = self.written_array_type(elem_ty, created.ty);
                Self::tag_array(created, array_type)
            }
            ExprKind::ArrayLiteral { elem_ty, elements } => {
                let arr_ty = if let Some(tr) = elem_ty {
                    self.resolve_type_ref(tr, expr.span, false, false)
                } else if let Some(exp) = expected {
                    if exp.is_array() {
                        exp
                    } else {
                        self.error(
                            format!("配列リテラルは {} 型に代入できません", exp),
                            expr.span,
                        );
                        Type::Error
                    }
                } else {
                    self.error(
                        "配列リテラルの型を特定できません（例: new int[] { 1, 2, 3 } のように型を指定してください）",
                        expr.span,
                    );
                    Type::Error
                };

                let elem_expected = arr_ty.array_element_type();
                let inherited = std::mem::take(&mut self.literal_width);
                let inherited_kind = self.literal_kind.take();
                let kind = elem_ty.as_ref().map_or(inherited_kind, ArrayKind::of);
                let holds_null = kind == Some(ArrayKind::Boxed);
                let width = elem_ty.as_ref().map_or(inherited, int_width);
                let mut typed_elems = Vec::with_capacity(elements.len());
                for el in elements {
                    self.literal_width = if matches!(el.kind, ExprKind::ArrayLiteral { .. }) {
                        width
                    } else {
                        0
                    };
                    self.literal_kind = kind.filter(|_| matches!(el.kind, ExprKind::ArrayLiteral { .. }));
                    let te = self.analyze_expr_with_expected(el, elem_expected);
                    self.check_narrowing(&te, width, el.span);
                    let te = if te.ty == Type::Null && holds_null {
                        te
                    } else if let Some(et) = elem_expected {
                        self.coerce_declared(te, et, kind != Some(ArrayKind::Primitive), el.span, "配列要素")
                    } else {
                        te
                    };
                    typed_elems.push(te);
                }
                let array_type = match elem_ty {
                    Some(written) => self.written_array_type(&written.base, arr_ty),
                    None => self.array_type(arr_ty, kind, width),
                };
                Self::tag_array(TypedExpr { kind: TypedExprKind::BuildArray(typed_elems), ty: arr_ty, line }, array_type)
            }
            ExprKind::Index { target, index } => {
                let tt = self.analyze_expr(target);
                let ti = self.analyze_expr(index);
                let ti = self.coerce_to_primitive(ti, Type::Int, index.span, "配列インデックス");
                let elem_ty = match tt.ty.array_element_type() {
                    Some(et) => et,
                    None => {
                        if tt.ty != Type::Error {
                            self.error(
                                format!("{} 型の値には配列インデックス '[]' を使用できません", tt.ty),
                                target.span,
                            );
                        }
                        Type::Error
                    }
                };
                TypedExpr {
                    kind: TypedExprKind::ArrayGet {
                        target: Box::new(tt),
                        index: Box::new(ti),
                    },
                    ty: elem_ty,
                    line,
                }
            }
            ExprKind::IndexAssign {
                target,
                index,
                op,
                value,
            } => {
                let (tt, ti, elem_ty) = self.analyze_index_place(target, index);
                if *op != AssignOp::Assign {
                    let tv = self.analyze_expr(value);
                    return match CompoundRhs::assign(*op, &tv) {
                        Some(rhs) => {
                            let place = TypedPlace::Array {
                                target: Box::new(tt),
                                index: Box::new(ti),
                            };
                            self.build_compound_assign(place, elem_ty, 0, rhs, expr.span)
                        }
                        None => error_typed_expr(line),
                    };
                }
                let tv = self.analyze_expr_with_expected(value, Some(elem_ty));
                if !elem_ty.is_array() {
                    self.check_narrowing(&tv, self.int_width_of(&tt), value.span);
                }
                let coerced = self.coerce_declared(tv, elem_ty, self.array_kind(&tt) != Some(ArrayKind::Primitive), value.span, "配列要素への代入");
                TypedExpr {
                    kind: TypedExprKind::ArraySet {
                        target: Box::new(tt),
                        index: Box::new(ti),
                        value: Box::new(coerced),
                    },
                    ty: elem_ty,
                    line,
                }
            }
        }
    }

    fn report_missing_field(&mut self, ty: Type, name: &str, span: Span) {
        if ty != Type::Error {
            let msg = if ty == Type::String && name == "length" {
                "String 型にフィールド '.length' は存在しません（文字列の長さは length ではなく length() メソッドで取得します）".to_string()
            } else if matches!(ty, Type::List(_) | Type::Set(_) | Type::Map(_, _))
                && name == "length"
            {
                format!(
                    "{} 型にフィールド '.length' は存在しません（要素数は length ではなく size() メソッドで取得します）",
                    self.format_type(ty)
                )
            } else {
                format!(
                    "{} 型にフィールド '.{}' は存在しません",
                    self.format_type(ty),
                    name
                )
            };
            self.error(msg, span);
        }
    }

    /// 代入先としての `target[index]` を解析する（配列, 添字, 要素型）
    fn analyze_index_place(&mut self, target: &Expr, index: &Expr) -> (TypedExpr, TypedExpr, Type) {
        let tt = self.analyze_expr(target);
        let ti = self.analyze_expr(index);
        let ti = self.coerce_to_primitive(ti, Type::Int, index.span, "配列インデックス");
        let elem_ty = match tt.ty.array_element_type() {
            Some(et) => et,
            None => {
                if tt.ty != Type::Error {
                    self.error(
                        format!("{} 型の値には配列インデックス代入を使用できません", tt.ty),
                        target.span,
                    );
                }
                Type::Error
            }
        };
        (tt, ti, elem_ty)
    }

    /// 複合代入の対象としての `target.name` を解析する（対象, 型, narrow_bits）
    fn analyze_field_place(&mut self, target: &Expr, name: &str, span: Span) -> Option<(TypedPlace, Type, u8)> {
        if let Some((q, gvar)) = self.static_place(target, name) {
            if let Some(cid) = self.class_of_path(target) {
                self.check_static_access(cid, name, span);
            }
            if gvar.is_final {
                self.error(
                    format!("final フィールド '{}.{}' に再代入することはできません", q, name),
                    span,
                );
            }
            return Some((TypedPlace::Global(gvar.slot), gvar.ty, gvar.narrow_bits));
        }
        let tt = self.analyze_expr(target);
        if let Type::Class(cid) = tt.ty {
            if let Some(finfo) = self.lookup_class_field(cid, name) {
                self.check_field_access(cid, &finfo, span);
                self.check_final_field(&finfo, false, span);
                let place = TypedPlace::Field {
                    target: Box::new(tt),
                    field_idx: finfo.idx,
                };
                return Some((place, finfo.ty, finfo.narrow_bits));
            }
        }
        self.report_missing_field(tt.ty, name, span);
        None
    }

    fn analyze_field_compound_assign(
        &mut self,
        target: &Expr,
        name: &str,
        rhs: CompoundRhs,
        span: Span,
    ) -> TypedExpr {
        match self.analyze_field_place(target, name, span) {
            Some((place, ty, bits)) => self.build_compound_assign(place, ty, bits, rhs, span),
            None => error_typed_expr(span.line),
        }
    }

    fn analyze_index_compound_assign(
        &mut self,
        target: &Expr,
        index: &Expr,
        rhs: CompoundRhs,
        span: Span,
    ) -> TypedExpr {
        let (tt, ti, elem_ty) = self.analyze_index_place(target, index);
        let place = TypedPlace::Array {
            target: Box::new(tt),
            index: Box::new(ti),
        };
        self.build_compound_assign(place, elem_ty, 0, rhs, span)
    }

    /// 複合代入・`++` / `--` の型を検査し、`E1 = (T)((E1) op (E2))` に相当する式を作る（JLS 15.26.2）
    fn build_compound_assign(
        &mut self,
        place: TypedPlace,
        place_ty: Type,
        narrow_bits: u8,
        rhs: CompoundRhs,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let CompoundRhs { assign_op, op, value, is_update, is_postfix } = rhs;
        let value = if place_ty == Type::String { value } else { self.unbox(value) };
        if place_ty == Type::Error || value.ty == Type::Error {
            return error_typed_expr(line);
        }
        let is_shift = matches!(op, BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Ushr);
        let is_bitwise = matches!(op, BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor);
        let promote = |ty: Type| if ty == Type::Char { Type::Int } else { ty };
        let (lt, rt) = (promote(place_ty), promote(value.ty));
        let calc_ty = if place_ty == Type::String && op == BinaryOp::Add && value.ty != Type::Void && !is_update {
            Some(Type::String)
        } else if lt == Type::Boolean && matches!(rt, Type::Boolean | Type::Any) && is_bitwise {
            Some(Type::Boolean)
        } else if !lt.is_numeric() || !(rt.is_numeric() || rt == Type::Any) {
            None
        } else if is_shift || is_bitwise {
            let integral = lt.is_integral() && (rt.is_integral() || rt == Type::Any);
            integral.then(|| {
                if lt == Type::Long || (is_bitwise && rt == Type::Long) {
                    Type::Long
                } else {
                    Type::Int
                }
            })
        } else {
            [Type::Double, Type::Float, Type::Long]
                .into_iter()
                .find(|&t| lt == t || rt == t)
                .or(Some(Type::Int))
        };
        let Some(calc_ty) = calc_ty else {
            let msg = if is_update {
                format!(
                    "'++' / '--' は数値型（int / double）の変数にのみ使用できます（対象は {} 型です）",
                    self.format_type(place_ty)
                )
            } else {
                format!(
                    "この複合代入演算子は {} 型と {} 型の組み合わせには使用できません",
                    self.format_type(place_ty),
                    self.format_type(value.ty)
                )
            };
            self.error(msg, span);
            return error_typed_expr(line);
        };
        let value = match calc_ty {
            Type::String => self.to_string_with_array_prefix(value),
            Type::Boolean => value,
            _ if value.ty == Type::Any => value,
            _ if is_shift => convert_numeric(value, Type::Int),
            _ => convert_numeric(value, calc_ty),
        };
        // ローカル変数で型変換が要らないものは、高速な専用命令が使える形にする
        if let (TypedPlace::Local(slot), false, 0) = (&place, is_update, narrow_bits) {
            if calc_ty == place_ty && calc_ty != Type::Boolean {
                return TypedExpr {
                    kind: TypedExprKind::Assign {
                        slot: *slot,
                        op: assign_op,
                        value: Box::new(value),
                    },
                    ty: place_ty,
                    line,
                };
            }
        }
        TypedExpr {
            kind: TypedExprKind::CompoundAssign {
                place,
                op,
                calc_ty,
                value: Box::new(value),
                narrow_bits,
                is_postfix,
            },
            ty: place_ty,
            line,
        }
    }

    /// `a + b + c + ...` の左側をループでたどり、長い式でも再帰が深くならないようにする
    fn analyze_binary(&mut self, op: BinaryOp, left: &Expr, right: &Expr, span: Span) -> TypedExpr {
        let mut pending = vec![(op, left, right, span)];
        let mut first = left;
        while let ExprKind::Binary { op, left, right } = &first.kind {
            pending.push((*op, left, right, first.span));
            first = left;
        }
        let mut acc = self.analyze_expr(first);
        while let Some((op, left, right, span)) = pending.pop() {
            self.forget_patterns(op, left);
            let tr = self.analyze_expr(right);
            self.forget_patterns(op, right);
            acc = self.combine_binary(op, acc, tr, span);
        }
        acc
    }

    fn combine_binary(&mut self, op: BinaryOp, tl: TypedExpr, tr: TypedExpr, span: Span) -> TypedExpr {
        let line = span.line;
        if tl.ty == Type::Error || tr.ty == Type::Error {
            let res_ty = match op {
                BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::And
                | BinaryOp::Or => Type::Boolean,
                _ => Type::Error,
            };
            return TypedExpr {
                kind: TypedExprKind::Binary {
                    op,
                    left: Box::new(tl),
                    right: Box::new(tr),
                },
                ty: res_ty,
                line,
            };
        }

        let (tl, tr) = self.unbox_operands(op, tl, tr);
        match op {
            BinaryOp::Add => {
                if tl.ty == Type::String || tr.ty == Type::String {
                    if tl.ty == Type::Void || tr.ty == Type::Void {
                        self.error("void 型の値は文字列結合できません", span);
                        return TypedExpr {
                            kind: TypedExprKind::NullLit,
                            ty: Type::Error,
                            line,
                        };
                    }
                    if let (Some(a), Some(b)) = (self.constant_text(&tl), self.constant_text(&tr)) {
                        return TypedExpr {
                            kind: TypedExprKind::StringLit(format!("{}{}", a, b)),
                            ty: Type::String,
                            line,
                        };
                    }
                    let tl = self.to_string_with_array_prefix(tl);
                    let tr = self.to_string_with_array_prefix(tr);
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinaryOp::Add,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: Type::String,
                        line,
                    }
                } else if (tl.ty.is_numeric() || tl.ty == Type::Any)
                    && (tr.ty.is_numeric() || tr.ty == Type::Any)
                    && (tl.ty.is_numeric() || tr.ty.is_numeric())
                {
                    let (ty, tl, tr) = if tl.ty == Type::Any {
                        (tr.ty, tl, tr)
                    } else if tr.ty == Type::Any {
                        (tl.ty, tl, tr)
                    } else {
                        unify_numeric(tl, tr)
                    };
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty,
                        line,
                    }
                } else {
                    self.error(
                        format!(
                            "'+' 演算子は {} 型と {} 型の間では使用できません",
                            tl.ty, tr.ty
                        ),
                        span,
                    );
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Error,
                        line,
                    }
                }
            }
            BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                if (tl.ty.is_numeric() || tl.ty == Type::Any)
                    && (tr.ty.is_numeric() || tr.ty == Type::Any)
                    && (tl.ty.is_numeric() || tr.ty.is_numeric())
                {
                    let (ty, tl, tr) = if tl.ty == Type::Any {
                        (tr.ty, tl, tr)
                    } else if tr.ty == Type::Any {
                        (tl.ty, tl, tr)
                    } else {
                        unify_numeric(tl, tr)
                    };
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty,
                        line,
                    }
                } else {
                    self.error(
                        format!(
                            "算術演算子は数値型（int / double）同士でのみ使用できます（{} 型 と {} 型）",
                            tl.ty, tr.ty
                        ),
                        span,
                    );
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Error,
                        line,
                    }
                }
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                if (tl.ty.is_numeric() || tl.ty == Type::Any)
                    && (tr.ty.is_numeric() || tr.ty == Type::Any)
                    && (tl.ty.is_numeric() || tr.ty.is_numeric())
                {
                    let (_, tl, tr) = if tl.ty == Type::Any || tr.ty == Type::Any {
                        (Type::Boolean, tl, tr)
                    } else {
                        unify_numeric(tl, tr)
                    };
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: Type::Boolean,
                        line,
                    }
                } else {
                    self.error(
                        format!(
                            "大小比較演算子は数値型（int / double）同士でのみ使用できます（{} 型 と {} 型）",
                            tl.ty, tr.ty
                        ),
                        span,
                    );
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Boolean,
                        line,
                    }
                }
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                let mut boxed_l = self.boxed_int_group_of(&tl);
                let mut boxed_r = self.boxed_int_group_of(&tr);
                // `l.get(0) == l.get(1)` のように両方がコレクションの要素なら、Integer の参照を比べる
                if Self::is_boxed_int_element(&tl)
                    && Self::is_boxed_int_element(&tr)
                    && format!("{:?}", tl.kind) != format!("{:?}", tr.kind)
                {
                    boxed_l = Some(None);
                    boxed_r = Some(None);
                }
                if let (Some(gl), Some(gr)) = (boxed_l, boxed_r) {
                    if gl.is_some() && gl == gr {
                        TypedExpr {
                            kind: TypedExprKind::Binary {
                                op,
                                left: Box::new(tl),
                                right: Box::new(tr),
                            },
                            ty: Type::Boolean,
                            line,
                        }
                    } else {
                        let call = TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "Integer::refEq".to_string(),
                                args: vec![tl, tr],
                            },
                            ty: Type::Boolean,
                            line,
                        };
                        if op == BinaryOp::Ne {
                            TypedExpr {
                                kind: TypedExprKind::Unary {
                                    op: UnaryOp::Not,
                                    operand: Box::new(call),
                                },
                                ty: Type::Boolean,
                                line,
                            }
                        } else {
                            call
                        }
                    }
                } else if ((boxed_l.is_some() || self.is_boxed_value(&tl) || boxing::is_element_result(&tl)) && tr.ty == Type::Null)
                    || ((boxed_r.is_some() || self.is_boxed_value(&tr) || boxing::is_element_result(&tr)) && tl.ty == Type::Null)
                {
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: Type::Boolean,
                        line,
                    }
                } else if tl.ty.is_numeric() && tr.ty.is_numeric() {
                    let (_, tl, tr) = unify_numeric(tl, tr);
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: Type::Boolean,
                        line,
                    }
                } else if matches!((tl.ty, tr.ty), (Type::Class(_), _) | (_, Type::Class(_))) && self.never_related(tl.ty, tr.ty) {
                    let message = format!("{} 型と {} 型は比較できません", self.format_type(tl.ty), self.format_type(tr.ty));
                    self.error(message, span);
                    TypedExpr { kind: TypedExprKind::BoolLit(false), ty: Type::Boolean, line }
                } else if tl.ty == tr.ty
                    || ((tl.ty.is_reference() || tl.ty == Type::Null)
                        && (tr.ty.is_reference() || tr.ty == Type::Null))
                    || tl.ty == Type::Any
                    || tr.ty == Type::Any
                {
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: Type::Boolean,
                        line,
                    }
                } else {
                    self.error(
                        format!("{} 型と {} 型は比較できません", tl.ty, tr.ty),
                        span,
                    );
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Boolean,
                        line,
                    }
                }
            }
            BinaryOp::And | BinaryOp::Or => {
                if tl.ty != Type::Boolean || tr.ty != Type::Boolean {
                    self.error(
                        format!(
                            "論理演算子 '&&' / '||' は boolean 型同士でのみ使用できます（{} 型 と {} 型）",
                            tl.ty, tr.ty
                        ),
                        span,
                    );
                }
                TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        left: Box::new(tl),
                        right: Box::new(tr),
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                if tl.ty == Type::Boolean && tr.ty == Type::Boolean {
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: Type::Boolean,
                        line,
                    }
                } else {
                    let tl = if tl.ty == Type::Char { promote_char_to_int(tl) } else { tl };
                    let tr = if tr.ty == Type::Char { promote_char_to_int(tr) } else { tr };
                    if !tl.ty.is_integral() || !tr.ty.is_integral() {
                        self.error("ビット演算子には整数型または boolean 型が必要です", span);
                        return TypedExpr {
                            kind: TypedExprKind::Binary {
                                op,
                                left: Box::new(tl),
                                right: Box::new(tr),
                            },
                            ty: Type::Int,
                            line,
                        };
                    }
                    let res_ty = if tl.ty == Type::Long || tr.ty == Type::Long {
                        Type::Long
                    } else {
                        Type::Int
                    };
                    let tl = convert_numeric(tl, res_ty);
                    let tr = convert_numeric(tr, res_ty);
                    TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            left: Box::new(tl),
                            right: Box::new(tr),
                        },
                        ty: res_ty,
                        line,
                    }
                }
            }
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Ushr => {
                let tl = if tl.ty == Type::Char { promote_char_to_int(tl) } else { tl };
                let tr = if tr.ty == Type::Char { promote_char_to_int(tr) } else { tr };
                if !tl.ty.is_integral() || !tr.ty.is_integral() {
                    self.error("シフト演算子には整数型が必要です", span);
                }
                let res_ty = if tl.ty == Type::Long { Type::Long } else { Type::Int };
                let tr = convert_numeric(tr, Type::Int);
                TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        left: Box::new(tl),
                        right: Box::new(tr),
                    },
                    ty: res_ty,
                    line,
                }
            }
        }
    }

    fn analyze_method_call(
        &mut self,
        target: Option<&Expr>,
        name: &str,
        args: &[Expr],
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        self.call_expected = expected;
        let target = target.filter(|t| !self.is_compact_this(t));
        let localized_args = self.localized_format_args(name, args);
        let args = localized_args.as_deref().unwrap_or(args);
        // `String.format(Locale.US, "%.1f", x)` の数の書式は、どの地域でも同じ
        let args = match args {
            [locale, rest @ ..] if matches!(name, "format" | "printf") && !rest.is_empty() && self.is_locale(locale) => rest,
            [locale] if matches!(name, "toUpperCase" | "toLowerCase") && self.is_locale(locale) => &[],
            _ => args,
        };

        // Check `System.out.println` / `print` / `printf` and `System.err.*`
        if let Some(Expr {
            kind:
                ExprKind::FieldAccess {
                    target: inner,
                    name: field,
                },
            ..
        }) = target
        {
            if let ExprKind::Ident(ref root) = inner.kind {
                if field == "super" {
                    if let (Some(cur_cid), Some(&iface_cid)) = (self.current_class, self.class_name_to_id.get(root)) {
                        if let Some(candidates) = self.classes[iface_cid as usize].methods.get(name).cloned() {
                            let typed_args = self.analyze_call_args(args, &candidates, 0);
                            let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                            if let Some(minfo) = self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                                self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, None), &arg_types, span);
                                let mut final_args = Vec::with_capacity(1 + typed_args.len());
                                let this_slot = self.resolve_this_slot(span);
                                final_args.push(TypedExpr {
                                    kind: TypedExprKind::LocalGet(this_slot),
                                    ty: Type::Class(cur_cid),
                                    line,
                                });
                                let context = format!("{}.super.{} の引数", root, name);
                                final_args.extend(self.coerce_call_args(
                                    minfo.func_id,
                                    typed_args,
                                    args,
                                    &minfo.params,
                                    minfo.is_varargs,
                                    &context,
                                    line,
                                ));
                                return TypedExpr {
                                    kind: TypedExprKind::CallUser {
                                        func_id: minfo.func_id,
                                        args: final_args,
                                    },
                                    ty: minfo.return_type,
                                    line,
                                };
                            }
                        }
                    }
                }
                let is_inherited = matches!((name, args.len()), ("getClass" | "hashCode" | "toString", 0) | ("equals", 1));
                let is_print = streams::method_of(BuiltinClass::PrintStream, name, args.len()).is_none() && !is_inherited
                    || matches!(name, "print" | "println" | "printf" | "format");
                if root == "System" && (field == "out" || field == "err") && is_print {
                    let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                    let prefix = if field == "err" { "System.err" } else { "System.out" };
                    return self.analyze_io_print_like(prefix, name, typed_args, args, span);
                }
                if self.lookup_var(root).is_none()
                    && self.lookup_current_class_field(root).is_none()
                {
                    let nested_cid = self
                        .class_name_to_id
                        .get(&format!("{}.{}", root, field))
                        .or_else(|| {
                            if self.class_name_to_id.contains_key(root) {
                                self.class_name_to_id.get(field)
                            } else {
                                None
                            }
                        })
                        .copied()
                        .or_else(|| target.and_then(|t| self.class_of_path(t)));
                    if let Some(cid) = nested_cid {
                        if let Some(candidates) = self.find_static_methods(cid, name) {
                            let typed_args = self.analyze_call_args(args, &candidates, 0);
                            let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                            if let Some(minfo) = self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                                self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, None), &arg_types, span);
                                let context = format!("{}.{} の引数", self.classes[cid as usize].name, name);
                                let final_args =
                                    self.coerce_call_args(minfo.func_id, typed_args, args, &minfo.params, minfo.is_varargs, &context, line);
                                return TypedExpr {
                                    kind: TypedExprKind::CallUser {
                                        func_id: minfo.func_id,
                                        args: final_args,
                                    },
                                    ty: minfo.return_type,
                                    line,
                                };
                            }
                        }
                    }
                }
            }
        }

        // Static / qualified calls: IO.*, Integer.*, Double.*, Math.*, Arrays.*, String.valueOf/format, List.of(...), java.util.Arrays.*
        if let Some(q_owned) = target.and_then(extract_java_qualified_class) {
            let q = &q_owned;
            if let Some(call) = self.analyze_library_static(q, name, args, expected, span) {
                return call;
            }
            if q == "List" && name == "of" {
                return self.analyze_list_of(args, expected, span);
            }
            if q == "Set" && name == "of" {
                return self.analyze_set_of(args, expected, span);
            }
            if q == "EnumSet" {
                if name == "of" {
                    let mut set = self.analyze_set_of(args, expected, span);
                    if let TypedExprKind::BuildSet(items) = set.kind {
                        set.kind = TypedExprKind::CallNative {
                            name: "EnumSet::of".to_string(),
                            args: items,
                        };
                    }
                    return set;
                }
                if name == "noneOf" {
                    let elem = match expected {
                        Some(Type::Set(e)) => e,
                        _ => ElemType::Object,
                    };
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "TreeSet::new".to_string(),
                            args: vec![],
                        },
                        ty: Type::Set(elem),
                        line,
                    };
                }
                if name == "copyOf" && args.len() == 1 {
                    let arg = self.analyze_expr(&args[0]);
                    let elem = match arg.ty {
                        Type::Set(e) | Type::Collection(e) | Type::List(e) => e,
                        _ => ElemType::Object,
                    };
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "TreeSet::new".to_string(),
                            args: vec![arg],
                        },
                        ty: Type::Set(elem),
                        line,
                    };
                }
                if name == "range" && args.len() == 2 {
                    let a0 = self.analyze_expr(&args[0]);
                    let a1 = self.analyze_expr(&args[1]);
                    if let Type::Class(cid) = a0.ty {
                        if let Some(candidates) = self.classes[cid as usize].static_methods.get("values").cloned() {
                            if let Some(minfo) = candidates.first() {
                                let vals_arr = TypedExpr {
                                    kind: TypedExprKind::CallUser {
                                        func_id: minfo.func_id,
                                        args: vec![],
                                    },
                                    ty: Type::Array(ElemType::Class(cid), 1),
                                    line,
                                };
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "EnumSet::range".to_string(),
                                        args: vec![vals_arr, a0, a1],
                                    },
                                    ty: Type::Set(ElemType::Class(cid)),
                                    line,
                                };
                            }
                        }
                    }
                }
                if name == "complementOf" && args.len() == 1 {
                    let arg = self.analyze_expr(&args[0]);
                    if let Type::Set(ElemType::Class(cid)) = arg.ty {
                        if let Some(candidates) = self.classes[cid as usize].static_methods.get("values").cloned() {
                            if let Some(minfo) = candidates.first() {
                                let vals_arr = TypedExpr {
                                    kind: TypedExprKind::CallUser {
                                        func_id: minfo.func_id,
                                        args: vec![],
                                    },
                                    ty: Type::Array(ElemType::Class(cid), 1),
                                    line,
                                };
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "EnumSet::complementOf".to_string(),
                                        args: vec![vals_arr, arg],
                                    },
                                    ty: Type::Set(ElemType::Class(cid)),
                                    line,
                                };
                            }
                        }
                    }
                }
                if name == "allOf" && args.len() == 1 {
                    if let ExprKind::ClassLit(ref enum_name) = args[0].kind {
                        if let Some(&cid) = self.class_name_to_id.get(enum_name) {
                            if let Some(candidates) = self.classes[cid as usize].static_methods.get("values").cloned() {
                                if let Some(minfo) = candidates.first() {
                                    let vals_arr = TypedExpr {
                                        kind: TypedExprKind::CallUser {
                                            func_id: minfo.func_id,
                                            args: vec![],
                                        },
                                        ty: Type::Array(ElemType::Class(cid), 1),
                                        line,
                                    };
                                    return TypedExpr {
                                        kind: TypedExprKind::CallNative {
                                            name: "TreeSet::new".to_string(),
                                            args: vec![vals_arr],
                                        },
                                        ty: Type::Set(ElemType::Class(cid)),
                                        line,
                                    };
                                }
                            }
                        }
                    }
                }
            }
            if q == "Map" && name == "of" {
                return self.analyze_map_of(args, expected, span);
            }
            if q == "Optional" {
                return self.analyze_optional_static(name, args, expected, span);
            }
            if q == "Stream" && name == "of" {
                let of_elem = match expected {
                    Some(Type::Stream(e)) => Some(Type::List(e)),
                    _ => None,
                };
                let mut list_expr = self.analyze_list_of(args, of_elem, span);
                if let TypedExprKind::BuildList(items) = list_expr.kind {
                    // List.of と違い、null も入れられる
                    list_expr.kind = TypedExprKind::BuildArray(items);
                }
                let elem = match list_expr.ty {
                    Type::List(e) => e,
                    _ => ElemType::Object,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFromCollection,
                        args: vec![list_expr],
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if q == "Stream" && name == "empty" && args.is_empty() {
                let elem = match expected {
                    Some(Type::Stream(e)) => e,
                    _ => ElemType::Object,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Stream::empty".to_string(),
                        args: vec![],
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if q == "Stream" && name == "concat" && args.len() == 2 {
                let s1 = self.analyze_expr(&args[0]);
                let s2 = self.analyze_expr(&args[1]);
                let ty = s1.ty;
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Stream::concat".to_string(),
                        args: vec![s1, s2],
                    },
                    ty,
                    line,
                };
            }
            if matches!(q.as_str(), "Stream" | "IntStream" | "LongStream" | "DoubleStream")
                && name == "iterate"
                && matches!(args.len(), 2 | 3)
            {
                let seed = self.analyze_expr(&args[0]);
                let elem = match q.as_str() {
                    "IntStream" => ElemType::Int,
                    "LongStream" => ElemType::Long,
                    "DoubleStream" => ElemType::Double,
                    _ => type_to_elem_opt(seed.ty).unwrap_or(ElemType::Object),
                };
                let seed = self.coerce_for_assignment(seed, elem.to_type(), args[0].span, &format!("{q}.iterate の初期値"));
                let mut call_args = vec![seed];
                if let [_, has_next, _] = args {
                    call_args.push(self.analyze_expr_with_expected(has_next, Some(Type::Predicate(elem))));
                }
                call_args.push(self.analyze_expr_with_expected(&args[args.len() - 1], Some(Type::Function(elem, elem))));
                let native = if args.len() == 3 { "Stream::iterateWhile" } else { "Stream::iterateLazy" };
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: native.to_string(), args: call_args },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if let ("Stream", "ofNullable", [arg]) = (q.as_str(), name, args) {
                let value = self.analyze_expr(arg);
                let elem = type_to_elem_opt(value.ty).unwrap_or(ElemType::Object);
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Stream::ofNullable".to_string(), args: vec![value] },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if let ("LongStream", "range" | "rangeClosed", [start, end]) = (q.as_str(), name, args) {
                let ends = [(start, "LongStream の開始値"), (end, "LongStream の終了値")].map(|(e, context)| {
                    let value = self.analyze_expr(e);
                    self.coerce_to_primitive(value, Type::Long, e.span, context)
                });
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: format!("LongStream::{name}"), args: ends.into() },
                    ty: Type::Stream(ElemType::Long),
                    line,
                };
            }
            if matches!(q.as_str(), "IntStream" | "LongStream" | "DoubleStream") && name == "empty" && args.is_empty() {
                let elem = match q.as_str() {
                    "IntStream" => ElemType::Int,
                    "LongStream" => ElemType::Long,
                    _ => ElemType::Double,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFromCollection,
                        args: vec![TypedExpr {
                            kind: TypedExprKind::BuildArray(Vec::new()),
                            ty: Type::Array(elem, 1),
                            line,
                        }],
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if q == "Stream" && name == "generate" && args.len() == 1 {
                let elem = match expected {
                    Some(Type::Stream(e)) => e,
                    _ => ElemType::Object,
                };
                let supplier = self.analyze_expr_with_expected(&args[0], Some(Type::Supplier(elem)));
                let elem = match supplier.ty {
                    Type::Supplier(e) => e,
                    _ => elem,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Stream::generate".to_string(), args: vec![supplier] },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if let ("IntStream" | "LongStream" | "DoubleStream", "of", [arg]) = (q.as_str(), name, args) {
                let elem = match q.as_str() {
                    "IntStream" => ElemType::Int,
                    "LongStream" => ElemType::Long,
                    _ => ElemType::Double,
                };
                let value = self.analyze_expr(arg);
                let items = if value.ty.is_array() {
                    self.coerce_for_assignment(value, Type::Array(elem, 1), arg.span, &format!("{q}.of の引数"))
                } else {
                    let value = self.coerce_for_assignment(value, elem.to_type(), arg.span, &format!("{q}.of の引数"));
                    TypedExpr { kind: TypedExprKind::BuildArray(vec![value]), ty: Type::Array(elem, 1), line }
                };
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFromCollection,
                        args: vec![items],
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if matches!(q.as_str(), "IntStream" | "LongStream" | "DoubleStream") && name == "of" {
                let elem = match q.as_str() {
                    "IntStream" => ElemType::Int,
                    "LongStream" => ElemType::Long,
                    _ => ElemType::Double,
                };
                let mut items = self.analyze_elements(args, Some(Type::List(elem)), false, span);
                if let TypedExprKind::BuildList(values) = items.kind {
                    items = TypedExpr { kind: TypedExprKind::BuildArray(values), ty: Type::Array(elem, 1), line };
                }
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFromCollection,
                        args: vec![items],
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if q == "IntStream" && (name == "range" || name == "rangeClosed") {
                if args.len() != 2 {
                    self.error(format!("IntStream.{} の引数は 2個（start, end）である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(ElemType::Int), line };
                }
                let a0 = self.analyze_expr(&args[0]);
                let a0 = self.coerce_to_primitive(a0, Type::Int, args[0].span, "IntStream の開始値");
                let a1 = self.analyze_expr(&args[1]);
                let a1 = self.coerce_to_primitive(a1, Type::Int, args[1].span, "IntStream の終了値");
                let builtin = if name == "range" {
                    BuiltinId::StreamRange
                } else {
                    BuiltinId::StreamRangeClosed
                };
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![a0, a1],
                    },
                    ty: Type::Stream(ElemType::Int),
                    line,
                };
            }
            if q == "Stream" && name == "of" {
                let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                let elem = if typed_args.len() == 1 {
                    match typed_args[0].ty {
                        Type::Array(e, 1) => e,
                        other => type_to_elem_opt(other).unwrap_or(ElemType::Object),
                    }
                } else if !typed_args.is_empty() {
                    type_to_elem_opt(self.common_elem_type(&typed_args)).unwrap_or(ElemType::Object)
                } else {
                    ElemType::Object
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Stream::of".to_string(),
                        args: typed_args,
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if q == "Comparator" && (name == "reverseOrder" || name == "naturalOrder") && args.is_empty() {
                let elem = match expected {
                    Some(Type::Comparator(e)) => e,
                    _ => ElemType::Object,
                };
                self.check_comparable(elem, &format!("Comparator.{name}"), span);
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Comparator::{}", name),
                        args: Vec::new(),
                    },
                    ty: Type::Comparator(elem),
                    line,
                };
            }
            if matches!(q.as_str(), "Function" | "UnaryOperator") && name == "identity" && args.is_empty() {
                let param = "__identity".to_string();
                let body = LambdaBody::Expr(Box::new(Expr {
                    kind: ExprKind::Ident(param.clone()),
                    span,
                }));
                let any = Type::Function(ElemType::Object, ElemType::Object);
                return self.analyze_lambda(&[param], &[], &body, expected.or(Some(any)), span);
            }
            if q == "Predicate" && name == "not" && args.len() == 1 {
                let f = self.analyze_expr_with_expected(&args[0], expected.or(Some(Type::Predicate(ElemType::Object))));
                let ty = f.ty;
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::FuncNegate,
                        args: vec![f],
                    },
                    ty,
                    line,
                };
            }
            if q == "Comparator" && matches!(name, "comparing" | "comparingInt" | "comparingLong" | "comparingDouble") {
                let allow_two = name == "comparing" && args.len() == 2;
                if args.len() != 1 && !allow_two {
                    self.error(format!("Comparator.{} の引数は 1個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Comparator(ElemType::Object), line };
                }
                let elem = match expected {
                    Some(Type::Comparator(e)) => e,
                    _ => ElemType::Object,
                };
                let key_fn = self.analyze_expr_with_expected(
                    &args[0],
                    Some(Type::Function(elem, ElemType::Object)),
                );
                let (actual_elem, key_elem) = match key_fn.ty {
                    Type::Function(a, r) => (if a != ElemType::Object { a } else { elem }, r),
                    _ => (elem, ElemType::Object),
                };
                if allow_two {
                    let key_comp = self.analyze_expr_with_expected(
                        &args[1],
                        Some(Type::Comparator(key_elem)),
                    );
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Comparator::comparingWith".to_string(),
                            args: vec![key_fn, key_comp],
                        },
                        ty: Type::Comparator(actual_elem),
                        line,
                    };
                }
                if name == "comparing" {
                    self.check_comparable(key_elem, "Comparator.comparing", span);
                }
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::CompComparing,
                        args: vec![key_fn],
                    },
                    ty: Type::Comparator(actual_elem),
                    line,
                };
            }
            if q == "Arrays" && name == "stream" {
                if args.len() != 1 {
                    self.error("Arrays.stream の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(ElemType::Object), line };
                }
                let arr = self.analyze_expr(&args[0]);
                let elem = match arr.ty {
                    Type::Array(e, 1) => e,
                    Type::Array(e, d) => ElemType::from_type(Type::Array(e, d - 1)).unwrap_or(ElemType::Object),
                    _ => ElemType::Object,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFromCollection,
                        args: vec![arr],
                    },
                    ty: Type::Stream(elem),
                    line,
                };
            }
            if q == "String" && name == "join" {
                let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "String::join".to_string(),
                        args: typed_args,
                    },
                    ty: Type::String,
                    line,
                };
            }
            if let Some((params, ret)) = small_static_signature(q, name, args.len()) {
                return self.analyze_simple_static(q, name, args, params, ret, span);
            }
            if q == "Character" {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "Integer"
                && matches!(
                    name,
                    "valueOf"
                        | "toString"
                        | "compare"
                        | "max"
                        | "min"
                        | "sum"
                        | "signum"
                        | "toBinaryString"
                        | "toHexString"
                        | "toOctalString"
                        | "toUnsignedString"
                        | "hashCode"
                        | "bitCount"
                        | "numberOfTrailingZeros"
                        | "numberOfLeadingZeros"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "Boolean"
                && matches!(
                    name,
                    "hashCode" | "valueOf" | "parseBoolean" | "toString" | "compare" | "logicalAnd" | "logicalOr" | "logicalXor"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "Long"
                && matches!(
                    name,
                    "parseLong" | "valueOf" | "toString" | "toUnsignedString" | "compare" | "max" | "min" | "sum" | "hashCode" | "signum" | "bitCount" | "numberOfTrailingZeros" | "numberOfLeadingZeros"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "Float"
                && matches!(
                    name,
                    "parseFloat" | "valueOf" | "toString" | "isNaN" | "isInfinite" | "isFinite" | "compare" | "hashCode"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "Double"
                && matches!(
                    name,
                    "valueOf" | "toString" | "isNaN" | "isInfinite" | "isFinite" | "compare" | "max" | "min" | "sum" | "hashCode"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "Math"
                && matches!(
                    name,
                    "sin"
                        | "cos"
                        | "tan"
                        | "asin"
                        | "acos"
                        | "atan"
                        | "atan2"
                        | "log"
                        | "log10"
                        | "exp"
                        | "cbrt"
                        | "hypot"
                        | "signum"
                        | "clamp"
                        | "floorDiv"
                        | "floorMod"
                        | "toIntExact"
                        | "rint"
                        | "toRadians"
                        | "toDegrees"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if q == "System" && matches!((name, args.len()), ("getProperty", 1 | 2) | ("getenv", 1)) {
                let typed = args.iter().map(|a| {
                    let value = self.analyze_expr(a);
                    self.coerce_for_assignment(value, Type::String, a.span, &format!("System.{name} の引数"))
                });
                let args = typed.collect();
                return TypedExpr { kind: TypedExprKind::CallNative { name: format!("System::{name}"), args }, ty: Type::String, line };
            }
            if q == "System" && args.is_empty() {
                let (kind, ty) = match name {
                    "currentTimeMillis" | "nanoTime" => {
                        (TypedExprKind::CallNative { name: format!("System::{name}"), args: Vec::new() }, Type::Long)
                    }
                    "lineSeparator" => (TypedExprKind::StringLit("\n".to_string()), Type::String),
                    _ => {
                        self.error(format!("未対応のメソッド呼び出し 'System.{name}' です"), span);
                        return error_typed_expr(line);
                    }
                };
                return TypedExpr { kind, ty, line };
            }
            if q == "System" && name == "arraycopy" && args.len() == 5 {
                let mut typed: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                for i in [1, 3, 4] {
                    let arg = std::mem::replace(&mut typed[i], error_typed_expr(line));
                    typed[i] = self.coerce_to_primitive(arg, Type::Int, args[i].span, "System.arraycopy の引数");
                }
                for i in [0, 2] {
                    let kind = match typed[i].ty {
                        Type::Array(e, 1) if e.to_type().is_numeric() || matches!(e, ElemType::Char | ElemType::Boolean) => {
                            self.format_type(e.to_type())
                        }
                        _ => "object array".to_string(),
                    };
                    typed.push(TypedExpr { kind: TypedExprKind::StringLit(kind), ty: Type::String, line });
                }
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: "System::arraycopy".to_string(), args: typed },
                    ty: Type::Void,
                    line,
                };
            }
            if q == "Map" && name == "entry" && args.len() == 2 {
                return self.analyze_new_entry(args, &[], true, expected, span);
            }
            if q == "Map" && name == "ofEntries" {
                let entries: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                let elem = match entries.first().map(|e| e.ty) {
                    Some(Type::MapEntry(k, v)) => Some(Type::Map(k.to_elem(), v.to_elem())),
                    _ => None,
                };
                let expected = expected.filter(|t| matches!(t, Type::Map(_, _)));
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Map::ofEntries".to_string(), args: entries },
                    ty: expected.or(elem).unwrap_or(Type::Map(ElemType::Object, ElemType::Object)),
                    line,
                };
            }
            if q == "System" && name == "identityHashCode" && args.len() == 1 {
                let arg = self.analyze_expr(&args[0]);
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: "System::identityHashCode".to_string(), args: vec![arg] },
                    ty: Type::Int,
                    line,
                };
            }
            if let ("System", "setIn" | "setOut" | "setErr", [stream]) = (q.as_str(), name, args) {
                let typed = self.analyze_expr(stream);
                let target = Type::Builtin(if name == "setIn" { BuiltinClass::InputStream } else { BuiltinClass::PrintStream });
                let typed = self.coerce_for_assignment(typed, target, stream.span, &format!("System.{name} の引数"));
                let kind = TypedExprKind::CallNative { name: format!("System::{name}"), args: vec![typed] };
                return TypedExpr { kind, ty: Type::Void, line };
            }
            if q == "System" && name == "exit" {
                let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                if typed_args.len() != 1 {
                    self.error("System.exit の引数は 1個（int）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let code = self.coerce_to_primitive(
                    typed_args.into_iter().next().unwrap(),
                    Type::Int,
                    args[0].span,
                    "System.exit の引数",
                );
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "System::exit".to_string(),
                        args: vec![code],
                    },
                    ty: Type::Void,
                    line,
                };
            }
            if q == "String" && (name == "valueOf" || name == "format") {
                let mut typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                if name == "valueOf" {
                    if typed_args.len() == 3 && typed_args[0].ty == Type::Array(ElemType::Char, 1) {
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "String::fromBytesOrChars".to_string(),
                                args: typed_args,
                            },
                            ty: Type::String,
                            line,
                        };
                    }
                    if typed_args.len() != 1 {
                        self.error("String.valueOf の引数は 1個である必要があります", span);
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line };
                    }
                    let arg = typed_args.into_iter().next().unwrap();
                    if arg.ty == Type::Array(ElemType::Char, 1) {
                        return TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "String::fromBytesOrChars".to_string(),
                                args: vec![arg],
                            },
                            ty: Type::String,
                            line,
                        };
                    }
                    return self.to_string_with_array_prefix(arg);
                } else {
                    if typed_args.is_empty() {
                        self.error("String.format にはフォーマット文字列が必要です", span);
                        return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line };
                    }
                    self.mark_small_args(&mut typed_args, 0);
                    if self.passes_array(&typed_args) {
                        let kind = TypedExprKind::CallNative { name: "String::formatArray".to_string(), args: typed_args };
                        return TypedExpr { kind, ty: Type::String, line };
                    }
                    return TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StrFormat,
                            args: typed_args,
                        },
                        ty: Type::String,
                        line,
                    };
                }
            }
            if q == "List" && name == "copyOf" && args.len() == 1 {
                let a = self.analyze_expr(&args[0]);
                let a = self.as_collection(a);
                let elem = match a.ty {
                    Type::List(e) | Type::Collection(e) | Type::Set(e) => e,
                    _ => ElemType::Object,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "List::copyOf".to_string(),
                        args: vec![a],
                    },
                    ty: Type::List(elem),
                    line,
                };
            }
            if q == "Set" && name == "copyOf" && args.len() == 1 {
                let a = self.analyze_expr(&args[0]);
                let a = self.as_collection(a);
                let elem = match a.ty {
                    Type::List(e) | Type::Collection(e) | Type::Set(e) => e,
                    _ => ElemType::Object,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Set::copyOf".to_string(),
                        args: vec![a],
                    },
                    ty: Type::Set(elem),
                    line,
                };
            }
            if q == "Map" && name == "copyOf" && args.len() == 1 {
                let a = self.analyze_expr(&args[0]);
                let a = self.as_collection(a);
                let ty = a.ty;
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Map::copyOf".to_string(),
                        args: vec![a],
                    },
                    ty,
                    line,
                };
            }
            if let Some(&cid) = self.class_name_to_id.get(q) {
                if let Some(candidates) = self.find_static_methods(cid, name) {
                    let typed_args = self.analyze_call_args(args, &candidates, 0);
                    let inferred_types: Vec<Type> = typed_args.iter().map(|a| self.inference_type(a)).collect();
                    let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                    let minfo = match self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                        Some(m) => m,
                        None => {
                            self.error(
                                format!(
                                    "引数に一致する static メソッド '{}.{}' が見つかりません",
                                    q, name
                                ),
                                span,
                            );
                            return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                        }
                    };
                    self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, None), &arg_types, span);
                    let checked = self.coerce_call_args(
                        minfo.func_id,
                        typed_args,
                        args,
                        &minfo.params,
                        minfo.is_varargs,
                        &format!("メソッド '{}.{}' の引数", q, name),
                        line,
                    );
                    let ret_ty = if minfo.return_type == Type::Any {
                        minfo
                            .params
                            .iter()
                            .zip(arg_types.iter())
                            .find_map(|(&p, &a)| {
                                if p == Type::Any && a != Type::Any && a != Type::Null && a != Type::Error {
                                    Some(a)
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(Type::Any)
                    } else {
                        minfo.return_type
                    };
                    let ret_ty = self.infer_return_type(&minfo.generic, ret_ty, &inferred_types, span);
                    return TypedExpr {
                        kind: TypedExprKind::CallUser {
                            func_id: minfo.func_id,
                            args: checked,
                        },
                        ty: ret_ty,
                        line,
                    };
                }
            }
            if q == "Long" {
                let mapped = if name == "parseLong" { "parseInt" } else { name };
                if mapped == "parseInt" {
                    let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                    return self.analyze_static_builtin("Integer", "parseInt", typed_args, args, span);
                }
                return self.analyze_util_static_call("Integer", mapped, args, expected, span);
            }
            if matches!(
                q.as_str(),
                "Objects"
                    | "Collections"
                    | "Locale"
                    | "TextStyle"
                    | "FormatStyle"
                    | "UUID"
                    | "BigDecimal"
                    | "BigInteger"
                    | "LocalDate"
                    | "LocalTime"
                    | "LocalDateTime"
                    | "Instant"
                    | "Duration"
                    | "Period"
                    | "DateTimeFormatter"
                    | "DayOfWeek"
                    | "Month"
                    | "Pattern"
                    | "Base64"
                    | "HexFormat"
                    | "OptionalInt"
                    | "OptionalDouble"
                    | "Charset"
                    | "NumberFormat"
                    | "Year"
                    | "YearMonth"
                    | "MonthDay"
                    | "ZoneId"
                    | "ZoneOffset"
                    | "ZonedDateTime"
            ) {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if let ("Arrays", "setAll", [array, generator]) = (q.as_str(), name, args) {
                let array = self.analyze_expr(array);
                let elem = array.ty.array_element_type().and_then(ElemType::from_type);
                let Some(elem) = elem else {
                    self.error("Arrays.setAll の最初の引数は配列である必要があります", span);
                    return error_typed_expr(line);
                };
                let expected = Type::Function(ElemType::Int, elem);
                let generator = self.analyze_expr_with_expected(generator, Some(expected));
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Arrays::setAll".to_string(),
                        args: vec![array, generator],
                    },
                    ty: Type::Void,
                    line,
                };
            }
            if q == "Arrays"
                && matches!(
                    name,
                    "copyOf" | "copyOfRange" | "fill" | "equals" | "asList" | "binarySearch" | "hashCode" | "deepHashCode" | "compare" | "mismatch"
                )
            {
                return self.analyze_util_static_call(q, name, args, expected, span);
            }
            if matches!(q.as_str(), "IO" | "Integer" | "Double" | "Math" | "Arrays") {
                let mut typed_args: Vec<TypedExpr> = Vec::with_capacity(args.len());
                for a in args {
                    let expected = typed_args
                        .first()
                        .filter(|_| q == "Arrays" && name == "sort")
                        .and_then(|t| ElemType::from_type(t.ty.array_element_type()?))
                        .map(Type::Comparator);
                    typed_args.push(self.analyze_expr_with_expected(a, expected));
                }
                return self.analyze_static_builtin(q, name, typed_args, args, span);
            }
            if let Some(&cid) = self.class_name_to_id.get(q) {
                if let Some(candidates) = self.find_static_methods(cid, name) {
                    let typed_args = self.analyze_call_args(args, &candidates, 0);
                    let inferred_types: Vec<Type> = typed_args.iter().map(|a| self.inference_type(a)).collect();
                    let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                    let minfo = match self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                        Some(m) => m,
                        None => {
                            self.error(
                                format!(
                                    "引数に一致する static メソッド '{}.{}' が見つかりません",
                                    q, name
                                ),
                                span,
                            );
                            return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                        }
                    };
                    self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, None), &arg_types, span);
                    let checked = self.coerce_call_args(
                        minfo.func_id,
                        typed_args,
                        args,
                        &minfo.params,
                        minfo.is_varargs,
                        &format!("メソッド '{}.{}' の引数", q, name),
                        line,
                    );
                    let ret_ty = if minfo.return_type == Type::Any {
                        minfo
                            .params
                            .iter()
                            .zip(arg_types.iter())
                            .find_map(|(&p, &a)| {
                                if p == Type::Any && a != Type::Any && a != Type::Null && a != Type::Error {
                                    Some(a)
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(Type::Any)
                    } else {
                        minfo.return_type
                    };
                    let ret_ty = self.infer_return_type(&minfo.generic, ret_ty, &inferred_types, span);
                    return TypedExpr {
                        kind: TypedExprKind::CallUser {
                            func_id: minfo.func_id,
                            args: checked,
                        },
                        ty: ret_ty,
                        line,
                    };
                }
            }
        }

        // `super.method(...)`
        if let Some(Expr {
            kind: ExprKind::Super,
            ..
        }) = target
        {
            let cid = match self.current_class {
                Some(c) => c,
                None => {
                    self.error("super はサブクラスのメソッド内でのみ使用できます", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
            };
            let has_parent_method = self.classes[cid as usize]
                .parent
                .is_some_and(|p| self.classes[p as usize].methods.contains_key(name));
            if !has_parent_method && args.is_empty() && self.exception_root(cid).is_some() {
                let this_slot = self.resolve_this_slot(span);
                let receiver = TypedExpr {
                    kind: TypedExprKind::LocalGet(this_slot),
                    ty: Type::Class(cid),
                    line,
                };
                if let Some(call) = self.throwable_method_call(&receiver, name, true) {
                    return call;
                }
            }
            let pid = match self.classes[cid as usize].parent {
                Some(p) => p,
                None => {
                    if let Some(call) = self.collection_super_call(cid, name, args, span) {
                        return call;
                    }
                    if let Some(call) = self.object_super_call(cid, name, args, span) {
                        return call;
                    }
                    self.error("親クラスが存在しないため super を使用できません", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
            };
            let candidates = match self.classes[pid as usize].methods.get(name).cloned() {
                Some(c) => c,
                None => {
                    if let Some(call) = self.object_super_call(cid, name, args, span) {
                        return call;
                    }
                    if let Some(call) = self.collection_super_call(cid, name, args, span) {
                        return call;
                    }
                    self.error(format!("親クラスにメソッド '{}' が見つかりません", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
            };
            let typed_args = self.analyze_call_args(args, &candidates, 0);
            let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
            let minfo = match self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                Some(m) => m,
                None => {
                    self.error(
                        format!("引数に一致する親クラスのメソッド 'super.{}' が見つかりません", name),
                        span,
                    );
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
            };
            self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, Some(cid)), &arg_types, span);
            let this_slot = self.resolve_this_slot(span);
            let mut call_args = vec![TypedExpr {
                kind: TypedExprKind::LocalGet(this_slot),
                ty: Type::Class(cid),
                line,
            }];
            for (i, ((ta, &pty), raw)) in typed_args.into_iter().zip(minfo.params.iter()).zip(args.iter()).enumerate() {
                call_args.push(self.coerce_argument(ta, pty, (minfo.func_id, i), raw.span, &format!("super.{} の引数", name)));
            }
            return TypedExpr {
                kind: TypedExprKind::CallUser {
                    func_id: minfo.func_id,
                    args: call_args,
                },
                ty: minfo.return_type,
                line,
            };
        }

        if let Some(target_expr) = target {
            if let Some(call) = self.analyze_current_thread(target_expr, name, args, line) {
                return call;
            }
            if self.report_missing_static(target_expr, name, true, span) {
                return error_typed_expr(line);
            }
            if let ExprKind::Ident(var) = &target_expr.kind {
                if let Some(v) = self.lookup_var(var).filter(|v| v.is_primitive) {
                    let ty = self.format_type(v.ty);
                    self.error(format!("{ty} 型は基本型なので、メソッド '.{name}' を呼び出せません"), span);
                    return error_typed_expr(line);
                }
            }
            if let ("printStackTrace", [output]) = (name, args) {
                if let Some(printed) = self.analyze_stack_trace_output(target_expr, output, span) {
                    return printed;
                }
            }
            let tt = self.analyze_expr(target_expr);
            let tt = self.as_receiver(tt, name, args.len());
            // `Vector` の古いメソッドは、List の同じ働きのものとして扱う
            let name = match name {
                _ if !matches!(tt.ty, Type::List(_)) => name,
                "addElement" => "add",
                "elementAt" => "get",
                "firstElement" => "getFirst",
                "lastElement" => "getLast",
                "removeAllElements" => "clear",
                _ => name,
            };
            self.check_read_only(target_expr, &tt, name, args, span);
            if let Some(call) = self.analyze_library_instance(&tt, name, args, span) {
                return call;
            }
            if let Some(call) = self.analyze_throwable_state(&tt, name, args, span) {
                return call;
            }
            if tt.ty == Type::Object
                && !matches!(name, "toString" | "equals" | "hashCode" | "getClass")
                && self.is_declared_object(target_expr)
            {
                self.error(
                    format!("Object 型にメソッド '.{name}' は存在しません（使うには、元の型にキャストしてください）"),
                    span,
                );
                return error_typed_expr(line);
            }
            let is_collection = matches!(tt.ty, Type::Collection(_));
            let Some(mut tt) = self.collection_as_list(tt, name, args, span) else {
                return error_typed_expr(line);
            };
            if is_collection && name == "remove" {
                let value = self.analyze_expr(&args[0]);
                return TypedExpr {
                    kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::ListRemoveValue, args: vec![tt, value] },
                    ty: Type::Boolean,
                    line,
                };
            }
            if let Type::Class(cid) = tt.ty {
                if !self.classes[cid as usize].methods.contains_key(name)
                    && !matches!(name, "equals" | "hashCode" | "toString" | "getClass")
                {
                    if let Some((ty, key)) = self.functional_type_of(cid) {
                        tt = self.bind_functional(tt, ty, key);
                    }
                }
            }
            if let Some(call) = self.analyze_functional_combinator(&tt, name, args, span) {
                return call;
            }
            if tt.ty == Type::Builtin(BuiltinClass::PriorityQueue)
                && matches!(name, "stream" | "forEach" | "iterator" | "toArray" | "removeIf" | "containsAll")
            {
                let elem = self.priority_queue_elem(&tt);
                tt.ty = Type::List(elem);
            }
            if let Type::Builtin(
                bc @ (BuiltinClass::OptionalInt | BuiltinClass::OptionalLong | BuiltinClass::OptionalDouble),
            ) = tt.ty
            {
                let kept = matches!(name, "isPresent" | "isEmpty" | "getAsInt" | "getAsDouble" | "orElse");
                if !matches!(name, "toString" | "equals" | "hashCode") && (bc == BuiltinClass::OptionalLong || !kept) {
                    let elem = match bc {
                        BuiltinClass::OptionalInt => ElemType::Int,
                        BuiltinClass::OptionalLong => ElemType::Long,
                        _ => ElemType::Double,
                    };
                    tt = TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "OptionalInt::toOptional".to_string(),
                            args: vec![tt],
                        },
                        ty: Type::Optional(elem),
                        line,
                    };
                }
            }
            if name == "getClass" && args.is_empty() {
                // `Short` と `Byte` の値は `int` で持つので、宣言から分かるときだけ、その名前にする
                if let Some(class) = target.and_then(|t| self.narrow_wrapper(&tt, t)) {
                    return self.class_object(qualified_name(class), line);
                }
            }
            if name == "getClass"
                && args.is_empty()
                && (matches!(
                    tt.ty,
                    Type::String
                        | Type::StringBuilder
                        | Type::List(_)
                        | Type::Set(_)
                        | Type::Map(_, _)
                        | Type::Optional(_)
                        | Type::Builtin(_)
                ) || target.is_some_and(|t| self.is_wrapper_value(&tt, t)))
            {
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Object::getClass".to_string(), args: vec![tt] },
                    ty: Type::Builtin(BuiltinClass::Class),
                    line,
                };
            }
            if matches!(tt.ty, Type::Optional(_) | Type::Array(_, _) | Type::Exception(_) | Type::MapEntry(_, _))
                && matches!((name, args.len()), ("equals", 1) | ("hashCode", 0))
            {
                let mut call_args = vec![tt];
                call_args.extend(args.iter().map(|a| self.analyze_expr(a)));
                return TypedExpr {
                    kind: TypedExprKind::CallNative { name: format!("Object::{name}"), args: call_args },
                    ty: if name == "equals" { Type::Boolean } else { Type::Int },
                    line,
                };
            }
            if let Type::Optional(elem) = tt.ty {
                return self.analyze_optional_method(tt, elem, name, args, span);
            }
            if let Type::Stream(elem) = tt.ty {
                return self.analyze_stream_method(tt, elem, name, args, span);
            }
            if tt.ty.is_array() {
                if name == "getClass" && args.is_empty() {
                    let kind = self.array_kind(&tt).or(Some(ArrayKind::Primitive));
                    let array_type = self.array_type(tt.ty, kind, 32);
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Object::getClass".to_string(),
                            args: vec![Self::tag_array(tt, array_type)],
                        },
                        ty: Type::Builtin(BuiltinClass::Class),
                        line,
                    };
                }
            }
            if let Type::Array(elem, dims) = tt.ty {
                if name == "toString" && args.is_empty() {
                    let prefix = self.format_array_jvm_prefix(elem, dims);
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Array::toObjectString".to_string(),
                            args: vec![
                                tt,
                                TypedExpr {
                                    kind: TypedExprKind::StringLit(prefix),
                                    ty: Type::String,
                                    line,
                                },
                            ],
                        },
                        ty: Type::String,
                        line,
                    };
                }
            }
            if matches!(tt.ty, Type::Array(_, _)) && name == "clone" && args.is_empty() {
                let ty = tt.ty;
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Array::clone".to_string(),
                        args: vec![tt],
                    },
                    ty,
                    line,
                };
            }
            if matches!(tt.ty, Type::List(_) | Type::Set(_) | Type::Map(_, _) | Type::Object | Type::Any)
                && name == "equals"
                && args.len() == 1
            {
                let other = self.analyze_expr(&args[0]);
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::equals".to_string(),
                        args: vec![tt, other],
                    },
                    ty: Type::Boolean,
                    line,
                };
            }
            if matches!(tt.ty, Type::List(_) | Type::Set(_) | Type::Map(_, _))
                && name == "toString"
                && args.is_empty()
            {
                return TypedExpr {
                    kind: TypedExprKind::ToString(Box::new(tt)),
                    ty: Type::String,
                    line,
                };
            }
            if let Type::List(elem) = tt.ty {
                if matches!(name, "stream" | "forEach" | "removeIf" | "sort" | "replaceAll") {
                    return self.analyze_list_functional_method(tt, elem, name, args, span);
                }
            }
            if matches!(tt.ty, Type::Any | Type::Object) && target.is_some_and(|t| !self.check_type_var_call(t, name, span)) {
                return error_typed_expr(line);
            }
            if matches!(tt.ty, Type::Object | Type::Any) && name == "getClass" && args.is_empty() {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::getClass".to_string(),
                        args: vec![tt],
                    },
                    ty: Type::Builtin(BuiltinClass::Class),
                    line,
                };
            }
            if matches!(tt.ty, Type::Object | Type::Any)
                && matches!(
                    name,
                    "stream"
                        | "size"
                        | "length"
                        | "compareTo"
                        | "toUpperCase"
                        | "toLowerCase"
                        | "trim"
                        | "name"
                        | "ordinal"
                        | "isEmpty"
                        | "isBlank"
                        | "test"
                        | "apply"
                        | "getKey"
                        | "getValue"
                )
            {
                let mut call_args = vec![tt];
                for a in args {
                    call_args.push(self.analyze_expr(a));
                }
                let ret_ty = match name {
                    "stream" => Type::Stream(ElemType::Object),
                    "size" | "length" | "compareTo" | "ordinal" => Type::Int,
                    "toUpperCase" | "toLowerCase" | "trim" | "name" => Type::String,
                    "test" | "isEmpty" | "isBlank" => Type::Boolean,
                    _ => Type::Any,
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Dynamic::{}", name),
                        args: call_args,
                    },
                    ty: ret_ty,
                    line,
                };
            }
            let wrapper = match tt.ty {
                Type::Int => "Integer",
                Type::Long => "Long",
                Type::Float => "Float",
                Type::Double => "Double",
                Type::Char => "Character",
                Type::Boolean => "Boolean",
                _ => "",
            };
            // 基本型の変数は、ここに来る前にエラーになっている
            let is_wrapper_value = matches!(tt.kind, TypedExprKind::LocalGet(_)) || self.may_be_null_boxed(&tt);
            if name == "compareTo" && args.len() == 1 && !wrapper.is_empty() && is_wrapper_value {
                let ty = tt.ty;
                let other = self.analyze_expr(&args[0]);
                let other = self.coerce_for_assignment(other, ty, args[0].span, "compareTo の引数");
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Boxed::compareTo".to_string(),
                        args: vec![tt, other],
                    },
                    ty: Type::Int,
                    line,
                };
            }
            let to_number = match name {
                "doubleValue" => Some(("Number::doubleValue", Type::Double)),
                "floatValue" => Some(("Number::floatValue", Type::Float)),
                "longValue" => Some(("Number::longValue", Type::Long)),
                "intValue" => Some(("Number::intValue", Type::Int)),
                _ => None,
            };
            let is_number = tt.ty.is_numeric() || matches!(tt.ty, Type::Any | Type::Object);
            if let Some((native, ret_ty)) = to_number.filter(|_| is_number) {
                let tt = if tt.ty.is_numeric() {
                    self.unbox(tt)
                } else {
                    TypedExpr { ty: tt.ty, line, kind: TypedExprKind::UnboxCheck(Box::new(tt)) }
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: native.to_string(),
                        args: vec![tt],
                    },
                    ty: ret_ty,
                    line,
                };
            }
            if let Type::MapEntry(k, v) = tt.ty {
                if name == "getKey" && args.is_empty() {
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map.Entry::getKey".to_string(),
                            args: vec![tt],
                        },
                        ty: k.to_elem().to_type(),
                        line,
                    };
                }
                if name == "getValue" && args.is_empty() {
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map.Entry::getValue".to_string(),
                            args: vec![tt],
                        },
                        ty: v.to_elem().to_type(),
                        line,
                    };
                }
                if name == "setValue" && args.len() == 1 {
                    let ty = v.to_elem().to_type();
                    let value = self.analyze_expr_with_expected(&args[0], Some(ty));
                    let value = self.coerce_for_assignment(value, ty, args[0].span, "setValue の引数");
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map.Entry::setValue".to_string(),
                            args: vec![tt, value],
                        },
                        ty,
                        line,
                    };
                }
                if name == "toString" && args.is_empty() {
                    return TypedExpr {
                        kind: TypedExprKind::ToString(Box::new(tt)),
                        ty: Type::String,
                        line,
                    };
                }
            }
            if let Type::Builtin(bc) = tt.ty {
                return self.analyze_builtin_instance_method(tt, bc, name, args, span);
            }
            if let (Type::List(elem) | Type::Set(elem), "toArray") = (tt.ty, name) {
                return self.analyze_to_array(tt, elem, args, span);
            }
            if let Type::Set(elem) = tt.ty {
                if name == "stream" && args.is_empty() {
                    return TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StreamFromCollection,
                            args: vec![tt],
                        },
                        ty: Type::Stream(elem),
                        line,
                    };
                }
                if name == "forEach" && args.len() == 1 {
                    let consumer = self.analyze_expr_with_expected(&args[0], Some(Type::Consumer(elem)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Set::forEach".to_string(),
                            args: vec![tt, consumer],
                        },
                        ty: Type::Void,
                        line,
                    };
                }
                if name == "removeIf" && args.len() == 1 {
                    let pred = self.analyze_expr_with_expected(&args[0], Some(Type::Predicate(elem)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Set::removeIf".to_string(),
                            args: vec![tt, pred],
                        },
                        ty: Type::Boolean,
                        line,
                    };
                }
            }
            if let Type::Map(k, v) = tt.ty {
                // キーと値の組が一致するときだけ変更する `remove(key, value)`・`replace(key, old, new)`
                if matches!((name, args.len()), ("remove", 2) | ("replace", 3)) {
                    let native = if name == "remove" { "Map::removeEntry" } else { "Map::replaceEntry" };
                    let mut call_args = vec![tt];
                    for (i, a) in args.iter().enumerate() {
                        let ty = if i == 0 { k.to_type() } else { v.to_type() };
                        let value = self.analyze_expr_with_expected(a, Some(ty));
                        call_args.push(if name == "replace" {
                            self.coerce_element(value, ty, a.span, "Map.replace の値")
                        } else {
                            self.coerce_lookup_arg(value, ty, a.span, &format!("Map.{name} の引数"))
                        });
                    }
                    return TypedExpr {
                        kind: TypedExprKind::CallNative { name: native.to_string(), args: call_args },
                        ty: Type::Boolean,
                        line,
                    };
                }
                let takes_value = match name {
                    "put" | "putIfAbsent" | "getOrDefault" | "replace" => args.len() == 2,
                    _ => false,
                };
                if takes_value {
                    let key = self.analyze_expr_with_expected(&args[0], Some(k.to_type()));
                    let value = self.analyze_expr_with_expected(&args[1], Some(v.to_type()));
                    return self.analyze_map_method(tt, k, v, name, vec![key, value], args, span);
                }
                if name == "forEach" && args.len() == 1 {
                    let consumer = self.analyze_expr_with_expected(&args[0], Some(Type::BiConsumer(k, v)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map::forEach".to_string(),
                            args: vec![tt, consumer],
                        },
                        ty: Type::Void,
                        line,
                    };
                }
                if name == "replaceAll" && args.len() == 1 {
                    let func = self.analyze_expr_with_expected(&args[0], Some(Type::BiFunction(k, v, v)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative { name: "Map::replaceAll".to_string(), args: vec![tt, func] },
                        ty: Type::Void,
                        line,
                    };
                }
                if name == "compute" && args.len() == 2 {
                    let key = self.analyze_expr(&args[0]);
                    let func = self.analyze_expr_with_expected(&args[1], Some(Type::BiFunction(k, v, v)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map::compute".to_string(),
                            args: vec![tt, key, func],
                        },
                        ty: v.to_type(),
                        line,
                    };
                }
                if name == "computeIfPresent" && args.len() == 2 {
                    let key = self.analyze_expr(&args[0]);
                    let func = self.analyze_expr_with_expected(&args[1], Some(Type::BiFunction(k, v, v)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map::computeIfPresent".to_string(),
                            args: vec![tt, key, func],
                        },
                        ty: v.to_type(),
                        line,
                    };
                }
                if name == "computeIfAbsent" && args.len() == 2 {
                    let key = self.analyze_expr(&args[0]);
                    let func = self.analyze_expr_with_expected(&args[1], Some(Type::Function(k, v)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map::computeIfAbsent".to_string(),
                            args: vec![tt, key, func],
                        },
                        ty: v.to_type(),
                        line,
                    };
                }
                if name == "merge" && args.len() == 3 {
                    let key = self.analyze_expr(&args[0]);
                    let val = self.analyze_expr(&args[1]);
                    let func = self.analyze_expr_with_expected(&args[2], Some(Type::BiFunction(v, v, v)));
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Map::merge".to_string(),
                            args: vec![tt, key, val, func],
                        },
                        ty: v.to_type(),
                        line,
                    };
                }
            }
            if let Type::List(elem) = tt.ty {
                if (name == "add" && (args.len() == 1 || args.len() == 2))
                    || (name == "set" && args.len() == 2)
                {
                    let val_idx = args.len() - 1;
                    let typed_args: Vec<TypedExpr> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            if i == val_idx {
                                self.analyze_expr_with_expected(a, Some(elem.to_type()))
                            } else {
                                self.analyze_expr(a)
                            }
                        })
                        .collect();
                    return self.analyze_list_method(tt, elem, name, typed_args, args, span);
                }
            }
            if let Type::Class(cid) = tt.ty {
                let recv_generic_arg0 = match &tt.kind {
                    _ if !self.classes[cid as usize].type_args.is_empty() => None,
                    TypedExprKind::LocalGet(slot) => self.lookup_local_generic_arg0(*slot),
                    TypedExprKind::NewObject { args: ctor_args, .. } => {
                        ctor_args.first().map(|a| a.ty).filter(|&t| t != Type::Object && t != Type::Null)
                    }
                    _ => None,
                };
                if self.classes[cid as usize].methods.contains_key(name) {
                    let candidates = self.method_overloads(cid, name);
                    let has_type_params = |c: &ClassMethodInfo| {
                        c.params.len() == args.len() && c.generic.as_ref().is_some_and(|g| g.has_type_params())
                    };
                    if recv_generic_arg0.is_none() && candidates.iter().any(has_type_params) {
                        let typed_args = self.analyze_call_args(args, &candidates, 0);
                        return self.analyze_class_method_call(tt, cid, name, typed_args, args, span);
                    }
                    let typed_args: Vec<TypedExpr> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let candidate = candidates.iter().find(|c| c.params.len() == args.len());
                            if closures::is_lambda_like(a) {
                                let generic = candidate.and_then(|c| c.generic.clone());
                                if let Some(ty) = generic.and_then(|g| self.lower_bound_param(&g, i, a.span)) {
                                    return self.analyze_expr_with_expected(a, Some(ty));
                                }
                            }
                            let param_exp = candidate
                                .and_then(|c| c.params.get(i).copied())
                                .map(|pt| match (pt, recv_generic_arg0) {
                                    (Type::Function(ElemType::Object, r), Some(g0)) => {
                                        Type::Function(type_to_elem_opt(g0).unwrap_or(ElemType::Object), r)
                                    }
                                    (Type::Predicate(ElemType::Object), Some(g0)) => {
                                        Type::Predicate(type_to_elem_opt(g0).unwrap_or(ElemType::Object))
                                    }
                                    (Type::Consumer(ElemType::Object), Some(g0)) => {
                                        Type::Consumer(type_to_elem_opt(g0).unwrap_or(ElemType::Object))
                                    }
                                    (other, _) => other,
                                });
                            self.analyze_expr_with_expected(a, param_exp)
                        })
                        .collect();
                    let mut res = self.analyze_class_method_call(tt, cid, name, typed_args, args, span);
                    if res.ty == Type::Any && self.classes[cid as usize].type_param_count == 1 {
                        if let Some(g0) = recv_generic_arg0 {
                            res.ty = g0;
                        }
                    }
                    return res;
                }
            }
            if let (Type::Map(k, v), "__removeEldestWhen") = (tt.ty, name) {
                return self.analyze_map_method(tt, k, v, name, Vec::new(), args, span);
            }
            let typed_args: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
            if matches!(tt.ty, Type::Exception(_)) && typed_args.is_empty() {
                if let Some(call) = self.throwable_method_call(&tt, name, false) {
                    return call;
                }
            }
            if matches!(
                tt.ty,
                Type::String
                    | Type::List(_)
                    | Type::Set(_)
                    | Type::Map(_, _)
                    | Type::Object
                    | Type::Any
                    | Type::Int
                    | Type::Long
                    | Type::Float
                    | Type::Double
                    | Type::Boolean
                    | Type::Char
            ) && name == "hashCode"
                && typed_args.is_empty()
            {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::hashCode".to_string(),
                        args: vec![tt],
                    },
                    ty: Type::Int,
                    line,
                };
            }
            if matches!(
                tt.ty,
                Type::Int
                    | Type::Long
                    | Type::Float
                    | Type::Double
                    | Type::Boolean
                    | Type::Char
                    | Type::Object
                    | Type::Any
                    | Type::StringBuilder
            ) && name == "equals"
                && typed_args.len() == 1
            {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::equals".to_string(),
                        args: vec![tt, typed_args.into_iter().next().unwrap()],
                    },
                    ty: Type::Boolean,
                    line,
                };
            }
            if matches!(
                tt.ty,
                Type::Int
                    | Type::Long
                    | Type::Float
                    | Type::Double
                    | Type::Boolean
                    | Type::Char
                    | Type::Object
                    | Type::Any
            ) && name == "toString"
                && typed_args.is_empty()
            {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::toString".to_string(),
                        args: vec![tt],
                    },
                    ty: Type::String,
                    line,
                };
            }
            if tt.ty == Type::String {
                return self.analyze_string_method(tt, name, typed_args, args, span);
            }
            if tt.ty.is_array() {
                if name == "getClass" && args.is_empty() {
                    let kind = self.array_kind(&tt).or(Some(ArrayKind::Primitive));
                    let array_type = self.array_type(tt.ty, kind, 32);
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Object::getClass".to_string(),
                            args: vec![Self::tag_array(tt, array_type)],
                        },
                        ty: Type::Builtin(BuiltinClass::Class),
                        line,
                    };
                }
            }
            if let Type::Array(elem, dims) = tt.ty {
                if name == "toString" && args.is_empty() {
                    let prefix = self.format_array_jvm_prefix(elem, dims);
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Array::toObjectString".to_string(),
                            args: vec![
                                tt,
                                TypedExpr {
                                    kind: TypedExprKind::StringLit(prefix),
                                    ty: Type::String,
                                    line,
                                },
                            ],
                        },
                        ty: Type::String,
                        line,
                    };
                }
            }
            if matches!(tt.ty, Type::Array(_, _)) && name == "clone" && args.is_empty() {
                let ty = tt.ty;
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Array::clone".to_string(),
                        args: vec![tt],
                    },
                    ty,
                    line,
                };
            }
            if matches!(tt.ty, Type::List(_) | Type::Set(_) | Type::Map(_, _) | Type::Object | Type::Any)
                && name == "equals"
                && args.len() == 1
            {
                let other = self.analyze_expr(&args[0]);
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::equals".to_string(),
                        args: vec![tt, other],
                    },
                    ty: Type::Boolean,
                    line,
                };
            }
            if matches!(tt.ty, Type::List(_) | Type::Set(_) | Type::Map(_, _))
                && name == "toString"
                && args.is_empty()
            {
                return TypedExpr {
                    kind: TypedExprKind::ToString(Box::new(tt)),
                    ty: Type::String,
                    line,
                };
            }
            if let Type::List(elem) = tt.ty {
                return self.analyze_list_method(tt, elem, name, typed_args, args, span);
            }
            if let Type::Set(elem) = tt.ty {
                return self.analyze_set_method(tt, elem, name, typed_args, args, span);
            }
            if let Type::Map(k, v) = tt.ty {
                return self.analyze_map_method(tt, k, v, name, typed_args, args, span);
            }
            if tt.ty == Type::StringBuilder {
                return self.analyze_sb_method(tt, name, typed_args, span);
            }
            if let Some(res) = self.try_analyze_functional_call(&tt, name, &typed_args, args, span) {
                return res;
            }
            if let Type::Class(cid) = tt.ty {
                return self.analyze_class_method_call(tt, cid, name, typed_args, args, span);
            }
            if tt.ty != Type::Error {
                let msg = if tt.ty.is_array() && name == "length" {
                    format!(
                        "{} 型にメソッド '.length()' は存在しません（配列の長さは length() ではなく length（括弧なし）で取得します）",
                        self.format_type(tt.ty)
                    )
                } else {
                    format!("{} 型にメソッド '.{}' は存在しません", self.format_type(tt.ty), name)
                };
                self.error(msg, span);
            }
            return TypedExpr {
                kind: TypedExprKind::NullLit,
                ty: Type::Error,
                line,
            };
        }

        // Unqualified method call: check current class instance methods first
        if let Some(cid) = self.current_class {
            if name == "getClass" && args.is_empty() {
                let this_slot = self.resolve_this_slot(span);
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Object::getClass".to_string(),
                        args: vec![TypedExpr {
                            kind: TypedExprKind::LocalGet(this_slot),
                            ty: Type::Class(cid),
                            line,
                        }],
                    },
                    ty: Type::Builtin(BuiltinClass::Class),
                    line,
                };
            }
            let is_throwable_method = args.is_empty()
                && self.exception_root(cid).is_some()
                && matches!(name, "getMessage" | "getLocalizedMessage" | "getCause" | "printStackTrace");
            if self.classes[cid as usize].methods.contains_key(name) || is_throwable_method {
                let candidates = self.method_overloads(cid, name);
                let typed_args = self.analyze_call_args(args, &candidates, 0);
                if let Some(m) = self.static_overload(cid, name, &candidates, &typed_args) {
                    return self.static_method_call(m, name, typed_args, args, span);
                }
                let this_slot = self.resolve_this_slot(span);
                self.check_prologue(&format!("メソッド '{name}'"), span);
                let receiver = TypedExpr {
                    kind: TypedExprKind::LocalGet(this_slot),
                    ty: Type::Class(cid),
                    line,
                };
                return self.analyze_class_method_call(receiver, cid, name, typed_args, args, span);
            }
            let static_owner = self.enclosing_static_owner(name);
            if static_owner != Some(cid) && self.inherits_collection_method(cid, name) {
                let this = Expr { kind: ExprKind::This, span };
                return self.analyze_method_call(Some(&this), name, args, expected, span);
            }
            if static_owner.is_none_or(|o| o != cid) {
                if let Some((receiver, owner)) = self.resolve_outer_method(name, span) {
                    let candidates = self.method_overloads(owner, name);
                    let typed_args = self.analyze_call_args(args, &candidates, 0);
                    return self.analyze_class_method_call(receiver, owner, name, typed_args, args, span);
                }
            }
            if let Some(candidates) = static_owner.and_then(|o| self.find_static_methods(o, name)) {
                let typed_args = self.analyze_call_args(args, &candidates, 0);
                let inferred_types: Vec<Type> = typed_args.iter().map(|a| self.inference_type(a)).collect();
                let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
                if let Some(minfo) = self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                    self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, None), &arg_types, span);
                    let context = format!("{}.{} の引数", self.classes[cid as usize].name, name);
                    let final_args =
                        self.coerce_call_args(minfo.func_id, typed_args, args, &minfo.params, minfo.is_varargs, &context, line);
                    let ret_ty = if minfo.return_type == Type::Any {
                        minfo
                            .params
                            .iter()
                            .zip(arg_types.iter())
                            .find_map(|(&p, &a)| {
                                if p == Type::Any && a != Type::Any && a != Type::Null && a != Type::Error {
                                    Some(a)
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(Type::Any)
                    } else {
                        minfo.return_type
                    };
                    let ret_ty = self.infer_return_type(&minfo.generic, ret_ty, &inferred_types, span);
                    return TypedExpr {
                        kind: TypedExprKind::CallUser {
                            func_id: minfo.func_id,
                            args: final_args,
                        },
                        ty: ret_ty,
                        line,
                    };
                }
            }
        }

        // User-defined top-level method call
        let candidates = self.functions.get(name).cloned().unwrap_or_default();
        let typed_args = self.analyze_call_args(args, &candidates, 0);
        self.analyze_user_call(name, typed_args, args, span)
    }

    /// `name` という名前の、インスタンスメソッドと static メソッド
    fn method_overloads(&self, cid: u16, name: &str) -> Vec<ClassMethodInfo> {
        let mut found = self.classes[cid as usize].methods.get(name).cloned().unwrap_or_default();
        found.extend(self.find_static_methods(cid, name).unwrap_or_default());
        found
    }

    /// `candidates` から選ばれるのが static メソッドなら、そのメソッド
    fn static_overload(
        &self,
        cid: u16,
        name: &str,
        candidates: &[ClassMethodInfo],
        typed_args: &[TypedExpr],
    ) -> Option<ClassMethodInfo> {
        let statics = self.find_static_methods(cid, name)?;
        let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
        let chosen = self.resolve_class_method_overload(candidates, &arg_types, &self.boxed_args(typed_args))?;
        statics.iter().any(|m| m.func_id == chosen.func_id).then_some(chosen)
    }

    fn static_method_call(
        &mut self,
        m: ClassMethodInfo,
        name: &str,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let inferred_types: Vec<Type> = typed_args.iter().map(|a| self.inference_type(a)).collect();
        let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
        self.check_call_throws(&m.throws, &m.generic, (m.func_id, None), &arg_types, span);
        let ctx = format!("メソッド '{}' の引数", name);
        let args = self.coerce_call_args(m.func_id, typed_args, raw_args, &m.params, m.is_varargs, &ctx, span.line);
        TypedExpr {
            kind: TypedExprKind::CallUser { func_id: m.func_id, args },
            ty: self.infer_return_type(&m.generic, m.return_type, &inferred_types, span),
            line: span.line,
        }
    }

    fn analyze_class_method_call(
        &mut self,
        receiver: TypedExpr,
        cid: u16,
        name: &str,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        if self.classes[cid as usize].methods.contains_key(name) {
            let mut candidates = self.method_overloads(cid, name);
            if !self.can_access_private(cid) {
                // 外から見えない private のオーバーロードは、選ぶ対象にならない
                candidates.retain(|m| m.access != crate::ast::Access::Private);
            }
            if candidates.is_empty() {
                candidates = self.method_overloads(cid, name);
                self.error(
                    format!(
                        "private メソッド '{}.{}' にはクラス外からアクセスできません",
                        self.classes[cid as usize].name, name
                    ),
                    span,
                );
            }
            if let Some(m) = self.static_overload(cid, name, &candidates, &typed_args) {
                return self.static_method_call(m, name, typed_args, raw_args, span);
            }
            let inferred_types: Vec<Type> = typed_args.iter().map(|a| self.inference_type(a)).collect();
            let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
            let minfo = match self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                Some(m) => m,
                // `Map<String, V>` を継承したクラスの `get(Object)` など
                None if self.backing_type(receiver.ty).is_some() => {
                    let receiver = self.as_collection(receiver);
                    return self.collection_call(receiver, name, typed_args, raw_args, span);
                }
                // `equals(P)` だけを宣言したクラスにも、Object の `equals(Object)` がある
                None if name == "equals" && typed_args.len() == 1 => {
                    let mut args = vec![receiver];
                    args.extend(typed_args);
                    return TypedExpr {
                        kind: TypedExprKind::CallNative { name: "Object::equals".to_string(), args },
                        ty: Type::Boolean,
                        line,
                    };
                }
                None => {
                    self.error(
                        format!(
                            "引数に一致するメソッド '{}.{}' が見つかりません",
                            self.classes[cid as usize].name, name
                        ),
                        span,
                    );
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
            };
            self.check_call_throws(&minfo.throws, &minfo.generic, (minfo.func_id, Some(cid)), &arg_types, span);
            self.check_invariance(minfo.func_id, &minfo.params, &typed_args, span);
            let checked = self.coerce_call_args(
                minfo.func_id,
                typed_args,
                raw_args,
                &minfo.params,
                minfo.is_varargs,
                &format!("メソッド '{}' の引数", name),
                line,
            );
            let vtable_key = minfo.key.clone();
            return TypedExpr {
                kind: TypedExprKind::CallVirtual {
                    receiver: Box::new(receiver),
                    method_name: vtable_key,
                    args: checked,
                    default_func: (self.classes[cid as usize].is_interface && !minfo.is_abstract)
                        .then_some(minfo.func_id),
                },
                ty: self.infer_return_type(&minfo.generic, minfo.return_type, &inferred_types, span),
                line,
            };
        }

        if typed_args.is_empty() && self.exception_root(cid).is_some() {
            if let Some(call) = self.throwable_method_call(&receiver, name, false) {
                return call;
            }
        }

        // `m.f()` のように、インスタンス経由で static メソッドを呼ぶ
        if let Some(candidates) = self.find_static_methods(cid, name) {
            let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
            if let Some(m) = self.resolve_class_method_overload(&candidates, &arg_types, &self.boxed_args(&typed_args)) {
                return self.static_method_call(m, name, typed_args, raw_args, span);
            }
        }

        // `compareTo` を宣言していない抽象クラスや、`<T extends A & Comparable<T>>` の値の比較
        if name == "compareTo" && typed_args.len() == 1 && self.classes[cid as usize].is_comparable {
            let mut args = vec![receiver];
            args.extend(typed_args);
            return TypedExpr { kind: TypedExprKind::CallNative { name: "Dynamic::compareTo".to_string(), args }, ty: Type::Int, line };
        }

        // Built-in fallback for Object.toString(), Object.equals(other), Object.hashCode()
        if name == "toString" && typed_args.is_empty() {
            return TypedExpr {
                kind: TypedExprKind::ToString(Box::new(receiver)),
                ty: Type::String,
                line,
            };
        }
        if name == "equals" && typed_args.len() == 1 {
            let other = typed_args.into_iter().next().unwrap();
            return TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Object::equals".to_string(),
                    args: vec![receiver, other],
                },
                ty: Type::Boolean,
                line,
            };
        }
        if name == "hashCode" && typed_args.is_empty() {
            return TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Objects::hashCode".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Int,
                line,
            };
        }
        if name == "getClass" && typed_args.is_empty() {
            return TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Object::getClass".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::Class),
                line,
            };
        }

        self.error(
            format!(
                "クラス '{}' にメソッド '.{}' は存在しません",
                self.classes[cid as usize].name, name
            ),
            span,
        );
        TypedExpr {
            kind: TypedExprKind::NullLit,
            ty: Type::Error,
            line,
        }
    }

    fn analyze_list_of(&mut self, args: &[Expr], expected: Option<Type>, span: Span) -> TypedExpr {
        self.analyze_elements(args, expected, true, span)
    }

    /// `List.of(…)` の要素。`DoubleStream.of(1, 2)` のように、要素が基本型なら `is_boxed` は偽で、広い型への変換もする
    fn analyze_elements(&mut self, args: &[Expr], expected: Option<Type>, is_boxed: bool, span: Span) -> TypedExpr {
        let line = span.line;
        if args.is_empty() {
            let ty = match expected {
                Some(Type::List(e)) => Type::List(e),
                _ => Type::List(ElemType::Object),
            };
            return TypedExpr {
                kind: TypedExprKind::BuildList(vec![]),
                ty,
                line,
            };
        }

        let elem_expected = match expected {
            Some(Type::List(e)) => Some(e.to_type()),
            _ => None,
        };
        let mut typed_args = Vec::with_capacity(args.len());
        let first = self.analyze_expr_with_expected(&args[0], elem_expected);
        if args.len() == 1 {
            if let Type::Array(arr_elem, 1) = first.ty {
                if !self.is_primitive_array(&first) {
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "List::ofArray".to_string(),
                            args: vec![first],
                        },
                        ty: Type::List(arr_elem),
                        line,
                    };
                }
            }
        }
        let mut pre_analyzed: Vec<TypedExpr> = Vec::with_capacity(args.len());
        let inferred_ty = if let Some(exp) = elem_expected {
            pre_analyzed.push(first);
            for a in &args[1..] {
                pre_analyzed.push(self.analyze_expr_with_expected(a, Some(exp)));
            }
            exp
        } else {
            pre_analyzed.push(first);
            for a in &args[1..] {
                pre_analyzed.push(self.analyze_expr(a));
            }
            self.common_elem_type(&pre_analyzed)
        };
        let elem = ElemType::from_type(inferred_ty);
        if elem.is_none() && inferred_ty != Type::Error {
            self.error(
                format!("List.of の要素型 '{}' はサポートされていません", inferred_ty),
                args[0].span,
            );
        }
        for (ta, a) in pre_analyzed.into_iter().zip(args.iter()) {
            let context = "List.of の要素";
            typed_args.push(if is_boxed {
                self.coerce_element(ta, inferred_ty, a.span, context)
            } else {
                self.coerce_for_assignment(ta, inferred_ty, a.span, context)
            });
        }
        let ty = match elem {
            Some(e) => Type::List(e),
            None => Type::Error,
        };
        TypedExpr {
            kind: TypedExprKind::BuildList(typed_args),
            ty,
            line,
        }
    }

    fn analyze_set_of(&mut self, args: &[Expr], expected: Option<Type>, span: Span) -> TypedExpr {
        let line = span.line;
        if args.is_empty() {
            let ty = match expected {
                Some(Type::Set(e)) => Type::Set(e),
                _ => Type::Set(ElemType::Object),
            };
            return TypedExpr {
                kind: TypedExprKind::BuildSet(vec![]),
                ty,
                line,
            };
        }
        let elem_expected = match expected {
            Some(Type::Set(e)) => Some(e.to_type()),
            _ => None,
        };
        let first = self.analyze_expr_with_expected(&args[0], elem_expected);
        if args.len() == 1 {
            if let Type::Array(arr_elem, 1) = first.ty {
                if !self.is_primitive_array(&first) {
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "List::ofArray".to_string(),
                            args: vec![first],
                        },
                        ty: Type::List(arr_elem),
                        line,
                    };
                }
            }
        }
        let mut analyzed = vec![first];
        for a in &args[1..] {
            analyzed.push(self.analyze_expr_with_expected(a, elem_expected));
        }
        let inferred_ty = elem_expected.unwrap_or_else(|| self.common_elem_type(&analyzed));
        let elem = type_to_elem_opt(inferred_ty);
        let mut typed_args = Vec::with_capacity(args.len());
        for (ta, a) in analyzed.into_iter().zip(args) {
            typed_args.push(self.coerce_element(ta, inferred_ty, a.span, "Set.of の要素"));
        }
        TypedExpr {
            kind: TypedExprKind::BuildSet(typed_args),
            ty: elem.map(Type::Set).unwrap_or(Type::Error),
            line,
        }
    }

    fn analyze_map_of(&mut self, args: &[Expr], expected: Option<Type>, span: Span) -> TypedExpr {
        let line = span.line;
        if args.len() % 2 != 0 {
            self.error("Map.of はキーと値のペア（偶数個の引数）で指定してください", span);
            return TypedExpr { kind: TypedExprKind::BuildMap(vec![]), ty: Type::Error, line };
        }
        if args.is_empty() {
            let ty = match expected {
                Some(Type::Map(k, v)) => Type::Map(k, v),
                _ => Type::Map(ElemType::Object, ElemType::Object),
            };
            return TypedExpr { kind: TypedExprKind::BuildMap(vec![]), ty, line };
        }
        let (k_exp, v_exp) = match expected {
            Some(Type::Map(k, v)) => (Some(k.to_type()), Some(v.to_type())),
            _ => (None, None),
        };
        let fk = self.analyze_expr_with_expected(&args[0], k_exp);
        let fv = self.analyze_expr_with_expected(&args[1], v_exp);
        let (mut keys, mut values) = (vec![fk], vec![fv]);
        for pair in args[2..].chunks(2) {
            keys.push(self.analyze_expr_with_expected(&pair[0], k_exp));
            values.push(self.analyze_expr_with_expected(&pair[1], v_exp));
        }
        let k_ty = k_exp.unwrap_or_else(|| self.common_elem_type(&keys));
        let v_ty = v_exp.unwrap_or_else(|| self.common_elem_type(&values));
        let mut typed_args = Vec::with_capacity(args.len());
        for ((tk, tv), pair) in keys.into_iter().zip(values).zip(args.chunks(2)) {
            typed_args.push(self.coerce_for_assignment(tk, k_ty, pair[0].span, "Map.of のキー"));
            typed_args.push(self.coerce_for_assignment(tv, v_ty, pair[1].span, "Map.of の値"));
        }
        let ty = match (type_to_elem_opt(k_ty), type_to_elem_opt(v_ty)) {
            (Some(ke), Some(ve)) => Type::Map(ke, ve),
            _ => Type::Error,
        };
        TypedExpr {
            kind: TypedExprKind::BuildMap(typed_args),
            ty,
            line,
        }
    }

    fn analyze_set_method(
        &mut self,
        receiver: TypedExpr,
        elem: ElemType,
        name: &str,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let typed_args = self.collection_args(receiver.ty, name, typed_args);
        let line = span.line;
        let elem_ty = elem.to_type();
        match name {
            "add" | "remove" | "contains" => {
                if typed_args.len() != 1 {
                    self.error(format!("Set.{} の引数は 1個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                let context = format!("Set.{} の引数", name);
                let val = if name == "add" {
                    self.coerce_element(arg, elem_ty, raw_args[0].span, &context)
                } else {
                    self.coerce_lookup_arg(arg, elem_ty, raw_args[0].span, &context)
                };
                let builtin = match name {
                    "add" => BuiltinId::SetAdd,
                    "remove" => BuiltinId::SetRemove,
                    _ => BuiltinId::SetContains,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver, val],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "size" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::SetSize,
                    args: vec![receiver],
                },
                ty: Type::Int,
                line,
            },
            "isEmpty" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::SetIsEmpty,
                    args: vec![receiver],
                },
                ty: Type::Boolean,
                line,
            },
            "clear" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::SetClear,
                    args: vec![receiver],
                },
                ty: Type::Void,
                line,
            },
            "iterator" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Set::iterator".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::Iterator),
                line,
            },
            "reversed" => TypedExpr {
                kind: TypedExprKind::CallNative { name: "Set::reversed".to_string(), args: vec![receiver] },
                ty: Type::Set(elem),
                line,
            },
            "getFirst" | "getLast" | "removeFirst" | "removeLast" => TypedExpr {
                kind: TypedExprKind::CallNative { name: format!("List::{name}"), args: vec![receiver] },
                ty: elem.to_type(),
                line,
            },
            "first" | "last" | "pollFirst" | "pollLast" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: format!("Set::{}", name),
                    args: vec![receiver],
                },
                ty: elem.to_type(),
                line,
            },
            "ceiling" | "floor" | "higher" | "lower" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Set::{}", name),
                        args: call_args,
                    },
                    ty: elem.to_type(),
                    line,
                }
            }
            "headSet" | "tailSet" | "subSet" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Set::{}", name),
                        args: call_args,
                    },
                    ty: Type::Set(elem),
                    line,
                }
            }
            "descendingSet" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Set::descendingSet".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Set(elem),
                line,
            },
            "descendingIterator" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Set::descendingIterator".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::Iterator),
                line,
            },
            "addAll" | "removeAll" | "retainAll" | "containsAll" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Set::{}", name),
                        args: call_args,
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            _ => {
                self.error(format!("Set 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    fn analyze_map_method(
        &mut self,
        receiver: TypedExpr,
        k: ElemType,
        v: ElemType,
        name: &str,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let typed_args = self.collection_args(receiver.ty, name, typed_args);
        let line = span.line;
        let k_ty = k.to_type();
        let v_ty = v.to_type();
        match name {
            // `removeEldestEntry` を上書きした匿名クラスを、パーサーが置き換えたもの
            "__removeEldestWhen" => {
                let entry = Type::MapEntry(k.to_simple(), v.to_simple());
                let entry = type_to_elem_opt(entry).unwrap_or(ElemType::Object);
                let rule = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Predicate(entry)));
                TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Map::removeEldestWhen".to_string(), args: vec![receiver, rule] },
                    ty: Type::Void,
                    line,
                }
            }
            "put" => {
                if typed_args.len() != 2 {
                    self.error("Map.put の引数は 2個（key, value）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: v_ty, line };
                }
                let mut it = typed_args.into_iter();
                let ka = self.coerce_element(it.next().unwrap(), k_ty, raw_args[0].span, "Map.put のキー");
                let va = self.coerce_element(it.next().unwrap(), v_ty, raw_args[1].span, "Map.put の値");
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::MapPut,
                        args: vec![receiver, ka, va],
                    },
                    ty: v_ty,
                    line,
                }
            }
            "get" | "remove" => {
                if typed_args.len() != 1 {
                    self.error(format!("Map.{} の引数は 1個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: v_ty, line };
                }
                let ka = self.coerce_lookup_arg(
                    typed_args.into_iter().next().unwrap(),
                    k_ty,
                    raw_args[0].span,
                    &format!("Map.{} のキー", name),
                );
                let builtin = if name == "get" { BuiltinId::MapGet } else { BuiltinId::MapRemove };
                let out_ty = if v == ElemType::Object { Type::Any } else { v_ty };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver, ka],
                    },
                    ty: out_ty,
                    line,
                }
            }
            "getOrDefault" => {
                if typed_args.len() != 2 {
                    self.error("Map.getOrDefault の引数は 2個（key, defaultValue）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: v_ty, line };
                }
                let mut it = typed_args.into_iter();
                let ka = self.coerce_lookup_arg(it.next().unwrap(), k_ty, raw_args[0].span, "Map.getOrDefault のキー");
                let da = self.coerce_element(it.next().unwrap(), v_ty, raw_args[1].span, "Map.getOrDefault のデフォルト値");
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::MapGetOrDefault,
                        args: vec![receiver, ka, da],
                    },
                    ty: v_ty,
                    line,
                }
            }
            "containsKey" => {
                if typed_args.len() != 1 {
                    self.error("Map.containsKey の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let ka = self.coerce_lookup_arg(
                    typed_args.into_iter().next().unwrap(),
                    k_ty,
                    raw_args[0].span,
                    "Map.containsKey のキー",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::MapContainsKey,
                        args: vec![receiver, ka],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "containsValue" => {
                if typed_args.len() != 1 {
                    self.error("Map.containsValue の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let va = self.coerce_lookup_arg(
                    typed_args.into_iter().next().unwrap(),
                    v_ty,
                    raw_args[0].span,
                    "Map.containsValue の値",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::MapContainsValue,
                        args: vec![receiver, va],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "size" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::MapSize,
                    args: vec![receiver],
                },
                ty: Type::Int,
                line,
            },
            "isEmpty" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::MapIsEmpty,
                    args: vec![receiver],
                },
                ty: Type::Boolean,
                line,
            },
            "clear" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::MapClear,
                    args: vec![receiver],
                },
                ty: Type::Void,
                line,
            },
            "keySet" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::MapKeySet,
                    args: vec![receiver],
                },
                ty: Type::Set(k),
                line,
            },
            "values" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::MapValues,
                    args: vec![receiver],
                },
                ty: Type::Collection(v),
                line,
            },
            "descendingMap" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Map::descendingMap".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Map(k, v),
                line,
            },
            "firstKey" | "lastKey" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: format!("Map::{}", name),
                    args: vec![receiver],
                },
                ty: k.to_type(),
                line,
            },
            "entrySet" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Map::entrySet".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Set(ElemType::MapEntry(k.to_simple(), v.to_simple())),
                line,
            },
            "putAll" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Map::putAll".to_string(),
                        args: call_args,
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "floorEntry" | "ceilingEntry" | "higherEntry" | "lowerEntry" if typed_args.len() == 1 => {
                let key = self.coerce_element(
                    typed_args.into_iter().next().unwrap(),
                    k_ty,
                    raw_args[0].span,
                    &format!("Map.{name} の引数"),
                );
                TypedExpr {
                    kind: TypedExprKind::CallNative { name: format!("Map::{name}"), args: vec![receiver, key] },
                    ty: Type::MapEntry(k.to_simple(), v.to_simple()),
                    line,
                }
            }
            "floorKey" | "ceilingKey" | "higherKey" | "lowerKey" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Map::{}", name),
                        args: call_args,
                    },
                    ty: k.to_type(),
                    line,
                }
            }
            "firstEntry" | "lastEntry" | "pollFirstEntry" | "pollLastEntry" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: format!("Map::{}", name),
                    args: vec![receiver],
                },
                ty: Type::MapEntry(k.to_simple(), v.to_simple()),
                line,
            },
            "putFirst" | "putLast" if typed_args.len() == 2 => {
                let mut call_args = vec![receiver];
                for (value, (raw, ty)) in typed_args.into_iter().zip(raw_args.iter().zip([k_ty, v_ty])) {
                    call_args.push(self.coerce_element(value, ty, raw.span, &format!("Map.{name} の引数")));
                }
                TypedExpr {
                    kind: TypedExprKind::CallNative { name: format!("Map::{name}"), args: call_args },
                    ty: v_ty,
                    line,
                }
            }
            "reversed" => TypedExpr {
                kind: TypedExprKind::CallNative { name: "Map::reversed".to_string(), args: vec![receiver] },
                ty: Type::Map(k, v),
                line,
            },
            "navigableKeySet" => TypedExpr {
                kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::MapKeySet, args: vec![receiver] },
                ty: Type::Set(k),
                line,
            },
            "descendingKeySet" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Map::descendingKeySet".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Set(k),
                line,
            },
            "headMap" | "tailMap" | "subMap" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Map::{}", name),
                        args: call_args,
                    },
                    ty: Type::Map(k, v),
                    line,
                }
            }
            "putIfAbsent" | "replace" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Map::{}", name),
                        args: call_args,
                    },
                    ty: v.to_type(),
                    line,
                }
            }
            _ => {
                self.error(format!("Map 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    fn analyze_list_method(
        &mut self,
        receiver: TypedExpr,
        elem: ElemType,
        name: &str,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let typed_args = self.collection_args(receiver.ty, name, typed_args);
        let line = span.line;
        let elem_ty = elem.to_type();
        match name {
            "add" => match typed_args.len() {
                1 => {
                    let val = self.coerce_element(
                        typed_args.into_iter().next().unwrap(),
                        elem_ty,
                        raw_args[0].span,
                        "List.add の引数",
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::ListAdd,
                            args: vec![receiver, val],
                        },
                        ty: Type::Boolean,
                        line,
                    }
                }
                2 => {
                    let mut it = typed_args.into_iter();
                    let idx = self.coerce_to_primitive(
                        it.next().unwrap(),
                        Type::Int,
                        raw_args[0].span,
                        "List.add のインデックス",
                    );
                    let val = self.coerce_element(
                        it.next().unwrap(),
                        elem_ty,
                        raw_args[1].span,
                        "List.add の要素",
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::ListAddAt,
                            args: vec![receiver, idx, val],
                        },
                        ty: Type::Void,
                        line,
                    }
                }
                _ => {
                    self.error("List.add の引数は 1個または 2個である必要があります", span);
                    TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
                }
            },
            "get" => {
                if typed_args.len() != 1 {
                    self.error("List.get の引数は 1個（int）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: elem_ty, line };
                }
                let idx = self.coerce_to_primitive(
                    typed_args.into_iter().next().unwrap(),
                    Type::Int,
                    raw_args[0].span,
                    "List.get の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListGet,
                        args: vec![receiver, idx],
                    },
                    ty: elem_ty,
                    line,
                }
            }
            "set" => {
                if typed_args.len() != 2 {
                    self.error("List.set の引数は 2個（index, value）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: elem_ty, line };
                }
                let mut it = typed_args.into_iter();
                let idx = self.coerce_to_primitive(
                    it.next().unwrap(),
                    Type::Int,
                    raw_args[0].span,
                    "List.set のインデックス",
                );
                let val = self.coerce_element(
                    it.next().unwrap(),
                    elem_ty,
                    raw_args[1].span,
                    "List.set の値",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListSet,
                        args: vec![receiver, idx, val],
                    },
                    ty: elem_ty,
                    line,
                }
            }
            "remove" | "element" if typed_args.is_empty() => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: if name == "remove" { "List::removeFirst" } else { "List::getFirst" }.to_string(),
                    args: vec![receiver],
                },
                ty: elem_ty,
                line,
            },
            "remove" => {
                if typed_args.len() != 1 {
                    self.error("List.remove の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: elem_ty, line };
                }
                let mut arg = typed_args.into_iter().next().unwrap();
                // `char` は、`int` に広げて番号として使う
                if arg.ty == Type::Char && !self.is_wrapper_object(&arg, &raw_args[0]) {
                    arg = TypedExpr { line: arg.line, ty: Type::Int, kind: TypedExprKind::CharToInt(Box::new(arg)) };
                }
                if arg.ty == Type::Int && !self.is_wrapper_object(&arg, &raw_args[0]) {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::ListRemove,
                            args: vec![receiver, arg],
                        },
                        ty: elem_ty,
                        line,
                    }
                } else {
                    let coerced = self.coerce_lookup_arg(
                        arg,
                        elem_ty,
                        raw_args[0].span,
                        "List.remove の引数",
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::ListRemoveValue,
                            args: vec![receiver, coerced],
                        },
                        ty: Type::Boolean,
                        line,
                    }
                }
            }
            "empty" if typed_args.is_empty() => TypedExpr {
                kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::ListIsEmpty, args: vec![receiver] },
                ty: Type::Boolean,
                line,
            },
            "search" if typed_args.len() == 1 => {
                let arg = typed_args.into_iter().next().unwrap();
                let value = self.coerce_lookup_arg(arg, elem_ty, raw_args[0].span, "Stack.search の引数");
                TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Stack::search".to_string(), args: vec![receiver, value] },
                    ty: Type::Int,
                    line,
                }
            }
            "size" => {
                if !typed_args.is_empty() {
                    self.error("List.size() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListSize,
                        args: vec![receiver],
                    },
                    ty: Type::Int,
                    line,
                }
            }
            "isEmpty" => {
                if !typed_args.is_empty() {
                    self.error("List.isEmpty() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListIsEmpty,
                        args: vec![receiver],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "contains" => {
                if typed_args.len() != 1 {
                    self.error("List.contains の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let val = self.coerce_lookup_arg(
                    typed_args.into_iter().next().unwrap(),
                    elem_ty,
                    raw_args[0].span,
                    "List.contains の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListContains,
                        args: vec![receiver, val],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "clear" => {
                if !typed_args.is_empty() {
                    self.error("List.clear() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListClear,
                        args: vec![receiver],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "offer" | "addLast" => {
                let mut call_args = vec![receiver];
                for (a, raw) in typed_args.into_iter().zip(raw_args) {
                    call_args.push(self.coerce_element(a, elem_ty, raw.span, &format!("{name} の引数")));
                }
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("List::{}", name),
                        args: call_args,
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "addFirst" | "push" => {
                let mut call_args = vec![receiver];
                for (a, raw) in typed_args.into_iter().zip(raw_args) {
                    call_args.push(self.coerce_element(a, elem_ty, raw.span, &format!("{name} の引数")));
                }
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("List::{}", name),
                        args: call_args,
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "offerFirst" | "offerLast" => {
                let mut call_args = vec![receiver];
                for (a, raw) in typed_args.into_iter().zip(raw_args) {
                    call_args.push(self.coerce_element(a, elem_ty, raw.span, &format!("{name} の引数")));
                }
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("List::{}", name),
                        args: call_args,
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "descendingIterator" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "List::descendingIterator".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::Iterator),
                line,
            },
            "poll" | "pollFirst" | "pollLast" | "peek" | "peekFirst" | "peekLast"
            | "removeFirst" | "removeLast" | "pop" | "getFirst" | "getLast" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: format!("List::{}", name),
                    args: vec![receiver],
                },
                ty: elem_ty,
                line,
            },
            "iterator" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "List::iterator".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::Iterator),
                line,
            },
            "listIterator" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "List::listIterator".to_string(),
                        args: call_args,
                    },
                    ty: Type::Builtin(BuiltinClass::Iterator),
                    line,
                }
            }
            "addAll" | "removeAll" | "retainAll" | "containsAll" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("List::{}", name),
                        args: call_args,
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "indexOf" | "lastIndexOf" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("List::{}", name),
                        args: call_args,
                    },
                    ty: Type::Int,
                    line,
                }
            }
            "subList" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "List::subList".to_string(),
                        args: call_args,
                    },
                    ty: Type::List(elem),
                    line,
                }
            }
            "reversed" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "List::reversed".to_string(),
                    args: vec![receiver],
                },
                ty: Type::List(elem),
                line,
            },
            "ensureCapacity" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "List::ensureCapacity".to_string(),
                    args: std::iter::once(receiver).chain(typed_args).collect(),
                },
                ty: Type::Void,
                line,
            },
            _ => {
                self.error(format!("List 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    fn analyze_list_functional_method(
        &mut self,
        receiver: TypedExpr,
        elem: ElemType,
        name: &str,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        match name {
            "stream" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::StreamFromCollection,
                    args: vec![receiver],
                },
                ty: Type::Stream(elem),
                line,
            },
            "forEach" => {
                if raw_args.len() != 1 {
                    self.error("List.forEach の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let cons = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Consumer(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListForEach,
                        args: vec![receiver, cons],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "removeIf" => {
                if raw_args.len() != 1 {
                    self.error("List.removeIf の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let pred = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Predicate(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListRemoveIf,
                        args: vec![receiver, pred],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "replaceAll" => {
                if raw_args.len() != 1 {
                    self.error("List.replaceAll の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let op = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Function(elem, elem)));
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "List::replaceAll".to_string(),
                        args: vec![receiver, op],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "sort" => {
                if raw_args.len() != 1 {
                    self.error("List.sort の引数は 1個（Comparator）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let comp = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Comparator(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ListSortBy,
                        args: vec![receiver, comp],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            _ => unreachable!(),
        }
    }

    fn analyze_stream_method(
        &mut self,
        receiver: TypedExpr,
        elem: ElemType,
        name: &str,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let elem_ty = elem.to_type();
        let mut receiver = receiver;
        if let TypedExprKind::LocalGet(slot) = receiver.kind {
            if !matches!(name, "close" | "onClose" | "parallel" | "sequential" | "unordered" | "isParallel") {
                receiver.kind = TypedExprKind::TakeStream(slot);
            }
        }
        self.next_lambda_takes_primitive =
            name != "collect" && raw_args.first().is_some_and(closures::is_lambda_like) && is_primitive_stream(&receiver);
        match name {
            "filter" => {
                if raw_args.len() != 1 {
                    self.error("Stream.filter の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(elem), line };
                }
                let pred = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Predicate(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFilter,
                        args: vec![receiver, pred],
                    },
                    ty: Type::Stream(elem),
                    line,
                }
            }
            "map" => {
                if raw_args.len() != 1 {
                    self.error("Stream.map の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(ElemType::Object), line };
                }
                // `IntStream` の `map` は、`int` を返す
                let result = if is_primitive_stream(&receiver) { elem } else { ElemType::Object };
                let mapper = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Function(elem, result)));
                let out_elem = match mapper.ty {
                    Type::Function(_, r) => r,
                    _ => ElemType::Object,
                };
                if is_primitive_stream(&receiver) {
                    // IntStream などの map は、結果も同じ数値型の Stream になる
                    let native = match elem {
                        ElemType::Long => "Stream::mapToLong",
                        ElemType::Double => "Stream::mapToDouble",
                        _ => "Stream::mapToInt",
                    };
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: native.to_string(),
                            args: vec![receiver, mapper],
                        },
                        ty: Type::Stream(elem),
                        line,
                    };
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamMap,
                        args: vec![receiver, mapper],
                    },
                    ty: Type::Stream(out_elem),
                    line,
                }
            }
            "asLongStream" | "asDoubleStream" if raw_args.is_empty() => {
                let value = "__value".to_string();
                let identity = Expr {
                    kind: ExprKind::Lambda {
                        is_class: false,
                        params: vec![value.clone()],
                        param_types: vec![None],
                        body: LambdaBody::Expr(Box::new(Expr { kind: ExprKind::Ident(value), span })),
                    },
                    span,
                };
                let map = if name == "asLongStream" { "mapToLong" } else { "mapToDouble" };
                self.analyze_stream_method(receiver, elem, map, &[identity], span)
            }
            "mapToLong" if raw_args.len() == 1 => {
                let mapper =
                    self.analyze_expr_with_expected(&raw_args[0], Some(Type::Function(elem, ElemType::Long)));
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Stream::mapToLong".to_string(),
                        args: vec![receiver, mapper],
                    },
                    ty: Type::Stream(ElemType::Long),
                    line,
                }
            }
            "mapToInt" => {
                if raw_args.len() != 1 {
                    self.error("Stream.mapToInt の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(ElemType::Int), line };
                }
                let mapper = self.analyze_expr_with_expected(
                    &raw_args[0],
                    Some(Type::Function(elem, ElemType::Int)),
                );
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Stream::mapToInt".to_string(),
                        args: vec![receiver, mapper],
                    },
                    ty: Type::Stream(ElemType::Int),
                    line,
                }
            }
            "flatMapToInt" | "flatMapToLong" | "flatMapToDouble" if raw_args.len() == 1 => {
                let flat = self.analyze_stream_method(receiver, elem, "flatMap", raw_args, span);
                let out = match name {
                    "flatMapToInt" => ElemType::Int,
                    "flatMapToLong" => ElemType::Long,
                    _ => ElemType::Double,
                };
                if let Some(Type::String | Type::Int | Type::List(_) | Type::Array(..)) =
                    self.lambda_functions.last().map(|f| f.return_type)
                {
                    self.error(format!("Stream.{name} のラムダ式は Stream を返す必要があります"), span);
                }
                if let Type::Stream(e) = flat.ty {
                    if e != out && e != ElemType::Object {
                        let shown = self.format_type(e.to_type());
                        self.error(format!("Stream.{name} のラムダ式が返す Stream の要素の型が違います（{shown} 型です）"), span);
                    }
                }
                TypedExpr { ty: Type::Stream(out), ..flat }
            }
            "flatMap" => {
                if raw_args.len() != 1 {
                    self.error("Stream.flatMap の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(ElemType::Object), line };
                }
                let mapper = self.analyze_expr_with_expected(
                    &raw_args[0],
                    Some(Type::Function(elem, ElemType::Object)),
                );
                let out_elem = match self.lambda_functions.last().map(|f| f.return_type) {
                    Some(Type::Stream(r)) => r,
                    _ => ElemType::Object,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamFlatMap,
                        args: vec![receiver, mapper],
                    },
                    ty: Type::Stream(out_elem),
                    line,
                }
            }
            "distinct" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::StreamDistinct,
                    args: vec![receiver],
                },
                ty: Type::Stream(elem),
                line,
            },
            "sorted" => {
                if raw_args.is_empty() {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StreamSorted,
                            args: vec![receiver],
                        },
                        ty: Type::Stream(elem),
                        line,
                    }
                } else {
                    let comp = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Comparator(elem)));
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StreamSortedBy,
                            args: vec![receiver, comp],
                        },
                        ty: Type::Stream(elem),
                        line,
                    }
                }
            }
            "limit" | "skip" => {
                if raw_args.len() != 1 {
                    self.error(format!("Stream.{} の引数は 1個（int）である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(elem), line };
                }
                let n = self.analyze_expr(&raw_args[0]);
                let n = self.coerce_to_primitive(n, Type::Int, raw_args[0].span, &format!("Stream.{} の引数", name));
                let builtin = if name == "limit" { BuiltinId::StreamLimit } else { BuiltinId::StreamSkip };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver, n],
                    },
                    ty: Type::Stream(elem),
                    line,
                }
            }
            "peek" => {
                if raw_args.len() != 1 {
                    self.error("Stream.peek の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Stream(elem), line };
                }
                let cons = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Consumer(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamPeek,
                        args: vec![receiver, cons],
                    },
                    ty: Type::Stream(elem),
                    line,
                }
            }
            "toList" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::StreamToUnmodifiableList,
                    args: vec![receiver],
                },
                ty: Type::List(elem),
                line,
            },
            "collect" if raw_args.len() == 3 => {
                let supplier = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Supplier(ElemType::Object)));
                let result = match supplier.ty {
                    Type::Supplier(result) => result,
                    _ => ElemType::Object,
                };
                // `collect(ArrayList::new, ArrayList::add, ArrayList::addAll)`
                let is_plain = matches!(raw_args[1].kind, ExprKind::MethodRef { .. });
                let result = match result.to_type() {
                    Type::List(ElemType::Object) if is_plain => type_to_elem_opt(Type::List(elem)).unwrap_or(result),
                    Type::Set(ElemType::Object) if is_plain => type_to_elem_opt(Type::Set(elem)).unwrap_or(result),
                    _ => result,
                };
                let step = Type::BiConsumer(result, elem);
                let accumulator = self.analyze_expr_with_expected(&raw_args[1], Some(step));
                let accumulator = self.coerce_for_assignment(accumulator, step, raw_args[1].span, "Stream.collect の引数");
                let merge = Type::BiConsumer(result, result);
                let combiner = self.analyze_expr_with_expected(&raw_args[2], Some(merge));
                let combiner = self.coerce_for_assignment(combiner, merge, raw_args[2].span, "Stream.collect の引数");
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Collectors::into".to_string(),
                        args: vec![receiver, supplier, accumulator, combiner],
                    },
                    ty: result.to_type(),
                    line,
                }
            }
            "collect" => {
                if let Some(Expr {
                    kind: ExprKind::MethodCall {
                        target: Some(col_target),
                        name: col_name,
                        args: col_args,
                    },
                    ..
                }) = raw_args.first()
                {
                    let is_collectors = match &col_target.kind {
                        ExprKind::Ident(q) => q == "Collectors",
                        ExprKind::FieldAccess { name, .. } => name == "Collectors",
                        _ => false,
                    };
                    if is_collectors {
                        match col_name.as_str() {
                            "toList" => {
                                return TypedExpr {
                                    kind: TypedExprKind::CallBuiltin {
                                        builtin: BuiltinId::StreamToList,
                                        args: vec![receiver],
                                    },
                                    ty: Type::List(elem),
                                    line,
                                };
                            }
                            "toUnmodifiableList" => {
                                return TypedExpr {
                                    kind: TypedExprKind::CallBuiltin {
                                        builtin: BuiltinId::StreamToUnmodifiableList,
                                        args: vec![receiver],
                                    },
                                    ty: Type::List(elem),
                                    line,
                                };
                            }
                            "toSet" | "toUnmodifiableSet" => {
                                return TypedExpr {
                                    kind: TypedExprKind::CallBuiltin {
                                        builtin: BuiltinId::StreamToSet,
                                        args: vec![receiver],
                                    },
                                    ty: Type::Set(elem),
                                    line,
                                };
                            }
                            "joining" => {
                                if col_args.len() == 3 {
                                    let d = self.analyze_expr(&col_args[0]);
                                    let p = self.analyze_expr(&col_args[1]);
                                    let s = self.analyze_expr(&col_args[2]);
                                    return TypedExpr {
                                        kind: TypedExprKind::CallNative {
                                            name: "Collectors::joining3".to_string(),
                                            args: vec![receiver, d, p, s],
                                        },
                                        ty: Type::String,
                                        line,
                                    };
                                }
                                let delim = if let Some(d) = col_args.first() {
                                    let td = self.analyze_expr(d);
                                    self.coerce_for_assignment(td, Type::String, d.span, "Collectors.joining の区切り文字")
                                } else {
                                    TypedExpr {
                                        kind: TypedExprKind::StringLit(String::new()),
                                        ty: Type::String,
                                        line,
                                    }
                                };
                                return TypedExpr {
                                    kind: TypedExprKind::CallBuiltin {
                                        builtin: BuiltinId::StreamJoining,
                                        args: vec![receiver, delim],
                                    },
                                    ty: Type::String,
                                    line,
                                };
                            }
                            "counting" => {
                                let count = TypedExpr {
                                    kind: TypedExprKind::CallBuiltin {
                                        builtin: BuiltinId::StreamCount,
                                        args: vec![receiver],
                                    },
                                    ty: Type::Int,
                                    line,
                                };
                                return convert_numeric(count, Type::Long);
                            }
                            "summingInt" if col_args.len() == 1 => {
                                let func = self.analyze_expr_with_expected(&col_args[0], Some(Type::Function(elem, ElemType::Int)));
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "Collectors::summingInt".to_string(),
                                        args: vec![receiver, func],
                                    },
                                    ty: Type::Int,
                                    line,
                                };
                            }
                            "summingDouble" if col_args.len() == 1 => {
                                let func = self.analyze_expr_with_expected(&col_args[0], Some(Type::Function(elem, ElemType::Double)));
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "Collectors::summingDouble".to_string(),
                                        args: vec![receiver, func],
                                    },
                                    ty: Type::Double,
                                    line,
                                };
                            }
                            "averagingInt" | "averagingLong" | "averagingDouble" if col_args.len() == 1 => {
                                let out_e = match col_name.as_str() {
                                    "averagingInt" => ElemType::Int,
                                    "averagingLong" => ElemType::Long,
                                    _ => ElemType::Double,
                                };
                                let func = self.analyze_expr_with_expected(&col_args[0], Some(Type::Function(elem, out_e)));
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "Collectors::averaging".to_string(),
                                        args: vec![receiver, func],
                                    },
                                    ty: Type::Double,
                                    line,
                                };
                            }
                            "groupingBy" if !col_args.is_empty() => {
                                let classifier = self.analyze_expr_with_expected(
                                    &col_args[0],
                                    Some(Type::Function(elem, ElemType::Object)),
                                );
                                let key_elem = match classifier.ty {
                                    Type::Function(_, r) => r,
                                    _ => ElemType::Object,
                                };
                                let supplier = if col_args.len() == 3 {
                                    self.analyze_expr_with_expected(
                                        &col_args[1],
                                        Some(Type::Supplier(ElemType::Object)),
                                    )
                                } else {
                                    TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Null, line }
                                };
                                let mut cargs = vec![receiver, classifier, supplier];
                                let mut value = Type::List(elem);
                                if let Some(d) = col_args.get(1..).and_then(|r| r.last()) {
                                    let (f, ty) = self.analyze_downstream(d, elem);
                                    value = ty;
                                    cargs.push(f);
                                }
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "Collectors::groupingBy".to_string(),
                                        args: cargs,
                                    },
                                    ty: Type::Map(key_elem, type_to_elem_opt(value).unwrap_or(ElemType::Object)),
                                    line,
                                };
                            }
                            "partitioningBy" if matches!(col_args.len(), 1 | 2) => {
                                let pred = self.analyze_expr_with_expected(&col_args[0], Some(Type::Predicate(elem)));
                                let mut cargs = vec![receiver, pred];
                                let mut value = Type::List(elem);
                                if let Some(d) = col_args.get(1) {
                                    let (f, ty) = self.analyze_downstream(d, elem);
                                    value = ty;
                                    cargs.push(f);
                                }
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "Collectors::partitioningBy".to_string(),
                                        args: cargs,
                                    },
                                    ty: Type::Map(
                                        ElemType::Boolean,
                                        type_to_elem_opt(value).unwrap_or(ElemType::Object),
                                    ),
                                    line,
                                };
                            }
                            // `mapping(f, 下流)` は、`map(f)` してから下流で集めるのと同じ
                            "mapping" | "filtering" | "flatMapping" if col_args.len() == 2 => {
                                let op = match col_name.as_str() {
                                    "mapping" => "map",
                                    "filtering" => "filter",
                                    _ => "flatMap",
                                };
                                let mapped = self.analyze_stream_method(receiver, elem, op, &col_args[..1], span);
                                let Type::Stream(e) = mapped.ty else { return mapped };
                                return self.analyze_stream_method(mapped, e, "collect", &col_args[1..], span);
                            }
                            "toCollection" if col_args.len() == 1 => {
                                return self.analyze_to_collection(receiver, elem, &col_args[0], span);
                            }
                            // 数値の Stream に変えてから集めるのと同じもの
                            "summarizingInt" | "summarizingLong" | "summarizingDouble" | "summingLong"
                                if col_args.len() == 1 =>
                            {
                                let op = match col_name.as_str() {
                                    "summarizingInt" => "mapToInt",
                                    "summarizingDouble" => "mapToDouble",
                                    _ => "mapToLong",
                                };
                                let mapped = self.analyze_stream_method(receiver, elem, op, col_args, span);
                                self.check_lambda_args(op, &mapped);
                                let Type::Stream(e) = mapped.ty else { return mapped };
                                let last = if col_name == "summingLong" { "sum" } else { "summaryStatistics" };
                                return self.analyze_stream_method(mapped, e, last, &[], span);
                            }
                            "reducing" if matches!(col_args.len(), 1 | 2) => {
                                return self.analyze_stream_method(receiver, elem, "reduce", col_args, span);
                            }
                            "reducing" if col_args.len() == 3 => {
                                let mapped = self.analyze_stream_method(receiver, elem, "map", &col_args[1..2], span);
                                let Type::Stream(e) = mapped.ty else { return mapped };
                                let rest = [col_args[0].clone(), col_args[2].clone()];
                                return self.analyze_stream_method(mapped, e, "reduce", &rest, span);
                            }
                            "collectingAndThen" if col_args.len() == 2 => {
                                let collected = self.analyze_stream_method(receiver, elem, "collect", &col_args[..1], span);
                                let from = type_to_elem_opt(collected.ty).unwrap_or(ElemType::Object);
                                let finish = self.analyze_expr_with_expected(
                                    &col_args[1],
                                    Some(Type::Function(from, ElemType::Object)),
                                );
                                return finish_collecting("Collectors::finish", vec![collected, finish], line);
                            }
                            "teeing" if col_args.len() == 3 => {
                                let (first, a) = self.analyze_downstream(&col_args[0], elem);
                                let (second, b) = self.analyze_downstream(&col_args[1], elem);
                                let part = |t| type_to_elem_opt(t).unwrap_or(ElemType::Object);
                                let merge = self.analyze_expr_with_expected(
                                    &col_args[2],
                                    Some(Type::BiFunction(part(a), part(b), ElemType::Object)),
                                );
                                return finish_collecting("Collectors::teeing", vec![receiver, first, second, merge], line);
                            }
                            "minBy" | "maxBy" if col_args.len() == 1 => {
                                let op = if col_name == "minBy" { "min" } else { "max" };
                                return self.analyze_stream_method(receiver, elem, op, col_args, span);
                            }
                            "toMap" if col_args.len() >= 2 => {
                                let key_fn = self.analyze_expr_with_expected(
                                    &col_args[0],
                                    Some(Type::Function(elem, ElemType::Object)),
                                );
                                let val_fn = self.analyze_expr_with_expected(
                                    &col_args[1],
                                    Some(Type::Function(elem, ElemType::Object)),
                                );
                                let k_elem = match key_fn.ty {
                                    Type::Function(_, r) => r,
                                    _ => ElemType::Object,
                                };
                                let v_elem = match val_fn.ty {
                                    Type::Function(_, r) => r,
                                    _ => ElemType::Object,
                                };
                                let mut cargs = vec![receiver, key_fn, val_fn];
                                if col_args.len() >= 3 {
                                    let merge_fn = self.analyze_expr_with_expected(
                                        &col_args[2],
                                        Some(Type::BiFunction(v_elem, v_elem, v_elem)),
                                    );
                                    cargs.push(merge_fn);
                                }
                                if let Some(sup) = col_args.get(3) {
                                    cargs.push(self.analyze_expr_with_expected(sup, Some(Type::Supplier(ElemType::Object))));
                                }
                                return TypedExpr {
                                    kind: TypedExprKind::CallNative {
                                        name: "Collectors::toMap".to_string(),
                                        args: cargs,
                                    },
                                    ty: Type::Map(k_elem, v_elem),
                                    line,
                                };
                            }
                            _ => {}
                        }
                    }
                }
                self.error(
                    "未対応の Collector です。Stream.collect には Collectors.toList() や Collectors.groupingBy(...) などを渡してください",
                    span,
                );
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
            "forEach" => {
                if raw_args.len() != 1 {
                    self.error("Stream.forEach の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let cons = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Consumer(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamForEach,
                        args: vec![receiver, cons],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "count" => {
                let count = TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamCount,
                        args: vec![receiver],
                    },
                    ty: Type::Int,
                    line,
                };
                convert_numeric(count, Type::Long)
            }
            "reduce" => match raw_args.len() {
                1 => {
                    let acc = self.analyze_expr_with_expected(
                        &raw_args[0],
                        Some(Type::BiFunction(elem, elem, elem)),
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StreamReduceOptional,
                            args: vec![receiver, acc],
                        },
                        ty: Type::Optional(elem),
                        line,
                    }
                }
                // 途中の結果の型が、要素の型と違うもの。1つずつ順番に処理するので、`combiner` は呼ばれない
                3 => {
                    let identity = self.analyze_expr(&raw_args[0]);
                    let result = type_to_elem_opt(identity.ty).unwrap_or(ElemType::Object);
                    let step = Type::BiFunction(result, elem, result);
                    let accumulator = self.analyze_expr_with_expected(&raw_args[1], Some(step));
                    let accumulator = self.coerce_for_assignment(accumulator, step, raw_args[1].span, "Stream.reduce の引数");
                    let merge = Type::BiFunction(result, result, result);
                    let combiner = self.analyze_expr_with_expected(&raw_args[2], Some(merge));
                    self.coerce_for_assignment(combiner, merge, raw_args[2].span, "Stream.reduce の引数");
                    TypedExpr {
                        ty: identity.ty,
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StreamReduceWithIdentity,
                            args: vec![receiver, identity, accumulator],
                        },
                        line,
                    }
                }
                2 => {
                    let id_expr = self.analyze_expr_with_expected(&raw_args[0], Some(elem_ty));
                    let id_expr = self.coerce_for_assignment(id_expr, elem_ty, raw_args[0].span, "Stream.reduce の初期値");
                    let acc = self.analyze_expr_with_expected(
                        &raw_args[1],
                        Some(Type::BiFunction(elem, elem, elem)),
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StreamReduceWithIdentity,
                            args: vec![receiver, id_expr, acc],
                        },
                        ty: elem_ty,
                        line,
                    }
                }
                _ => {
                    self.error("Stream.reduce の引数は 1〜3個である必要があります", span);
                    TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
                }
            },
            "findFirst" if is_primitive_stream(&receiver) => to_primitive_optional(TypedExpr {
                kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::StreamFindFirst, args: vec![receiver] },
                ty: Type::Optional(elem),
                line,
            }),
            "findFirst" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::StreamFindFirst,
                    args: vec![receiver],
                },
                ty: Type::Optional(elem),
                line,
            },
            "anyMatch" | "allMatch" | "noneMatch" => {
                if raw_args.len() != 1 {
                    self.error(format!("Stream.{} の引数は 1個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let pred = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Predicate(elem)));
                let builtin = match name {
                    "anyMatch" => BuiltinId::StreamAnyMatch,
                    "allMatch" => BuiltinId::StreamAllMatch,
                    _ => BuiltinId::StreamNoneMatch,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver, pred],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "sum" if matches!(elem, ElemType::Double | ElemType::Long) => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: if elem == ElemType::Double {
                        "Stream::sumDouble".to_string()
                    } else {
                        "Stream::sumLong".to_string()
                    },
                    args: vec![receiver],
                },
                ty: elem_ty,
                line,
            },
            "sum" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::StreamSum,
                    args: vec![receiver],
                },
                ty: Type::Int,
                line,
            },
            "average" => {
                let average = TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamAverage,
                        args: vec![receiver],
                    },
                    ty: Type::Optional(ElemType::Double),
                    line,
                };
                to_primitive_optional(average)
            }
            "min" | "max" => {
                if raw_args.is_empty() {
                    let builtin = if name == "min" { BuiltinId::StreamMin } else { BuiltinId::StreamMax };
                    to_primitive_optional(TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin,
                            args: vec![receiver],
                        },
                        ty: Type::Optional(elem),
                        line,
                    })
                } else {
                    let comp = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Comparator(elem)));
                    let builtin = if name == "min" { BuiltinId::StreamMinBy } else { BuiltinId::StreamMaxBy };
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin,
                            args: vec![receiver, comp],
                        },
                        ty: Type::Optional(elem),
                        line,
                    }
                }
            }
            "boxed" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Stream::boxed".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Stream(elem),
                line,
            },
            "findAny" if is_primitive_stream(&receiver) => to_primitive_optional(TypedExpr {
                kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::StreamFindFirst, args: vec![receiver] },
                ty: Type::Optional(elem),
                line,
            }),
            "findAny" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::StreamFindFirst,
                    args: vec![receiver],
                },
                ty: Type::Optional(elem),
                line,
            },
            "takeWhile" | "dropWhile" if raw_args.len() == 1 => {
                let pred = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Predicate(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Stream::{}", name),
                        args: vec![receiver, pred],
                    },
                    ty: Type::Stream(elem),
                    line,
                }
            }
            "mapToDouble" if raw_args.len() == 1 => {
                let func = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Function(elem, ElemType::Double)));
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Stream::mapToDouble".to_string(),
                        args: vec![receiver, func],
                    },
                    ty: Type::Stream(ElemType::Double),
                    line,
                }
            }
            "mapToObj" if raw_args.len() == 1 => {
                let func = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Function(elem, ElemType::Object)));
                let out_elem = match func.ty {
                    Type::Function(_, r) => r,
                    _ => ElemType::Object,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StreamMap,
                        args: vec![receiver, func],
                    },
                    ty: Type::Stream(out_elem),
                    line,
                }
            }
            "summaryStatistics" if elem == ElemType::Double => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "DoubleStream::summaryStatistics".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::DoubleSummaryStatistics),
                line,
            },
            "summaryStatistics" if elem == ElemType::Long => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "LongStream::summaryStatistics".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::LongSummaryStatistics),
                line,
            },
            "summaryStatistics" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Stream::summaryStatistics".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Builtin(BuiltinClass::IntSummaryStatistics),
                line,
            },
            "toArray" => self.analyze_to_array(receiver, elem, raw_args, span),
            _ => {
                self.error(format!("Stream 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    /// `collect(Collectors.toCollection(TreeSet::new))`
    fn analyze_to_collection(&mut self, stream: TypedExpr, elem: ElemType, supplier: &Expr, span: Span) -> TypedExpr {
        // `() -> new TreeSet<>(比較)` のラムダ式の引数にも、要素の型を伝える
        let makes_set = matches!(&supplier.kind, ExprKind::Lambda { body: LambdaBody::Expr(e), .. }
            if matches!(e.kind, ExprKind::NewSet { .. }));
        let expected = if makes_set { ElemType::Set(elem.to_simple()) } else { ElemType::Object };
        let func = self.analyze_expr_with_expected(supplier, Some(Type::Supplier(expected)));
        let made = match func.ty {
            Type::Supplier(r) => r.to_type(),
            _ => Type::Error,
        };
        let ty = match made {
            Type::Set(_) => Type::Set(elem),
            Type::List(_) => Type::List(elem),
            Type::Builtin(BuiltinClass::PriorityQueue) | Type::Error => made,
            _ => {
                self.error("Collectors.toCollection には 'TreeSet::new' のような、コレクションを作る関数を渡してください", supplier.span);
                Type::Error
            }
        };
        TypedExpr {
            kind: TypedExprKind::CallNative { name: "Collectors::toCollection".to_string(), args: vec![stream, func] },
            ty,
            line: span.line,
        }
    }

    fn analyze_optional_static(
        &mut self,
        name: &str,
        args: &[Expr],
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let exp_elem = match expected {
            Some(Type::Optional(e)) => Some(e),
            _ => None,
        };
        match name {
            "empty" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptEmpty,
                    args: vec![],
                },
                ty: Type::Optional(exp_elem.unwrap_or(ElemType::Object)),
                line,
            },
            "of" | "ofNullable" => {
                if args.len() != 1 {
                    self.error(format!("Optional.{} の引数は 1個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Optional(ElemType::Object), line };
                }
                let te = self.analyze_expr_with_expected(&args[0], exp_elem.map(|e| e.to_type()));
                let te = match exp_elem {
                    Some(e) if e != ElemType::Object && is_plain_value(te.ty) => {
                        self.coerce_element(te, e.to_type(), args[0].span, &format!("Optional.{name} の引数"))
                    }
                    _ => te,
                };
                let elem = exp_elem
                    .or_else(|| type_to_elem_opt(te.ty))
                    .unwrap_or(ElemType::Object);
                let builtin = if name == "of" { BuiltinId::OptOf } else { BuiltinId::OptOfNullable };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![te],
                    },
                    ty: Type::Optional(elem),
                    line,
                }
            }
            _ => {
                self.error(format!("Optional にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    fn analyze_optional_method(
        &mut self,
        receiver: TypedExpr,
        elem: ElemType,
        name: &str,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let elem_ty = elem.to_type();
        match name {
            "isPresent" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptIsPresent,
                    args: vec![receiver],
                },
                ty: Type::Boolean,
                line,
            },
            "isEmpty" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptIsEmpty,
                    args: vec![receiver],
                },
                ty: Type::Boolean,
                line,
            },
            "get" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptGet,
                    args: vec![receiver],
                },
                ty: elem_ty,
                line,
            },
            "getAsInt" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptGet,
                    args: vec![receiver],
                },
                ty: Type::Int,
                line,
            },
            "getAsDouble" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptGet,
                    args: vec![receiver],
                },
                ty: Type::Double,
                line,
            },
            "getAsLong" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::OptGet,
                    args: vec![receiver],
                },
                ty: Type::Long,
                line,
            },
            "orElse" => {
                if raw_args.len() != 1 {
                    self.error("Optional.orElse の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: elem_ty, line };
                }
                let def = self.analyze_expr_with_expected(&raw_args[0], Some(elem_ty));
                let def = self.coerce_element(def, elem_ty, raw_args[0].span, "Optional.orElse の引数");
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptOrElse,
                        args: vec![receiver, def],
                    },
                    ty: elem_ty,
                    line,
                }
            }
            "orElseGet" => {
                if raw_args.len() != 1 {
                    self.error("Optional.orElseGet の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: elem_ty, line };
                }
                let sup = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Supplier(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptOrElseGet,
                        args: vec![receiver, sup],
                    },
                    ty: elem_ty,
                    line,
                }
            }
            "orElseThrow" => {
                let mut cargs = vec![receiver];
                if let Some(a0) = raw_args.first() {
                    let supplier = self.analyze_expr_with_expected(a0, Some(Type::Supplier(ElemType::Object)));
                    if let Type::Supplier(e) = supplier.ty {
                        if let Some(name) = self.exception_name(e.to_type()) {
                            self.check_thrown_exception(&name, span);
                        }
                    }
                    cargs.push(supplier);
                }
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Optional::orElseThrow".to_string(),
                        args: cargs,
                    },
                    ty: elem_ty,
                    line,
                }
            }
            "stream" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Optional::stream".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Stream(elem),
                line,
            },
            "ifPresent" => {
                if raw_args.len() != 1 {
                    self.error("Optional.ifPresent の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let cons = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Consumer(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptIfPresent,
                        args: vec![receiver, cons],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "ifPresentOrElse" => {
                if raw_args.len() != 2 {
                    self.error("Optional.ifPresentOrElse の引数は 2個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let cons = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Consumer(elem)));
                let run = self.analyze_expr_with_expected(&raw_args[1], Some(Type::Runnable));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptIfPresentOrElse,
                        args: vec![receiver, cons, run],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "map" => {
                if raw_args.len() != 1 {
                    self.error("Optional.map の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Optional(ElemType::Object), line };
                }
                let mapper = self.analyze_expr_with_expected(
                    &raw_args[0],
                    Some(Type::Function(elem, ElemType::Object)),
                );
                let out_elem = match mapper.ty {
                    Type::Function(_, r) => r,
                    _ => ElemType::Object,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptMap,
                        args: vec![receiver, mapper],
                    },
                    ty: Type::Optional(out_elem),
                    line,
                }
            }
            "flatMap" => {
                if raw_args.len() != 1 {
                    self.error("Optional.flatMap の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Optional(ElemType::Object), line };
                }
                let mapper = self.analyze_expr_with_expected(
                    &raw_args[0],
                    Some(Type::Function(elem, ElemType::Object)),
                );
                // Infer inner element from lambda's return type if Optional<R>
                let out_elem = match self.lambda_functions.last().map(|f| f.return_type) {
                    Some(Type::Optional(r)) => r,
                    _ => ElemType::Object,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptFlatMap,
                        args: vec![receiver, mapper],
                    },
                    ty: Type::Optional(out_elem),
                    line,
                }
            }
            "filter" => {
                if raw_args.len() != 1 {
                    self.error("Optional.filter の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Optional(elem), line };
                }
                let pred = self.analyze_expr_with_expected(&raw_args[0], Some(Type::Predicate(elem)));
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::OptFilter,
                        args: vec![receiver, pred],
                    },
                    ty: Type::Optional(elem),
                    line,
                }
            }
            _ => {
                self.error(format!("Optional 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    fn analyze_sb_method(
        &mut self,
        receiver: TypedExpr,
        name: &str,
        typed_args: Vec<TypedExpr>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        match name {
            "append" if typed_args.len() == 3 && matches!(typed_args[0].ty, Type::String | Type::StringBuilder) => {
                let mut args = typed_args.into_iter();
                let text = args.next().map(to_string_if_needed);
                let bounds: Vec<TypedExpr> =
                    args.map(|a| self.coerce_to_primitive(a, Type::Int, span, "append の位置")).collect();
                let part = TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "CharSequence::range".to_string(),
                        args: text.into_iter().chain(bounds).collect(),
                    },
                    ty: Type::String,
                    line,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::SbAppend,
                        args: vec![receiver, part],
                    },
                    ty: Type::StringBuilder,
                    line,
                }
            }
            "append" => {
                if typed_args.len() != 1 {
                    self.error("StringBuilder.append の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::StringBuilder, line };
                }
                let val = typed_args.into_iter().next().unwrap();
                let val = if val.ty == Type::Array(ElemType::Char, 1) {
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "String::fromBytesOrChars".to_string(),
                            args: vec![val],
                        },
                        ty: Type::String,
                        line,
                    }
                } else {
                    to_string_if_needed(val)
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::SbAppend,
                        args: vec![receiver, val],
                    },
                    ty: Type::StringBuilder,
                    line,
                }
            }
            "toString" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::SbToString,
                    args: vec![receiver],
                },
                ty: Type::String,
                line,
            },
            "length" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::SbLength,
                    args: vec![receiver],
                },
                ty: Type::Int,
                line,
            },
            "reverse" => TypedExpr {
                kind: TypedExprKind::CallBuiltin {
                    builtin: BuiltinId::SbReverse,
                    args: vec![receiver],
                },
                ty: Type::StringBuilder,
                line,
            },
            "setLength" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "StringBuilder::setLength".to_string(),
                        args: call_args,
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "insert" | "delete" | "deleteCharAt" | "replace" | "repeat" | "appendCodePoint" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args.into_iter().map(|a| match a.ty {
                    Type::Array(ElemType::Char, 1) => TypedExpr {
                        kind: TypedExprKind::CallNative { name: "String::fromBytesOrChars".to_string(), args: vec![a] },
                        ty: Type::String,
                        line,
                    },
                    _ => a,
                }));
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("StringBuilder::{}", name),
                        args: call_args,
                    },
                    ty: Type::StringBuilder,
                    line,
                }
            }
            "setCharAt" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "StringBuilder::setCharAt".to_string(),
                        args: call_args,
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "charAt" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "StringBuilder::charAt".to_string(),
                        args: call_args,
                    },
                    ty: Type::Char,
                    line,
                }
            }
            "substring" | "subSequence" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "StringBuilder::substring".to_string(),
                        args: call_args,
                    },
                    ty: Type::String,
                    line,
                }
            }
            "isEmpty" if typed_args.is_empty() => TypedExpr {
                kind: TypedExprKind::CallNative { name: "StringBuilder::isEmpty".to_string(), args: vec![receiver] },
                ty: Type::Boolean,
                line,
            },
            "compareTo" if typed_args.len() == 1 => {
                let other = typed_args.into_iter().next().unwrap();
                let other = self.coerce_for_assignment(other, Type::StringBuilder, span, "StringBuilder.compareTo の引数");
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "String::compareTo".to_string(),
                        args: vec![to_string_if_needed(receiver), to_string_if_needed(other)],
                    },
                    ty: Type::Int,
                    line,
                }
            }
            "indexOf" | "lastIndexOf" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("StringBuilder::{}", name),
                        args: call_args,
                    },
                    ty: Type::Int,
                    line,
                }
            }
            _ => {
                self.error(format!("StringBuilder 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line }
            }
        }
    }

    fn analyze_string_method(
        &mut self,
        receiver: TypedExpr,
        name: &str,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        match name {
            "length" => {
                if !typed_args.is_empty() {
                    self.error("String.length() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrLength,
                        args: vec![receiver],
                    },
                    ty: Type::Int,
                    line,
                }
            }
            "isEmpty" => {
                if !typed_args.is_empty() {
                    self.error("String.isEmpty() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrIsEmpty,
                        args: vec![receiver],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "toUpperCase" => {
                if !typed_args.is_empty() {
                    self.error("String.toUpperCase() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrToUpperCase,
                        args: vec![receiver],
                    },
                    ty: Type::String,
                    line,
                }
            }
            "toLowerCase" => {
                if !typed_args.is_empty() {
                    self.error("String.toLowerCase() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrToLowerCase,
                        args: vec![receiver],
                    },
                    ty: Type::String,
                    line,
                }
            }
            "trim" => {
                if !typed_args.is_empty() {
                    self.error("String.trim() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrTrim,
                        args: vec![receiver],
                    },
                    ty: Type::String,
                    line,
                }
            }
            "strip" | "stripLeading" | "stripTrailing" => {
                if !typed_args.is_empty() {
                    self.error(format!("String.{}() は引数をとりません", name), span);
                }
                let builtin = match name {
                    "strip" => BuiltinId::StrStrip,
                    "stripLeading" => BuiltinId::StrStripLeading,
                    _ => BuiltinId::StrStripTrailing,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver],
                    },
                    ty: Type::String,
                    line,
                }
            }
            "isBlank" => {
                if !typed_args.is_empty() {
                    self.error("String.isBlank() は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrIsBlank,
                        args: vec![receiver],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "startsWith" | "endsWith" if typed_args.len() != 2 || name == "endsWith" => {
                if typed_args.len() != 1 {
                    self.error(format!("String.{} の引数は 1個（String）である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let arg = self.coerce_for_assignment(
                    typed_args.into_iter().next().unwrap(),
                    Type::String,
                    raw_args[0].span,
                    &format!("String.{} の引数", name),
                );
                let builtin = if name == "startsWith" {
                    BuiltinId::StrStartsWith
                } else {
                    BuiltinId::StrEndsWith
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver, arg],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "repeat" => {
                if typed_args.len() != 1 {
                    self.error("String.repeat の引数は 1個（int）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line };
                }
                let count = self.coerce_to_primitive(
                    typed_args.into_iter().next().unwrap(),
                    Type::Int,
                    raw_args[0].span,
                    "String.repeat の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrRepeat,
                        args: vec![receiver, count],
                    },
                    ty: Type::String,
                    line,
                }
            }
            "formatted" => {
                let mut all_args = Vec::with_capacity(1 + typed_args.len());
                all_args.push(receiver);
                all_args.extend(typed_args);
                self.mark_small_args(&mut all_args, 0);
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrFormat,
                        args: all_args,
                    },
                    ty: Type::String,
                    line,
                }
            }
            "charAt" => {
                if typed_args.len() != 1 {
                    self.error("String.charAt の引数は 1個（int）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Char, line };
                }
                let idx = self.coerce_to_primitive(
                    typed_args.into_iter().next().unwrap(),
                    Type::Int,
                    raw_args[0].span,
                    "String.charAt の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrCharAt,
                        args: vec![receiver, idx],
                    },
                    ty: Type::Char,
                    line,
                }
            }
            "substring" => match typed_args.len() {
                1 => {
                    let a0 = self.coerce_to_primitive(
                        typed_args.into_iter().next().unwrap(),
                        Type::Int,
                        raw_args[0].span,
                        "String.substring の開始位置",
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StrSubstring1,
                            args: vec![receiver, a0],
                        },
                        ty: Type::String,
                        line,
                    }
                }
                2 => {
                    let mut it = typed_args.into_iter();
                    let a0 = self.coerce_to_primitive(
                        it.next().unwrap(),
                        Type::Int,
                        raw_args[0].span,
                        "String.substring の開始位置",
                    );
                    let a1 = self.coerce_to_primitive(
                        it.next().unwrap(),
                        Type::Int,
                        raw_args[1].span,
                        "String.substring の終了位置",
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::StrSubstring2,
                            args: vec![receiver, a0, a1],
                        },
                        ty: Type::String,
                        line,
                    }
                }
                _ => {
                    self.error("String.substring の引数は 1個または 2個である必要があります", span);
                    TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line }
                }
            },
            "equals" | "equalsIgnoreCase" | "contains" => {
                if typed_args.len() != 1 {
                    self.error(format!("String.{} の引数は 1個（String）である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Boolean, line };
                }
                let other = typed_args.into_iter().next().unwrap();
                let is_value = type_to_elem_opt(other.ty).is_some() && self.expected_lambda_signature(Some(other.ty)).is_none();
                if name == "equals" && is_value && !matches!(other.ty, Type::String | Type::Any) {
                    let kind = TypedExprKind::CallNative { name: "Object::equals".to_string(), args: vec![receiver, other] };
                    return TypedExpr { kind, ty: Type::Boolean, line };
                }
                let other = if name == "contains" && other.ty == Type::StringBuilder { to_string_if_needed(other) } else { other };
                let other = self.coerce_for_assignment(
                    other,
                    Type::String,
                    raw_args[0].span,
                    &format!("String.{} の引数", name),
                );
                let builtin = match name {
                    "equals" => BuiltinId::StrEquals,
                    "equalsIgnoreCase" => BuiltinId::StrEqualsIgnoreCase,
                    "contains" => BuiltinId::StrContains,
                    _ => unreachable!(),
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![receiver, other],
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "indexOf" | "startsWith" if typed_args.len() == 2 => {
                let mut it = typed_args.into_iter();
                let part = it.next().unwrap();
                let part = if name == "indexOf" && part.ty == Type::Char {
                    to_string_if_needed(part)
                } else {
                    self.coerce_for_assignment(part, Type::String, raw_args[0].span, &format!("String.{name} の第1引数"))
                };
                let from = it.next().unwrap();
                let from = self.coerce_to_primitive(from, Type::Int, raw_args[1].span, &format!("String.{name} の第2引数"));
                TypedExpr {
                    kind: TypedExprKind::CallNative { name: format!("String::{name}"), args: vec![receiver, part, from] },
                    ty: if name == "indexOf" { Type::Int } else { Type::Boolean },
                    line,
                }
            }
            "regionMatches" if matches!(typed_args.len(), 4 | 5) => {
                let mut params = vec![Type::Boolean, Type::Int, Type::String, Type::Int, Type::Int];
                if typed_args.len() == 4 {
                    params.remove(0);
                }
                let mut call_args = vec![receiver];
                for ((arg, param), raw) in typed_args.into_iter().zip(params).zip(raw_args) {
                    call_args.push(self.coerce_for_assignment(arg, param, raw.span, "String.regionMatches の引数"));
                }
                TypedExpr {
                    kind: TypedExprKind::CallNative { name: "String::regionMatches".to_string(), args: call_args },
                    ty: Type::Boolean,
                    line,
                }
            }
            "indexOf" => {
                if typed_args.len() != 1 {
                    self.error("String.indexOf の引数は 1個（String または char）である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Int, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                let arg = if arg.ty == Type::Char {
                    to_string_if_needed(arg)
                } else if arg.ty == Type::Int {
                    code_point_text(arg)
                } else {
                    self.coerce_for_assignment(arg, Type::String, raw_args[0].span, "String.indexOf の引数")
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrIndexOf,
                        args: vec![receiver, arg],
                    },
                    ty: Type::Int,
                    line,
                }
            }
            "replace" => {
                if typed_args.len() != 2 {
                    self.error("String.replace の引数は 2個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line };
                }
                let mut it = typed_args.into_iter();
                let a0 = it.next().unwrap();
                let a1 = it.next().unwrap();
                let a0 = if a0.ty == Type::Char {
                    to_string_if_needed(a0)
                } else {
                    self.coerce_for_assignment(char_sequence(a0), Type::String, raw_args[0].span, "String.replace の第1引数")
                };
                let a1 = if a1.ty == Type::Char {
                    to_string_if_needed(a1)
                } else {
                    self.coerce_for_assignment(char_sequence(a1), Type::String, raw_args[1].span, "String.replace の第2引数")
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrReplace,
                        args: vec![receiver, a0, a1],
                    },
                    ty: Type::String,
                    line,
                }
            }
            "split" => {
                if typed_args.len() == 2 {
                    let mut it = typed_args.into_iter();
                    let sep = self.coerce_for_assignment(
                        it.next().unwrap(),
                        Type::String,
                        raw_args[0].span,
                        "String.split の第1引数",
                    );
                    let limit = self.coerce_to_primitive(
                        it.next().unwrap(),
                        Type::Int,
                        raw_args[1].span,
                        "String.split の第2引数",
                    );
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "String::splitLimit".to_string(),
                            args: vec![receiver, sep, limit],
                        },
                        ty: Type::Array(ElemType::String, 1),
                        line,
                    };
                }
                if typed_args.len() != 1 {
                    self.error("String.split の引数は 1個または 2個である必要があります", span);
                    return TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Array(ElemType::String, 1),
                        line,
                    };
                }
                let sep = self.coerce_for_assignment(
                    typed_args.into_iter().next().unwrap(),
                    Type::String,
                    raw_args[0].span,
                    "String.split の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::StrSplit,
                        args: vec![receiver, sep],
                    },
                    ty: Type::Array(ElemType::String, 1),
                    line,
                }
            }
            "lastIndexOf" | "compareTo" | "compareToIgnoreCase" | "codePointCount" | "codePointAt" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("String::{}", name),
                        args: call_args,
                    },
                    ty: Type::Int,
                    line,
                }
            }
            "toString" if typed_args.is_empty() => TypedExpr {
                kind: TypedExprKind::UnboxCheck(Box::new(receiver)),
                ty: Type::String,
                line,
            },
            "intern" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "String::intern".to_string(),
                    args: vec![receiver],
                },
                ty: Type::String,
                line,
            },
            "toCharArray" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "String::toCharArray".to_string(),
                    args: vec![receiver],
                },
                ty: Type::Array(ElemType::Char, 1),
                line,
            },
            "getBytes" => {
                if typed_args.first().is_some_and(|a| a.ty == Type::String) {
                    self.check_thrown_exception("UnsupportedEncodingException", span);
                }
                let args = std::iter::once(receiver).chain(typed_args).collect();
                let kind = TypedExprKind::CallNative { name: "String::getBytes".to_string(), args };
                TypedExpr { kind, ty: Type::Array(ElemType::Int, 1), line }
            }
            "concat" if typed_args.len() != 1 => {
                self.error("String.concat の引数は 1個（String）である必要があります", span);
                error_typed_expr(line)
            }
            "concat" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "String::concat".to_string(),
                        args: call_args,
                    },
                    ty: Type::String,
                    line,
                }
            }
            "lines" | "chars" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: format!("String::{}", name),
                    args: vec![receiver],
                },
                ty: if name == "chars" {
                    Type::Stream(ElemType::Int)
                } else {
                    Type::Stream(ElemType::String)
                },
                line,
            },
            "indent" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "String::indent".to_string(),
                        args: call_args,
                    },
                    ty: Type::String,
                    line,
                }
            }
            "stripIndent" => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "String::stripIndent".to_string(),
                    args: vec![receiver],
                },
                ty: Type::String,
                line,
            },
            "matches" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "String::matches".to_string(),
                        args: call_args,
                    },
                    ty: Type::Boolean,
                    line,
                }
            }
            "replaceAll" | "replaceFirst" => {
                let mut call_args = vec![receiver];
                call_args.extend(typed_args);
                TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("String::{}", name),
                        args: call_args,
                    },
                    ty: Type::String,
                    line,
                }
            }
            _ => {
                self.error(format!("String 型にメソッド '.{}' は存在しません", name), span);
                TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Error,
                    line,
                }
            }
        }
    }

    fn analyze_io_print_like(
        &mut self,
        prefix: &str,
        name: &str,
        mut typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let is_err = prefix == "System.err";
        let is_null = matches!(raw_args, [only] if matches!(only.kind, ExprKind::NullLit));
        if is_null && prefix != "IO" && matches!(name, "print" | "println") {
            self.error(format!("null を渡しているため、どの {name} を呼ぶのか決められません（(Object) null のように型を書いてください）"), span);
        }
        match name {
            "println" => match typed_args.len() {
                0 => TypedExpr {
                    kind: if is_err {
                        TypedExprKind::CallNative {
                            name: "System.err::printlnEmpty".to_string(),
                            args: vec![],
                        }
                    } else {
                        TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::IoPrintlnEmpty,
                            args: vec![],
                        }
                    },
                    ty: Type::Void,
                    line,
                },
                1 => {
                    let arg = typed_args.into_iter().next().unwrap();
                    if arg.ty == Type::Void {
                        self.error(
                            format!("{}.println の引数に void 型の式は渡せません", prefix),
                            raw_args[0].span,
                        );
                    }
                    let arg = if arg.ty == Type::Array(ElemType::Char, 1) {
                        TypedExpr {
                            kind: TypedExprKind::CallNative {
                                name: "String::fromBytesOrChars".to_string(),
                                args: vec![arg],
                            },
                            ty: Type::String,
                            line,
                        }
                    } else if arg.ty.is_class() {
                        to_string_if_needed(arg)
                    } else {
                        arg
                    };
                    TypedExpr {
                        kind: if is_err {
                            TypedExprKind::CallNative {
                                name: "System.err::println".to_string(),
                                args: vec![arg],
                            }
                        } else {
                            TypedExprKind::CallBuiltin {
                                builtin: BuiltinId::IoPrintln,
                                args: vec![arg],
                            }
                        },
                        ty: Type::Void,
                        line,
                    }
                }
                _ => {
                    self.error(
                        format!(
                            "{}.println の引数は 0個または 1個である必要があります（{}個渡されました）",
                            prefix,
                            typed_args.len()
                        ),
                        span,
                    );
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Void,
                        line,
                    }
                }
            },
            "print" => {
                if typed_args.len() != 1 {
                    self.error(
                        format!(
                            "{}.print の引数は 1個である必要があります（{}個渡されました）",
                            prefix,
                            typed_args.len()
                        ),
                        span,
                    );
                    return TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Void,
                        line,
                    };
                }
                let arg = typed_args.into_iter().next().unwrap();
                if arg.ty == Type::Void {
                    self.error(
                        format!("{}.print の引数に void 型の式は渡せません", prefix),
                        raw_args[0].span,
                    );
                }
                let arg = if arg.ty == Type::Array(ElemType::Char, 1) {
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "String::fromBytesOrChars".to_string(),
                            args: vec![arg],
                        },
                        ty: Type::String,
                        line,
                    }
                } else if arg.ty.is_class() {
                    to_string_if_needed(arg)
                } else {
                    arg
                };
                TypedExpr {
                    kind: if is_err {
                        TypedExprKind::CallNative {
                            name: "System.err::print".to_string(),
                            args: vec![arg],
                        }
                    } else {
                        TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::IoPrint,
                            args: vec![arg],
                        }
                    },
                    ty: Type::Void,
                    line,
                }
            }
            "printf" | "format" if name == "printf" || prefix != "IO" => {
                if typed_args.is_empty() {
                    self.error(format!("{}.printf にはフォーマット文字列が必要です", prefix), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                self.mark_small_args(&mut typed_args, 0);
                if self.passes_array(&typed_args) && !is_err {
                    let kind = TypedExprKind::CallNative { name: "String::formatArray".to_string(), args: typed_args };
                    let text = TypedExpr { kind, ty: Type::String, line };
                    let kind = TypedExprKind::CallBuiltin { builtin: BuiltinId::IoPrint, args: vec![text] };
                    return TypedExpr { kind, ty: Type::Void, line };
                }
                TypedExpr {
                    kind: if is_err {
                        TypedExprKind::CallNative {
                            name: "System.err::printf".to_string(),
                            args: typed_args,
                        }
                    } else {
                        TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::IoPrintf,
                            args: typed_args,
                        }
                    },
                    ty: Type::Void,
                    line,
                }
            }
            _ => {
                let candidates: &[&str] = if prefix == "IO" {
                    &["println", "print", "printf", "readln"]
                } else {
                    &["println", "print", "printf"]
                };
                let suggestion = candidates
                    .iter()
                    .copied()
                    .find(|&c| is_close_typo(name, c));
                let msg = if let Some(sug) = suggestion {
                    format!(
                        "メソッド '{}.{}' は存在しません（もしかして '{}' ですか？）",
                        prefix, name, sug
                    )
                } else {
                    format!("メソッド '{}.{}' は存在しません", prefix, name)
                };
                self.error(msg, span);
                TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Error,
                    line,
                }
            }
        }
    }

    fn analyze_static_builtin(
        &mut self,
        q: &str,
        name: &str,
        typed_args: Vec<TypedExpr>,
        args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let is_number = matches!(q, "Math" | "Integer" | "Double");
        let typed_args = typed_args.into_iter().map(|a| if is_number { self.unbox(a) } else { a }).collect::<Vec<_>>();
        match (q, name) {
            ("IO", "println") | ("IO", "print") => {
                self.analyze_io_print_like("IO", name, typed_args, args, span)
            }
            ("IO", "readln") => match typed_args.len() {
                0 => TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::IoReadln,
                        args: vec![],
                    },
                    ty: Type::String,
                    line,
                },
                1 => {
                    let arg = typed_args.into_iter().next().unwrap();
                    let coerced = self.coerce_for_assignment(
                        arg,
                        Type::String,
                        args[0].span,
                        "IO.readln のプロンプト引数",
                    );
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::IoReadlnPrompt,
                            args: vec![coerced],
                        },
                        ty: Type::String,
                        line,
                    }
                }
                _ => {
                    self.error(
                        format!(
                            "IO.readln の引数は 0個または 1個である必要があります（{}個渡されました）",
                            typed_args.len()
                        ),
                        span,
                    );
                    TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::String,
                        line,
                    }
                }
            },
            ("Integer", "parseInt") => {
                if typed_args.len() == 2 {
                    let mut it = typed_args.into_iter();
                    let s = self.coerce_for_assignment(
                        it.next().unwrap(),
                        Type::String,
                        args[0].span,
                        "Integer.parseInt の第1引数",
                    );
                    let r = self.coerce_to_primitive(
                        it.next().unwrap(),
                        Type::Int,
                        args[1].span,
                        "Integer.parseInt の第2引数",
                    );
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Integer::parseIntRadix".to_string(),
                            args: vec![s, r],
                        },
                        ty: Type::Int,
                        line,
                    };
                }
                if typed_args.len() != 1 {
                    self.error(
                        format!(
                            "Integer.parseInt の引数は 1個または 2個である必要があります（{}個渡されました）",
                            typed_args.len()
                        ),
                        span,
                    );
                    return TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Int,
                        line,
                    };
                }
                let arg = typed_args.into_iter().next().unwrap();
                let coerced = self.coerce_for_assignment(
                    arg,
                    Type::String,
                    args[0].span,
                    "Integer.parseInt の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::IntegerParseInt,
                        args: vec![coerced],
                    },
                    ty: Type::Int,
                    line,
                }
            }
            ("Double", "parseDouble") => {
                if typed_args.len() != 1 {
                    self.error(
                        format!(
                            "Double.parseDouble の引数は 1個である必要があります（{}個渡されました）",
                            typed_args.len()
                        ),
                        span,
                    );
                    return TypedExpr {
                        kind: TypedExprKind::NullLit,
                        ty: Type::Double,
                        line,
                    };
                }
                let arg = typed_args.into_iter().next().unwrap();
                let coerced = self.coerce_for_assignment(
                    arg,
                    Type::String,
                    args[0].span,
                    "Double.parseDouble の引数",
                );
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::DoubleParseDouble,
                        args: vec![coerced],
                    },
                    ty: Type::Double,
                    line,
                }
            }
            ("Math", "abs") => {
                if typed_args.len() != 1 {
                    self.error("Math.abs の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                if arg.ty == Type::Double {
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::MathAbsDouble,
                            args: vec![arg],
                        },
                        ty: Type::Double,
                        line,
                    }
                } else if arg.ty == Type::Long {
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Math::absLong".to_string(),
                            args: vec![arg],
                        },
                        ty: Type::Long,
                        line,
                    }
                } else if arg.ty == Type::Float {
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Math::absFloat".to_string(),
                            args: vec![arg],
                        },
                        ty: Type::Float,
                        line,
                    }
                } else {
                    let arg = self.coerce_to_primitive(arg, Type::Int, args[0].span, "Math.abs の引数");
                    TypedExpr {
                        kind: TypedExprKind::CallBuiltin {
                            builtin: BuiltinId::MathAbsInt,
                            args: vec![arg],
                        },
                        ty: Type::Int,
                        line,
                    }
                }
            }
            ("Math", "incrementExact" | "decrementExact" | "negateExact") if typed_args.len() == 1 => {
                // `subtractExact(x, 1)`・`subtractExact(0, x)` のように、2個の引数の形に直す
                let value = typed_args.into_iter().next().unwrap();
                let (base, ty) = if value.ty == Type::Long { ("Long", Type::Long) } else { ("Int", Type::Int) };
                let value = self.coerce_to_primitive(value, ty, args[0].span, &format!("Math.{name} の引数"));
                let number = |n| convert_numeric(TypedExpr { kind: TypedExprKind::IntLit(n), ty: Type::Int, line }, ty);
                let (method, args) = match name {
                    "incrementExact" => ("addExact", vec![value, number(1)]),
                    "decrementExact" => ("subtractExact", vec![value, number(1)]),
                    _ => ("subtractExact", vec![number(0), value]),
                };
                TypedExpr { kind: TypedExprKind::CallNative { name: format!("Math::{method}{base}"), args }, ty, line }
            }
            ("Math", "addExact" | "subtractExact" | "multiplyExact") => {
                if typed_args.len() != 2 {
                    self.error(format!("Math.{} の引数は 2個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
                let mut it = typed_args.into_iter();
                let a = it.next().unwrap();
                let b = it.next().unwrap();
                if a.ty == Type::Long || b.ty == Type::Long {
                    let a = self.coerce_to_primitive(a, Type::Long, args[0].span, &format!("Math.{} の第1引数", name));
                    let b = self.coerce_to_primitive(b, Type::Long, args[1].span, &format!("Math.{} の第2引数", name));
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: format!("Math::{}Long", name),
                            args: vec![a, b],
                        },
                        ty: Type::Long,
                        line,
                    }
                } else {
                    let a = self.coerce_to_primitive(a, Type::Int, args[0].span, &format!("Math.{} の第1引数", name));
                    let b = self.coerce_to_primitive(b, Type::Int, args[1].span, &format!("Math.{} の第2引数", name));
                    TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: format!("Math::{}Int", name),
                            args: vec![a, b],
                        },
                        ty: Type::Int,
                        line,
                    }
                }
            }
            ("Math", "max" | "min") => {
                if typed_args.len() != 2 {
                    self.error(format!("Math.{} の引数は 2個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
                let mut it = typed_args.into_iter();
                let a = it.next().unwrap();
                let b = it.next().unwrap();
                if !a.ty.is_numeric() || !b.ty.is_numeric() {
                    if a.ty != Type::Error && b.ty != Type::Error {
                        self.error(format!("Math.{} の引数は数値型である必要があります", name), span);
                    }
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
                let (ty, a, b) = unify_numeric(a, b);
                if matches!(ty, Type::Long | Type::Float) {
                    let class = if ty == Type::Long { "Long::" } else { "Math::" };
                    let suffix = if ty == Type::Long { "" } else { "Float" };
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: format!("{}{}{}", class, name, suffix),
                            args: vec![a, b],
                        },
                        ty,
                        line,
                    };
                }
                let builtin = match (name, ty) {
                    ("max", Type::Double) => BuiltinId::MathMaxDouble,
                    ("max", _) => BuiltinId::MathMaxInt,
                    ("min", Type::Double) => BuiltinId::MathMinDouble,
                    _ => BuiltinId::MathMinInt,
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![a, b],
                    },
                    ty,
                    line,
                }
            }
            ("Math", "sqrt" | "floor" | "ceil" | "round") => {
                if typed_args.len() != 1 {
                    self.error(format!("Math.{} の引数は 1個である必要があります", name), span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                if name == "round" && matches!(arg.ty, Type::Float | Type::Long | Type::Int) {
                    // round(float) は int を返す（整数の引数も float に広げられる）
                    let arg = self.coerce_to_primitive(arg, Type::Float, args[0].span, "Math.round の引数");
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Math::roundFloat".to_string(),
                            args: vec![arg],
                        },
                        ty: Type::Int,
                        line,
                    };
                }
                let coerced = self.coerce_to_primitive(arg, Type::Double, args[0].span, &format!("Math.{} の引数", name));
                let (builtin, ret_ty) = match name {
                    "sqrt" => (BuiltinId::MathSqrt, Type::Double),
                    "floor" => (BuiltinId::MathFloor, Type::Double),
                    "ceil" => (BuiltinId::MathCeil, Type::Double),
                    "round" => (BuiltinId::MathRound, Type::Long),
                    _ => unreachable!(),
                };
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin,
                        args: vec![coerced],
                    },
                    ty: ret_ty,
                    line,
                }
            }
            ("Math", "pow") => {
                if typed_args.len() != 2 {
                    self.error("Math.pow の引数は 2個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
                }
                let mut it = typed_args.into_iter();
                let a = self.coerce_to_primitive(it.next().unwrap(), Type::Double, args[0].span, "Math.pow の第1引数");
                let b = self.coerce_to_primitive(it.next().unwrap(), Type::Double, args[1].span, "Math.pow の第2引数");
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::MathPow,
                        args: vec![a, b],
                    },
                    ty: Type::Double,
                    line,
                }
            }
            ("Math", "random") => {
                if !typed_args.is_empty() {
                    self.error("Math.random は引数をとりません", span);
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::MathRandom,
                        args: vec![],
                    },
                    ty: Type::Double,
                    line,
                }
            }
            ("Arrays", "toString") => {
                if typed_args.len() != 1 {
                    self.error("Arrays.toString の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                if !arg.ty.is_array() && arg.ty != Type::Null && arg.ty != Type::Error {
                    self.error(
                        format!("Arrays.toString には配列を渡す必要があります（実際は {} 型です）", arg.ty),
                        args[0].span,
                    );
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ArraysToString,
                        args: vec![arg],
                    },
                    ty: Type::String,
                    line,
                }
            }
            ("Arrays", "deepToString") => {
                if typed_args.len() != 1 {
                    self.error("Arrays.deepToString の引数は 1個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::String, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                if !arg.ty.is_array() && arg.ty != Type::Null && arg.ty != Type::Error {
                    self.error(
                        format!("Arrays.deepToString には配列を渡す必要があります（実際は {} 型です）", arg.ty),
                        args[0].span,
                    );
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ArraysDeepToString,
                        args: vec![arg],
                    },
                    ty: Type::String,
                    line,
                }
            }
            ("Arrays", "sort") => {
                if typed_args.len() == 2 {
                    return TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Arrays::sortBy".to_string(),
                            args: typed_args,
                        },
                        ty: Type::Void,
                        line,
                    };
                }
                if typed_args.len() != 1 {
                    self.error("Arrays.sort の引数は 1個または 2個である必要があります", span);
                    return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Void, line };
                }
                let arg = typed_args.into_iter().next().unwrap();
                match arg.ty {
                    Type::Array(_, 1) | Type::Error => {}
                    _ => {
                        self.error(
                            format!("Arrays.sort は 1次元配列に対応しています（実際は {} 型です）", arg.ty),
                            args[0].span,
                        );
                    }
                }
                TypedExpr {
                    kind: TypedExprKind::CallBuiltin {
                        builtin: BuiltinId::ArraysSort,
                        args: vec![arg],
                    },
                    ty: Type::Void,
                    line,
                }
            }
            _ => {
                self.error(
                    format!("未対応のメソッド呼び出し '{}.{}' です", q, name),
                    span,
                );
                TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Error,
                    line,
                }
            }
        }
    }

    /// `super.toString()` などが、`Object` のメソッドを呼ぶとき
    fn object_super_call(&mut self, cid: u16, name: &str, args: &[Expr], span: Span) -> Option<TypedExpr> {
        let (native, ty) = match (name, args.len()) {
            ("toString", 0) => ("Object::defaultToString", Type::String),
            ("hashCode", 0) => ("Object::defaultHashCode", Type::Int),
            ("equals", 1) => ("Object::defaultEquals", Type::Boolean),
            ("clone", 0) => ("Object::clone", Type::Object),
            _ => return None,
        };
        let line = span.line;
        let slot = self.resolve_this_slot(span);
        let mut call_args = vec![TypedExpr { kind: TypedExprKind::LocalGet(slot), ty: Type::Class(cid), line }];
        call_args.extend(args.iter().map(|a| self.analyze_expr(a)));
        if name == "clone" {
            self.check_thrown_exception("CloneNotSupportedException", span);
            let mut class = Some(cid);
            let mut is_cloneable = false;
            while let Some(c) = class {
                is_cloneable |= self.cloneable_classes.contains(&self.origin(c));
                class = self.classes[c as usize].parent;
            }
            call_args.push(TypedExpr { kind: TypedExprKind::BoolLit(is_cloneable), ty: Type::Boolean, line });
        }
        Some(TypedExpr { kind: TypedExprKind::CallNative { name: native.to_string(), args: call_args }, ty, line })
    }

    fn analyze_user_call(
        &mut self,
        name: &str,
        typed_args: Vec<TypedExpr>,
        args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let candidates = match self.functions.get(name).cloned() {
            Some(c) => c,
            None => {
                // 自分のクラスで宣言していない `hashCode()` など
                let is_inherited = matches!((name, args.len()), ("toString" | "hashCode" | "getClass", 0) | ("equals", 1));
                // `Comparator` などを実装したクラスの中の `reversed()`
                let is_combinator = || {
                    matches!(name, "andThen" | "compose" | "negate" | "and" | "or" | "reversed")
                        || name.starts_with("thenComparing")
                };
                if !self.in_static_method
                    && self.current_class.is_some_and(|cid| {
                        is_inherited || (is_combinator() && self.functional_type_of(cid).is_some())
                    })
                {
                    let target = Some(Box::new(Expr { kind: ExprKind::This, span }));
                    let kind = ExprKind::MethodCall { target, name: name.to_string(), args: args.to_vec() };
                    return self.analyze_expr(&Expr { kind, span });
                }
                let has_instance_method = self
                    .classes
                    .iter()
                    .any(|c| c.methods.contains_key(name));
                if has_instance_method {
                    self.error(
                        format!(
                            "static でないメソッド '{}' は static メソッドから直接呼び出せません（メソッドに static を付けるか、インスタンス経由で呼び出してください）",
                            name
                        ),
                        span,
                    );
                } else {
                    self.error(format!("未定義のメソッド '{}' です", name), span);
                }
                return TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Error,
                    line,
                };
            }
        };

        let inferred_types: Vec<Type> = typed_args.iter().map(|a| self.inference_type(a)).collect();
        let arg_types: Vec<Type> = typed_args.iter().map(|a| a.ty).collect();
        let arg_boxed = self.boxed_args(&typed_args);
        let sig = match self.resolve_func_overload(&candidates, &arg_types, &arg_boxed) {
            Some(s) => s,
            None => {
                self.error(
                    format!("引数に一致するメソッド '{}' が見つかりません", name),
                    span,
                );
                return TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Error,
                    line,
                };
            }
        };

        self.check_call_throws(&sig.throws, &sig.generic, (sig.id, None), &arg_types, span);

        self.check_invariance(sig.id, &sig.params, &typed_args, span);
        let checked_args = self.coerce_call_args(
            sig.id,
            typed_args,
            args,
            &sig.params,
            sig.is_varargs,
            &format!("メソッド '{}' の引数", name),
            line,
        );

        let ret_ty = if sig.return_type == Type::Any {
            sig.params
                .iter()
                .zip(arg_types.iter())
                .find_map(|(&p, &a)| {
                    if p == Type::Any && a != Type::Any && a != Type::Null && a != Type::Error {
                        Some(a)
                    } else {
                        None
                    }
                })
                .unwrap_or(Type::Any)
        } else {
            sig.return_type
        };
        let ret_ty = self.infer_return_type(&sig.generic, ret_ty, &inferred_types, span);

        TypedExpr {
            kind: TypedExprKind::CallUser {
                func_id: sig.id,
                args: checked_args,
            },
            ty: ret_ty,
            line,
        }
    }

    fn coerce_ctor_args(
        &mut self,
        typed_args: Vec<TypedExpr>,
        spans: Vec<Span>,
        ctor: &CtorInfo,
        ctx: &str,
        line: u32,
    ) -> Vec<TypedExpr> {
        let raw_args: Vec<Expr> = spans.into_iter().map(|span| Expr { kind: ExprKind::NullLit, span }).collect();
        self.coerce_call_args(ctor.func_id, typed_args, &raw_args, &ctor.params, ctor.is_varargs, ctx, line)
    }

    fn coerce_call_args(
        &mut self,
        func_id: u16,
        typed_args: Vec<TypedExpr>,
        raw_args: &[Expr],
        params: &[Type],
        is_varargs: bool,
        ctx: &str,
        line: u32,
    ) -> Vec<TypedExpr> {
        if !is_varargs || params.is_empty() {
            let mut out = Vec::with_capacity(typed_args.len());
            for (i, ((arg, &pty), raw)) in typed_args.into_iter().zip(params.iter()).zip(raw_args.iter()).enumerate() {
                out.push(self.coerce_argument(arg, pty, (func_id, i), raw.span, ctx));
            }
            return out;
        }
        let fixed = params.len() - 1;
        let vararg_arr_ty = params[fixed];
        // If caller passed an array directly matching the vararg parameter
        if typed_args.len() == params.len()
            && self.is_assignable(typed_args[fixed].ty, vararg_arr_ty)
            && !self.is_single_element(&typed_args[fixed], vararg_arr_ty)
        {
            let mut out = Vec::with_capacity(typed_args.len());
            for (i, ((arg, &pty), raw)) in typed_args.into_iter().zip(params.iter()).zip(raw_args.iter()).enumerate() {
                out.push(self.coerce_argument(arg, pty, (func_id, i), raw.span, ctx));
            }
            return out;
        }
        let elem_ty = vararg_arr_ty.array_element_type().unwrap_or(Type::Object);
        let mut out = Vec::with_capacity(params.len());
        let mut rest = Vec::new();
        for (idx, (arg, raw)) in typed_args.into_iter().zip(raw_args.iter()).enumerate() {
            if idx < fixed {
                out.push(self.coerce_argument(arg, params[idx], (func_id, idx), raw.span, ctx));
            } else {
                rest.push(self.coerce_argument(arg, elem_ty, (func_id, fixed), raw.span, ctx));
            }
        }
        let array_type = self.array_type(vararg_arr_ty, None, 0);
        out.push(Self::tag_array(TypedExpr { kind: TypedExprKind::BuildArray(rest), ty: vararg_arr_ty, line }, array_type));
        out
    }

    fn matches_varargs(&self, params: &[Type], arg_types: &[Type]) -> bool {
        if params.is_empty() {
            return false;
        }
        let fixed = params.len() - 1;
        if arg_types.len() < fixed {
            return false;
        }
        for i in 0..fixed {
            if !self.is_assignable(arg_types[i], params[i]) {
                return false;
            }
        }
        let arr_ty = params[fixed];
        if arg_types.len() == params.len() && self.is_assignable(arg_types[fixed], arr_ty) {
            return true;
        }
        let elem_ty = arr_ty.array_element_type().unwrap_or(Type::Object);
        arg_types[fixed..].iter().all(|&a| self.is_assignable(a, elem_ty))
    }

    /// `Integer` のように、箱に入った基本型の引数か
    fn boxed_args(&self, args: &[TypedExpr]) -> Vec<bool> {
        let is_boxed = |a: &TypedExpr| match &a.kind {
            // `(Integer) x`
            TypedExprKind::CheckCast { .. } => true,
            TypedExprKind::CallNative { name, .. } if name.ends_with("::valueOf") => true,
            TypedExprKind::ArrayGet { target, .. } => self.array_kind(target) == Some(ArrayKind::Boxed),
            _ => self.is_nullable_boxed(a) || Self::is_boxed_int_element(a),
        };
        args.iter().map(is_boxed).collect()
    }

    /// JDK と同じ順でオーバーロードを選ぶ。
    /// 1. 箱に入れたり出したりせずに呼べるもの  2. それも含めて呼べるもの  3. 可変長引数
    fn pick_overload<'a, T>(
        &self,
        candidates: &'a [T],
        signature: impl Fn(&'a T) -> (u16, &'a [Type], bool),
        args: &[Type],
        boxed: &[bool],
    ) -> Option<&'a T> {
        let is_reference = |func_id: u16, i: usize| self.reference_params.contains(&(func_id, i));
        let same_count: Vec<&T> = candidates.iter().filter(|&c| signature(c).1.len() == args.len()).collect();
        for allow_boxing in [false, true] {
            let fitting: Vec<&T> = same_count
                .iter()
                .copied()
                .filter(|&c| {
                    let (id, params, _) = signature(c);
                    params.iter().enumerate().all(|(i, &p)| {
                        let (a, b) = (args[i], boxed.get(i).copied().unwrap_or(false));
                        self.fits_param(a, b, p, is_reference(id, i), allow_boxing)
                    })
                })
                .collect();
            // ほかのどの候補よりも具体的なもの
            let is_best = |&m: &&'a T| {
                let (mid, mine, _) = signature(m);
                fitting.iter().copied().all(|n| {
                    let (nid, theirs, _) = signature(n);
                    (0..args.len()).all(|i| {
                        self.fits_param(mine[i], is_reference(mid, i), theirs[i], is_reference(nid, i), false)
                    })
                })
            };
            // `f(T)` と `f(String)` では、型パラメータでないほうを選ぶ
            let type_params = |&m: &&'a T| signature(m).1.iter().filter(|&&p| p == Type::Any).count();
            let best = fitting.iter().copied().filter(is_best).min_by_key(type_params);
            let exact = || fitting.iter().copied().find(|&c| signature(c).1.iter().zip(args).all(|(p, a)| p == a));
            if best.is_none() && args.contains(&Type::Null) && fitting.len() > 1 && exact().is_none() {
                self.is_ambiguous.set(true);
            }
            if best.is_none() && fitting.len() > 1 && (allow_boxing || exact().is_none()) {
                let is_value = |t: &Type| t.is_numeric() || matches!(t, Type::Char | Type::Boolean | Type::String);
                self.is_boxing_ambiguous.set(fitting.iter().all(|&c| signature(c).1.iter().all(is_value)));
            }
            if let Some(found) = best.or_else(exact).or(fitting.first().copied()) {
                return Some(found);
            }
        }
        candidates.iter().find(|&c| {
            let (_, params, is_varargs) = signature(c);
            is_varargs && self.matches_varargs(params, args)
        })
    }

    /// `boxed`・`reference` は、`Integer` と `int` を区別するための印
    fn fits_param(&self, arg: Type, boxed: bool, param: Type, reference: bool, allow_boxing: bool) -> bool {
        let is_primitive = |t: Type| t.is_numeric() || t == Type::Boolean;
        if arg == Type::Error {
            return true;
        }
        if arg != param && !self.is_assignable(arg, param) && !(arg == Type::Null && reference) {
            return false;
        }
        if allow_boxing {
            return true;
        }
        let param_is_primitive = is_primitive(param) && !reference;
        match arg {
            Type::Null => !param_is_primitive,
            _ if is_primitive(arg) => boxed != param_is_primitive,
            _ => true,
        }
    }

    fn resolve_func_overload(&self, candidates: &[FuncSig], arg_types: &[Type], boxed: &[bool]) -> Option<FuncSig> {
        // `main` は、引数なしで呼べる
        fn sig<'a>(c: &'a FuncSig) -> (u16, &'a [Type], bool) {
            (c.id, if c.is_main_with_args { &[] } else { &c.params }, c.is_varargs)
        }
        self.pick_overload(candidates, sig, arg_types, boxed).cloned()
    }

    fn resolve_class_method_overload(
        &self,
        candidates: &[ClassMethodInfo],
        arg_types: &[Type],
        boxed: &[bool],
    ) -> Option<ClassMethodInfo> {
        self.pick_overload(candidates, |c| (c.func_id, &c.params, c.is_varargs), arg_types, boxed).cloned()
    }

    fn resolve_ctor_overload(&self, ctors: &[CtorInfo], arg_types: &[Type], boxed: &[bool]) -> Option<CtorInfo> {
        self.pick_overload(ctors, |c| (c.func_id, &c.params, c.is_varargs), arg_types, boxed).cloned()
    }

    fn is_subclass(&self, sub: u16, sup: u16) -> bool {
        let (sub, sup) = (self.origin(sub), self.origin(sup));
        let target = &self.classes[sup as usize];
        if sub != sup && target.name.contains(crate::ast::INTERSECTION) {
            return target.parent.iter().chain(&target.interfaces).all(|&s| self.is_subclass(sub, s));
        }
        let mut stack = vec![sub];
        let mut visited = Vec::new();
        while let Some(c) = stack.pop() {
            if c == sup {
                return true;
            }
            if visited.contains(&c) || visited.len() > 64 {
                continue;
            }
            visited.push(c);
            if let Some(ci) = self.classes.get(c as usize) {
                if let Some(p) = ci.parent {
                    stack.push(p);
                }
                for &iid in &ci.interfaces {
                    stack.push(iid);
                }
            }
        }
        false
    }

    fn is_assignable(&self, from: Type, to: Type) -> bool {
        if from.is_assignable_to(to) || self.fits_prelude(from, to) || self.backing_fits(from, to) {
            return true;
        }
        if matches!(
            (from, to),
            (Type::List(ElemType::Object), Type::List(_))
                | (Type::List(_), Type::List(ElemType::Object))
                | (Type::List(ElemType::Int), Type::List(ElemType::Double))
                | (Type::Array(_, 1), Type::Array(ElemType::Object, 1))
                | (Type::MapEntry(_, _), Type::Builtin(BuiltinClass::MapEntry))
                | (Type::Builtin(BuiltinClass::MapEntry), Type::MapEntry(_, _))
                | (Type::MapEntry(_, _), Type::MapEntry(_, _))
        ) || functional::is_assignable(from, to)
            || self.same_generic(from, to)
        {
            return true;
        }
        if let Type::Class(cid) = from {
            if let Some((ty, _)) = self.functional_type_of(cid) {
                if self.functional_fits(ty, to) {
                    return true;
                }
            }
        }
        if is_raw_collection_array(from, to) {
            return true;
        }
        if let (Type::Array(ElemType::Class(sub), d1), Type::Array(ElemType::Class(sup), d2)) = (from, to) {
            return d1 == d2 && self.is_subclass(sub, sup);
        }
        if let (Type::List(ElemType::Class(sub)), Type::List(ElemType::Class(sup))) = (from, to) {
            return self.is_subclass(sub, sup);
        }
        if let (Type::Class(sub), Type::Class(sup)) = (from, to) {
            return self.is_subclass(sub, sup);
        }
        self.throwable_fits(from, to)
    }

    fn format_type(&self, ty: Type) -> String {
        ty.display_name()
    }

    fn lookup_class_field(&self, cid: u16, name: &str) -> Option<FieldInfo> {
        self.classes
            .get(cid as usize)?
            .fields
            .iter()
            .rev()
            .find(|f| f.name == name)
            .cloned()
    }

    fn lookup_current_class_field(&self, name: &str) -> Option<(u16, FieldInfo)> {
        let cid = self.current_class?;
        let finfo = self.lookup_class_field(cid, name)?;
        Some((cid, finfo))
    }

    fn lookup_global_or_static_field(&self, name: &str) -> Option<GlobalVar> {
        if let Some(cid) = self.current_class {
            if let Some(g) = self.find_static_field(cid, name) {
                return Some(g);
            }
        }
        if let Some(&g) = self.globals.get(name) {
            return Some(g);
        }
        // Fallback: check static fields of any single-file class (e.g. Main class static fields accessed from main())
        for cls in &self.classes {
            if let Some(&g) = cls.static_fields.get(name) {
                return Some(g);
            }
        }
        None
    }

    /// `Map.get(Object)` や `List.contains(Object)` の引数。
    /// 引数の型は Object なので、int を Long のキーに合わせて変換したりはしない
    fn coerce_lookup_arg(&mut self, arg: TypedExpr, elem_ty: Type, span: Span, context: &str) -> TypedExpr {
        if arg.ty.is_numeric() && elem_ty.is_numeric() {
            return arg;
        }
        // 引数は Object なので、要素と違う型の値も渡せる（見つからないだけ）。ラムダ式は渡せない
        let is_value = type_to_elem_opt(arg.ty).is_some() && self.expected_lambda_signature(Some(arg.ty)).is_none();
        if is_value && !self.is_assignable(arg.ty, elem_ty) {
            return arg;
        }
        self.coerce_element(arg, elem_ty, span, context)
    }

    /// コレクションの要素への代入。要素は `Integer` などの参照型なので、null も入る
    fn coerce_element(&mut self, arg: TypedExpr, elem_ty: Type, span: Span, context: &str) -> TypedExpr {
        if arg.ty == Type::Null || self.rejects_primitive(&arg, elem_ty, span, context) {
            return arg;
        }
        self.coerce_for_assignment(arg, elem_ty, span, context)
    }

    /// 関数型インターフェースの引数。`DoubleFunction` なども `Function` と同じ型で表しているので、
    /// 基本型どうしの変換は止めない
    fn coerce_for_function(&mut self, arg: TypedExpr, param: Type, span: Span, context: &str) -> TypedExpr {
        if arg.ty == Type::Null {
            return arg;
        }
        self.coerce_for_assignment(arg, param, span, context)
    }

    fn coerce_for_assignment(
        &mut self,
        expr: TypedExpr,
        target: Type,
        span: Span,
        context: &str,
    ) -> TypedExpr {
        if expr.ty == Type::Error || target == Type::Error {
            return expr;
        }
        let mut expr = expr;
        if let (TypedExprKind::LocalGet(slot), Type::Stream(_)) = (&expr.kind, expr.ty) {
            let slot = *slot;
            expr.kind = if context == "return 文" {
                TypedExprKind::TakeStream(slot)
            } else {
                TypedExprKind::ShareStream(slot)
            };
        }
        if expr.ty == target
            || (target == Type::Object && expr.ty != Type::Void)
            || (expr.ty == Type::Any && target != Type::Void)
            || (target == Type::Any && expr.ty != Type::Void)
        {
            return expr;
        }
        if matches!(
            (expr.ty, target),
            (Type::List(ElemType::Object), Type::List(_))
                | (Type::List(_), Type::List(ElemType::Object))
                | (Type::Set(ElemType::Object), Type::Set(_))
                | (Type::Set(_), Type::Set(ElemType::Object))
                | (Type::Map(ElemType::Object, ElemType::Object), Type::Map(_, _))
                | (Type::Map(_, _), Type::Map(ElemType::Object, ElemType::Object))
                | (Type::Optional(ElemType::Object), Type::Optional(_))
                | (Type::Optional(_), Type::Optional(ElemType::Object))
                | (Type::MapEntry(_, _), Type::Builtin(BuiltinClass::MapEntry))
                | (Type::Builtin(BuiltinClass::MapEntry), Type::MapEntry(_, _))
                | (Type::MapEntry(_, _), Type::MapEntry(_, _))
                | (Type::List(ElemType::Int), Type::List(ElemType::Double))
                | (Type::Array(_, 1), Type::Array(ElemType::Object, 1))
        ) || functional::is_assignable(expr.ty, target)
            || self.same_generic(expr.ty, target)
            || self.fits_prelude(expr.ty, target)
            || self.backing_fits(expr.ty, target)
            || matches!((expr.ty, target), (Type::Builtin(a), Type::Builtin(b)) if a.parent() == Some(b))
        {
            return expr;
        }
        if let (Type::Optional(_), Type::Builtin(_)) = (expr.ty, target) {
            let converted = to_primitive_optional(expr.clone());
            if converted.ty == target {
                return converted;
            }
        }
        let expr = match self.to_functional(expr, target) {
            Ok(bound) => return bound,
            Err(expr) => expr,
        };
        if is_raw_collection_array(expr.ty, target) {
            return expr;
        }
        if let (Type::Array(ElemType::Class(sub), d1), Type::Array(ElemType::Class(sup), d2)) = (expr.ty, target) {
            if d1 == d2 && self.is_subclass(sub, sup) {
                return expr;
            }
        }
        if let (Type::List(ElemType::Class(sub)), Type::List(ElemType::Class(sup))) = (expr.ty, target) {
            if self.is_subclass(sub, sup) {
                return expr;
            }
        }
        if let (Type::Class(sub), Type::Class(sup)) = (expr.ty, target) {
            if self.is_subclass(sub, sup) {
                return expr;
            }
        }
        if self.throwable_fits(expr.ty, target) {
            return expr;
        }
        if target == Type::Char {
            if let Some(n) = self.const_value(&expr) {
                if (0..=65535).contains(&n) {
                    return TypedExpr {
                        kind: TypedExprKind::CharLit(n as u16),
                        ty: Type::Char,
                        line: expr.line,
                    };
                }
            }
        }
        if matches!(
            (expr.ty, target),
            (Type::Int, Type::Long | Type::Float | Type::Double)
                | (Type::Long, Type::Float | Type::Double)
                | (Type::Float, Type::Double)
                | (Type::Char, Type::Int | Type::Long | Type::Float | Type::Double)
        ) {
            return convert_numeric(expr, target);
        }
        if expr.ty == Type::Null && target.is_reference() {
            return expr;
        }
        self.error(
            format!(
                "型が一致しません。{} には {} 型が必要ですが、{} 型が渡されました",
                context,
                self.format_type(target),
                self.format_type(expr.ty)
            ),
            span,
        );
        expr
    }

    /// 自作例外が（間接的に）継承している組み込み例外の名前
    fn exception_root(&self, cid: u16) -> Option<&str> {
        let mut cur = Some(cid);
        for _ in 0..64 {
            let info = self.classes.get(cur? as usize)?;
            if let Some(sup) = &info.super_exception {
                return Some(sup);
            }
            cur = info.parent;
        }
        None
    }

    /// 例外（またはその配列やコレクション）`from` を、組み込み例外 `to` として扱えるか
    fn throwable_fits(&self, from: Type, to: Type) -> bool {
        match (from, to) {
            (Type::List(a), Type::List(b)) | (Type::Collection(a), Type::Collection(b)) | (Type::Set(a), Type::Set(b)) => {
                return self.throwable_fits(a.to_type(), b.to_type());
            }
            (Type::Array(a, d), Type::Array(b, e)) if d == e => {
                return self.throwable_fits(a.to_type(), b.to_type());
            }
            _ => {}
        }
        let Type::Exception(i) = to else { return false };
        match from {
            Type::Exception(_) => from.is_assignable_to(to),
            Type::Class(cid) => self
                .exception_root(cid)
                .is_some_and(|root| exceptions::is_subtype(root, exceptions::BUILTIN_EXCEPTIONS[i as usize].name)),
            _ => false,
        }
    }

    fn is_throwable_type(&self, ty: Type) -> bool {
        match ty {
            Type::Exception(_) => true,
            Type::Class(cid) => self.exception_root(cid).is_some(),
            _ => false,
        }
    }

    /// `Throwable` の引数なしメソッドの呼び出し（`is_super` なら、自作例外でのオーバーライドを無視する）
    fn throwable_method_call(&self, receiver: &TypedExpr, name: &str, is_super: bool) -> Option<TypedExpr> {
        let line = receiver.line;
        let native = |native_name: &str, args: Vec<TypedExpr>, ty: Type| TypedExpr {
            kind: TypedExprKind::CallNative {
                name: native_name.to_string(),
                args,
            },
            ty,
            line,
        };
        let recv = receiver.clone();
        let is_syntax_error = !is_super && Type::exception("PatternSyntaxException") == Some(receiver.ty);
        Some(match name {
            "getMessage" | "getLocalizedMessage" if is_super => {
                native("Exception::superGetMessage", vec![recv], Type::String)
            }
            "getLocalizedMessage" => native("Exception::getLocalizedMessage", vec![recv], Type::String),
            "getMessage" => native("Exception::getMessage", vec![recv], Type::String),
            "getCause" => native("Exception::getCause", vec![recv], Type::THROWABLE),
            "getClass" => native("Object::getClass", vec![recv], Type::Builtin(BuiltinClass::Class)),
            "toString" if is_super => native("Exception::superToString", vec![recv], Type::String),
            "toString" => TypedExpr {
                kind: TypedExprKind::ToString(Box::new(recv)),
                ty: Type::String,
                line,
            },
            "getDescription" | "getPattern" if is_syntax_error => native(&format!("PatternSyntaxException::{name}"), vec![recv], Type::String),
            "getIndex" if is_syntax_error => native("PatternSyntaxException::getIndex", vec![recv], Type::Int),
            "printStackTrace" if !is_super => native("Exception::printStackTrace", vec![recv], Type::Void),
            "printStackTrace" => {
                let text = TypedExpr {
                    kind: TypedExprKind::ToString(Box::new(recv)),
                    ty: Type::String,
                    line,
                };
                native("System.err::println", vec![text], Type::Void)
            }
            _ => return None,
        })
    }

    /// 組み込み例外を直接継承するクラスの `super(...)`
    fn analyze_exception_super_call(&mut self, cid: u16, args: &[Expr], span: Span) -> TypedExpr {
        let line = span.line;
        let mut typed: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
        if typed.iter().any(|a| a.ty == Type::Error) {
            return error_typed_expr(line);
        }
        let takes_any = self.classes[cid as usize].super_exception.as_deref() == Some("AssertionError");
        let is_message = |ty: Type| matches!(ty, Type::String | Type::Null | Type::Any) || takes_any;
        let name = match typed.as_slice() {
            [] => "Exception::init",
            [cause] if self.is_throwable_type(cause.ty) => "Exception::initFromCause",
            [m] if is_message(m.ty) => "Exception::init",
            [m, c] if is_message(m.ty) && (self.is_throwable_type(c.ty) || c.ty == Type::Null) => "Exception::init",
            _ => {
                self.error("引数に一致する親クラスのコンストラクタ super(...) が見つかりません", span);
                return error_typed_expr(line);
            }
        };
        if name == "Exception::init" && !typed.is_empty() && typed[0].ty != Type::Null {
            typed[0] = to_string_if_needed(typed[0].clone());
        }
        typed.insert(
            0,
            TypedExpr {
                kind: TypedExprKind::LocalGet(0),
                ty: Type::Class(cid),
                line,
            },
        );
        TypedExpr {
            kind: TypedExprKind::CallNative {
                name: name.to_string(),
                args: typed,
            },
            ty: Type::Void,
            line,
        }
    }

    fn is_checked_exception(&self, ex_name: &str) -> bool {
        let root = self.class_name_to_id.get(ex_name).and_then(|&cid| self.exception_root(cid));
        exceptions::is_checked(root.unwrap_or(ex_name))
    }

    fn exception_is_subtype_of(&self, thrown: &str, handled: &str) -> bool {
        let mut cur = self.class_name_to_id.get(thrown).copied();
        if cur.is_none() {
            return exceptions::is_subtype(thrown, handled);
        }
        for _ in 0..64 {
            let Some(info) = cur.and_then(|id| self.classes.get(id as usize)) else {
                break;
            };
            if info.name == handled {
                return true;
            }
            if let Some(sup) = &info.super_exception {
                return exceptions::is_subtype(sup, handled);
            }
            cur = info.parent;
        }
        false
    }

    fn is_exception_handled(&self, thrown: &str) -> bool {
        if !self.is_checked_exception(thrown) {
            return true;
        }
        for frame in self.handled_exceptions.iter().rev() {
            for handled in frame {
                if self.exception_is_subtype_of(thrown, handled) {
                    return true;
                }
            }
        }
        false
    }

    fn note_thrown(&mut self, ex_name: &str) {
        if let Some(top) = self.thrown_exceptions.last_mut() {
            top.push(ex_name.to_string());
        }
    }

    /// `throws E` の E のような、呼び出しごとに決まる型パラメータか
    fn is_thrown_type_param(&self, name: &str) -> bool {
        !is_builtin_exception_name(name)
            && !self.class_name_to_id.contains_key(name)
            && !name.ends_with("Exception")
            && !name.ends_with("Error")
    }

    /// 例外の型なら、そのクラスの名前
    fn exception_name(&self, ty: Type) -> Option<String> {
        match ty {
            Type::Exception(i) => Some(exceptions::BUILTIN_EXCEPTIONS[i as usize].name.to_string()),
            Type::Class(cid) if self.exception_root(cid).is_some() => {
                Some(self.classes[self.origin(cid) as usize].name.clone())
            }
            _ => None,
        }
    }

    fn check_thrown_exception(&mut self, ex_name: &str, span: Span) {
        // 型が分からない型パラメータなら、どの例外もありうるとみなす
        if self.is_thrown_type_param(ex_name) {
            self.note_thrown("Throwable");
            return;
        }
        self.note_thrown(ex_name);
        if !self.is_exception_handled(ex_name) {
            self.error(
                format!(
                    "未処理の検査例外 '{}' です。try-catch で捕捉するか、メソッドに throws {} を宣言してください",
                    ex_name, ex_name
                ),
                span,
            );
        }
    }

    fn alloc_boxed_group(&mut self) -> u32 {
        let g = self.next_boxed_group;
        self.next_boxed_group = self.next_boxed_group.wrapping_add(1);
        g
    }

    fn boxed_int_group_of(&self, expr: &TypedExpr) -> Option<Option<u32>> {
        match &expr.kind {
            TypedExprKind::LocalGet(slot) => {
                for scope in self.scopes.iter().rev() {
                    for lv in scope.values() {
                        if lv.slot == *slot {
                            return lv.boxed_int_group.map(Some);
                        }
                    }
                }
                None
            }
            TypedExprKind::CallNative { name, .. } if name == "Integer::valueOf" => Some(None),
            _ => None,
        }
    }

    fn class_object(&self, name: String, line: u32) -> TypedExpr {
        let name = TypedExpr { kind: TypedExprKind::StringLit(name), ty: Type::String, line };
        TypedExpr {
            kind: TypedExprKind::CallNative { name: "Class::of".to_string(), args: vec![name] },
            ty: Type::Builtin(BuiltinClass::Class),
            line,
        }
    }

    /// 文字列の連結に使える定数式なら、その文字列表現
    fn constant_text(&self, expr: &TypedExpr) -> Option<String> {
        match &expr.kind {
            TypedExprKind::StringLit(s) => Some(s.clone()),
            TypedExprKind::IntLit(n) => Some(n.to_string()),
            TypedExprKind::LongLit(n) => Some(n.to_string()),
            TypedExprKind::BoolLit(b) => Some(b.to_string()),
            TypedExprKind::ConvertNum { expr, to: Type::Long, .. } if matches!(expr.kind, TypedExprKind::IntLit(_)) => {
                self.constant_text(expr)
            }
            TypedExprKind::CharLit(c) => char::from_u32(u32::from(*c)).map(String::from),
            TypedExprKind::LocalGet(slot) => {
                let mut vars = self.scopes.iter().rev().flat_map(|s| s.values());
                let id = vars.find(|v| v.slot == *slot)?.constant?;
                self.constants.get(id as usize).cloned()
            }
            TypedExprKind::GlobalGet(slot) => self.static_constants.get(slot).cloned(),
            _ if expr.ty == Type::Int => self.const_value(expr).map(|n| n.to_string()),
            _ => None,
        }
    }

    /// `static final` の初期値が定数なら、その文字列表現
    fn literal_text(init: &Expr) -> Option<String> {
        match &init.kind {
            ExprKind::StringLit(s) => Some(s.clone()),
            ExprKind::IntLit(n) => Some(n.to_string()),
            ExprKind::BoolLit(b) => Some(b.to_string()),
            _ => None,
        }
    }

    /// `LinkedHashMap` を継承したクラスの `super(16, 0.75f, true)`。内部に持つ Map を作り直す
    fn reset_backing(&mut self, cid: u16, init: &Expr, access_order: Option<&Expr>, span: Span) -> TypedExpr {
        let this = Box::new(Expr { kind: ExprKind::This, span });
        let mut collection = self.backing_inits.get(&self.origin(cid)).cloned().unwrap_or(ExprKind::NullLit);
        match &mut collection {
            ExprKind::NewList { init: i, .. } | ExprKind::NewSet { init: i, .. } => *i = Some(Box::new(init.clone())),
            ExprKind::NewMap { init: i, access_order: order, .. } => {
                *i = Some(Box::new(init.clone()));
                *order = access_order.cloned().map(Box::new);
            }
            _ => {}
        }
        let assign = ExprKind::FieldAssign {
            target: this,
            name: "__backing".to_string(),
            op: AssignOp::Assign,
            value: Box::new(Expr { kind: collection, span }),
        };
        let mut assigned = self.analyze_expr(&Expr { kind: assign, span });
        assigned.line = span.line;
        assigned
    }

    fn analyze_simple_static(
        &mut self,
        class_name: &str,
        method: &str,
        args: &[Expr],
        params: &[Type],
        ret: Type,
        span: Span,
    ) -> TypedExpr {
        let mut typed = Vec::new();
        let mut native = format!("{class_name}::{method}");
        for (arg, &param) in args.iter().zip(params) {
            let value = self.analyze_expr(arg);
            // `Short.valueOf("12")`
            if method == "valueOf" && value.ty == Type::String {
                native = format!("{class_name}::parse{class_name}");
                typed.push(value);
                continue;
            }
            typed.push(self.coerce_to_primitive(value, param, arg.span, &format!("{class_name}.{method} の引数")));
        }
        TypedExpr { kind: TypedExprKind::CallNative { name: native, args: typed }, ty: ret, line: span.line }
    }

    /// `toArray()`・`toArray(new T[0])`・`toArray(T[]::new)`
    fn analyze_to_array(&mut self, receiver: TypedExpr, elem: ElemType, args: &[Expr], span: Span) -> TypedExpr {
        let from_stream = matches!(receiver.ty, Type::Stream(_));
        let of_elem = match elem.to_type() {
            Type::Array(e, d) => Type::Array(e, d + 1),
            _ => Type::Array(elem, 1),
        };
        let mut call_args = vec![receiver];
        let ty = match args {
            [] if from_stream => of_elem,
            [] => Type::Array(ElemType::Object, 1),
            [arg] if matches!(arg.kind, ExprKind::MethodRef { .. }) => {
                if let ExprKind::MethodRef { target, method, .. } = &arg.kind {
                    if method != "new" || !target.last().is_some_and(|t| t.ends_with("[]")) {
                        self.error("toArray には 'String[]::new' のような配列のコンストラクタを渡してください", arg.span);
                    } else if target.last().is_some_and(|t| t == "Object[]") {
                        return self.to_array_call(call_args, Type::Array(ElemType::Object, 1), true, span);
                    }
                }
                of_elem
            }
            [arg] if matches!(arg.kind, ExprKind::Lambda { .. }) => {
                let int_to_any = Type::Function(ElemType::Int, ElemType::Object);
                match self.analyze_expr_with_expected(arg, Some(int_to_any)).ty {
                    Type::Function(_, r) if r.to_type().is_array() => r.to_type(),
                    _ => of_elem,
                }
            }
            [arg] if !from_stream => {
                let array = self.analyze_expr(arg);
                let ty = array.ty;
                let accepts = ty.array_element_type().is_some_and(|t| {
                    t == Type::Object || self.is_assignable(elem.to_type(), t) || self.is_assignable(t, elem.to_type())
                });
                if !accepts && ty != Type::Error {
                    let (shown, wanted) = (self.format_type(ty), self.format_type(of_elem));
                    self.error(format!("toArray には {wanted} 型の配列を渡す必要があります（実際は {shown} 型です）"), arg.span);
                }
                call_args.push(array);
                ty
            }
            _ => {
                self.error("toArray の引数が正しくありません", span);
                Type::Error
            }
        };
        self.to_array_call(call_args, ty, !args.is_empty(), span)
    }

    fn to_array_call(&self, args: Vec<TypedExpr>, ty: Type, has_generator: bool, span: Span) -> TypedExpr {
        let owner = if matches!(args[0].ty, Type::Stream(_)) { "Stream" } else { "List" };
        // `toArray(Integer[]::new)` と `List` の結果は、参照型の配列
        let is_boxed = has_generator || owner == "List";
        let kind = match is_boxed {
            true => Some(ArrayKind::Boxed),
            false => Some(ArrayKind::Primitive).filter(|_| is_primitive_stream(&args[0])),
        };
        let array_type = self.array_type(ty, kind, 32);
        Self::tag_array(TypedExpr { kind: TypedExprKind::CallNative { name: format!("{owner}::toArray"), args }, ty, line: span.line }, array_type)
    }

    /// `Map.entry(k, v)` と `new AbstractMap.SimpleEntry<>(k, v)`
    fn analyze_new_entry(
        &mut self,
        args: &[Expr],
        type_args: &[TypeAnn],
        is_immutable: bool,
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let declared = match (type_args, expected) {
            ([k, v], _) => Some((self.resolve_type_arg(k, span), self.resolve_type_arg(v, span))),
            (_, Some(Type::MapEntry(k, v))) => Some((k.to_elem().to_type(), v.to_elem().to_type())),
            _ => None,
        };
        let mut typed = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let target = declared.map(|(k, v)| if i == 0 { k } else { v });
            let te = self.analyze_expr_with_expected(arg, target);
            typed.push(match target {
                Some(t) if te.ty != Type::Null => self.coerce_for_assignment(te, t, arg.span, "Map.Entry の値"),
                _ => te,
            });
        }
        let simple = |t: Type| type_to_elem_opt(t).unwrap_or(ElemType::Object).to_simple();
        let (k, v) = declared.unwrap_or((typed[0].ty, typed[1].ty));
        typed.push(TypedExpr { kind: TypedExprKind::BoolLit(is_immutable), ty: Type::Boolean, line });
        TypedExpr {
            kind: TypedExprKind::CallNative { name: "Map.Entry::new".to_string(), args: typed },
            ty: Type::MapEntry(simple(k), simple(v)),
            line,
        }
    }

    /// `valueOf` の例外メッセージのクラス名を、JDK と同じ `Main.Color` の形にする
    fn enum_constant_message(&self, text: &str) -> Option<String> {
        let name = text.strip_prefix("No enum constant ")?.strip_suffix('.')?;
        let class = &self.classes[self.current_class? as usize];
        (class.is_enum && class.name == name)
            .then(|| format!("No enum constant {}.", class.jvm_name.replace('$', ".")))
    }

    /// コレクションから取り出した `Integer`。取り出すたびに同じオブジェクトとは限らない
    fn is_boxed_int_element(expr: &TypedExpr) -> bool {
        expr.ty == Type::Int
            && match &expr.kind {
                TypedExprKind::CallBuiltin { builtin, .. } => {
                    matches!(builtin, BuiltinId::ListGet | BuiltinId::MapGet | BuiltinId::MapGetOrDefault)
                }
                TypedExprKind::CallNative { name, .. } => {
                    matches!(name.as_str(), "List::getFirst" | "List::getLast" | "Map.Entry::getKey" | "Map.Entry::getValue")
                }
                _ => false,
            }
    }

    fn is_boxed_var_expr(&self, expr: &TypedExpr) -> bool {
        if let TypedExprKind::LocalGet(slot) = &expr.kind {
            for scope in self.scopes.iter().rev() {
                for lv in scope.values() {
                    if lv.slot == *slot {
                        return lv.is_boxed;
                    }
                }
            }
        }
        false
    }

    fn may_be_null_boxed(&self, expr: &TypedExpr) -> bool {
        match &expr.kind {
            TypedExprKind::IntLit(_)
            | TypedExprKind::LongLit(_)
            | TypedExprKind::FloatLit(_)
            | TypedExprKind::DoubleLit(_)
            | TypedExprKind::CharLit(_)
            | TypedExprKind::BoolLit(_)
            | TypedExprKind::Unary { .. }
            | TypedExprKind::Binary { .. }
            | TypedExprKind::ArrayLen(_)
            | TypedExprKind::Update { .. }
            | TypedExprKind::CompoundAssign { .. }
            | TypedExprKind::IntToDouble(_)
            | TypedExprKind::DoubleToInt(_)
            | TypedExprKind::ConvertNum { .. }
            | TypedExprKind::IntToByte(_)
            | TypedExprKind::IntToShort(_)
            | TypedExprKind::CharToInt(_)
            | TypedExprKind::IntToChar(_)
            | TypedExprKind::UnboxCheck(_) => false,
            TypedExprKind::LocalGet(_) => self.is_boxed_var_expr(expr),
            _ => true,
        }
    }

    fn format_array_jvm_prefix(&self, elem: ElemType, dims: u8) -> String {
        let mut s = String::new();
        for _ in 0..dims {
            s.push('[');
        }
        match elem {
            ElemType::Int => s.push('I'),
            ElemType::Long => s.push('J'),
            ElemType::Float => s.push('F'),
            ElemType::Double => s.push('D'),
            ElemType::Char => s.push('C'),
            ElemType::Boolean => s.push('Z'),
            ElemType::String => s.push_str("Ljava.lang.String;"),
            ElemType::Class(id) => {
                let name = self
                    .classes
                    .get(id as usize)
                    .map(|c| c.jvm_name.as_str())
                    .unwrap_or("java.lang.Object");
                s.push('L');
                s.push_str(name);
                s.push(';');
            }
            _ => s.push_str("Ljava.lang.Object;"),
        }
        s
    }

    fn resolve_elem_types(&mut self, anns: &[TypeAnn], span: Span) -> Vec<ElemType> {
        anns.iter()
            .map(|a| self.resolve_elem_type(a, span).unwrap_or(ElemType::Object))
            .collect()
    }

    fn resolve_elem_type(&mut self, ann: &TypeAnn, span: Span) -> Option<ElemType> {
        match ann {
            TypeAnn::Int | TypeAnn::BoxedInt | TypeAnn::Short | TypeAnn::BoxedShort | TypeAnn::Byte | TypeAnn::BoxedByte => Some(ElemType::Int),
            TypeAnn::Long | TypeAnn::BoxedLong => Some(ElemType::Long),
            TypeAnn::Float | TypeAnn::BoxedFloat => Some(ElemType::Float),
            TypeAnn::Double | TypeAnn::BoxedDouble => Some(ElemType::Double),
            TypeAnn::Char | TypeAnn::BoxedChar => Some(ElemType::Char),
            TypeAnn::Boolean | TypeAnn::BoxedBoolean => Some(ElemType::Boolean),
            TypeAnn::String => Some(ElemType::String),
            TypeAnn::Runnable => Some(ElemType::Runnable),
            TypeAnn::Supplier => Some(ElemType::Supplier(SimpleElemType::Object)),
            TypeAnn::Predicate => Some(ElemType::Predicate(SimpleElemType::Object)),
            TypeAnn::Consumer => Some(ElemType::Consumer(SimpleElemType::Object)),
            TypeAnn::Function => Some(ElemType::Function(SimpleElemType::Object, SimpleElemType::Object)),
            TypeAnn::Comparator => Some(ElemType::Comparator(SimpleElemType::Object)),
            TypeAnn::Parameterized(base, sub_args) => {
                let ty = self.resolve_type_ref(
                    &TypeRef { base: base.as_ref().clone(), dims: 0, type_args: sub_args.clone() },
                    span,
                    false,
                    false,
                );
                ElemType::from_type(ty)
            }
            TypeAnn::Array(inner, dims) => {
                let elem = self.resolve_elem_type(inner, span)?;
                ElemType::from_type(Type::Array(elem, *dims))
            }
            TypeAnn::Optional
            | TypeAnn::StringBuilder
            | TypeAnn::BiFunction
            | TypeAnn::UnaryOperator
            | TypeAnn::BinaryOperator => {
                let ty = self.resolve_type_ref(&TypeRef::scalar(ann.clone()), span, false, false);
                ElemType::from_type(ty)
            }
            TypeAnn::List => Some(ElemType::List(SimpleElemType::Object)),
            TypeAnn::Collection => ElemType::from_type(Type::Collection(ElemType::Object)),
            TypeAnn::Set => Some(ElemType::Set(SimpleElemType::Object)),
            TypeAnn::Map => Some(ElemType::Map(SimpleElemType::Object, SimpleElemType::Object)),
            TypeAnn::Object | TypeAnn::Stream | TypeAnn::SuperOf(_) => Some(ElemType::Object),
            TypeAnn::Named(name) if self.is_object_like(name) => Some(ElemType::Object),
            TypeAnn::Named(name) if name == "CharSequence" => Some(ElemType::String),
            TypeAnn::Named(name) => {
                if let Some(tp_ty) = self.lookup_type_param(name) {
                    Some(type_to_elem_opt(tp_ty).unwrap_or(ElemType::Object))
                } else {
                    match self.class_name_to_id.get(name).copied() {
                        Some(id) => Some(ElemType::Class(id)),
                        None => {
                            if let Some(bc) = BuiltinClass::from_name(name) {
                                Some(ElemType::Builtin(bc))
                            } else if let Some(ty) = Type::exception(name) {
                                ElemType::from_type(ty)
                            } else if let Some(ty) = functional::resolve(name, &[]) {
                                Some(type_to_elem_opt(ty).unwrap_or(ElemType::Object))
                            } else {
                                self.error(format!("未定義の型 '{}' です", name), span);
                                None
                            }
                        }
                    }
                }
            }
            _ => {
                self.error("配列・List の要素型として指定できない型です", span);
                None
            }
        }
    }

    fn resolve_type_ref(
        &mut self,
        tr: &TypeRef,
        span: Span,
        allow_void: bool,
        allow_var: bool,
    ) -> Type {
        if !self.check_type_arg_count(tr, span) {
            return Type::Error;
        }
        if (1..=2).contains(&tr.dims)
            && matches!(
                tr.base,
                TypeAnn::Runnable
                    | TypeAnn::Supplier
                    | TypeAnn::Predicate
                    | TypeAnn::Consumer
                    | TypeAnn::Function
                    | TypeAnn::Comparator
                    | TypeAnn::List
                    | TypeAnn::Set
                    | TypeAnn::Map
            )
        {
            let elem = TypeAnn::Parameterized(Box::new(tr.base.clone()), tr.type_args.clone());
            let elem = match tr.base {
                TypeAnn::Runnable => Some(ElemType::Runnable),
                _ => self.resolve_elem_type(&elem, span),
            };
            return elem.map_or(Type::Error, |e| Type::Array(e, tr.dims));
        }
        if tr.base == TypeAnn::Collection {
            let elem = match tr.type_args.first() {
                Some(inner) => self.resolve_elem_type(inner, span),
                None => Some(ElemType::Object),
            };
            elem.map_or(Type::Error, Type::Collection)
        } else if tr.base == TypeAnn::List {
            if tr.dims > 0 {
                self.error("List の配列型は未対応です", span);
                return Type::Error;
            }
            match tr.type_args.first() {
                Some(inner) => match self.resolve_elem_type(inner, span) {
                    Some(e) => Type::List(e),
                    None => Type::Error,
                },
                None => Type::List(ElemType::Object),
            }
        } else if tr.base == TypeAnn::Set {
            if tr.dims > 0 {
                self.error("Set の配列型は未対応です", span);
                return Type::Error;
            }
            match tr.type_args.first() {
                Some(inner) => match self.resolve_elem_type(inner, span) {
                    Some(e) => Type::Set(e),
                    None => Type::Error,
                },
                None => Type::Set(ElemType::Object),
            }
        } else if tr.dims == 0
            && matches!(tr.base, TypeAnn::Named(ref n)
                if matches!(n.as_str(), "Map.Entry" | "Entry" | "SimpleEntry" | "SimpleImmutableEntry")
                    && !self.class_name_to_id.contains_key(n))
        {
            if tr.type_args.len() == 2 {
                let k = self
                    .resolve_elem_type(&tr.type_args[0], span)
                    .map(|e| e.to_simple())
                    .unwrap_or(SimpleElemType::Object);
                let v = self
                    .resolve_elem_type(&tr.type_args[1], span)
                    .map(|e| e.to_simple())
                    .unwrap_or(SimpleElemType::Object);
                Type::MapEntry(k, v)
            } else {
                Type::Builtin(BuiltinClass::MapEntry)
            }
        } else if tr.base == TypeAnn::Map {
            if tr.dims > 0 {
                self.error("Map の配列型は未対応です", span);
                return Type::Error;
            }
            if tr.type_args.is_empty() {
                return Type::Map(ElemType::Object, ElemType::Object);
            }
            if tr.type_args.len() != 2 {
                self.error("Map / HashMap にはキー型と値型（例: Map<String, Integer>）を指定してください", span);
                return Type::Error;
            }
            match (
                self.resolve_elem_type(&tr.type_args[0], span),
                self.resolve_elem_type(&tr.type_args[1], span),
            ) {
                (Some(k), Some(v)) => Type::Map(k, v),
                _ => Type::Error,
            }
        } else if tr.base == TypeAnn::Optional {
            let elem = tr
                .type_args
                .first()
                .and_then(|a| self.resolve_elem_type(a, span))
                .unwrap_or(ElemType::Object);
            Type::Optional(elem)
        } else if tr.base == TypeAnn::Stream {
            let elem = tr
                .type_args
                .first()
                .and_then(|a| self.resolve_elem_type(a, span))
                .unwrap_or(ElemType::Int);
            Type::Stream(elem)
        } else if tr.base == TypeAnn::Predicate {
            match tr.type_args.first().and_then(|a| self.resolve_elem_type(a, span)) {
                Some(t) => Type::Predicate(t),
                None => Type::Predicate(ElemType::Object),
            }
        } else if tr.base == TypeAnn::Function {
            let a = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            let r = tr.type_args.get(1).and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::Function(a, r)
        } else if tr.base == TypeAnn::UnaryOperator {
            let t = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::Function(t, t)
        } else if tr.base == TypeAnn::BiFunction {
            let a = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            let b = tr.type_args.get(1).and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            let r = tr.type_args.get(2).and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::BiFunction(a, b, r)
        } else if tr.base == TypeAnn::BinaryOperator {
            let t = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::BiFunction(t, t, t)
        } else if tr.base == TypeAnn::Consumer {
            let t = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::Consumer(t)
        } else if tr.base == TypeAnn::Supplier {
            let t = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::Supplier(t)
        } else if tr.base == TypeAnn::Comparator {
            let t = tr.type_args.first().and_then(|x| self.resolve_elem_type(x, span)).unwrap_or(ElemType::Object);
            Type::Comparator(t)
        } else if tr.base == TypeAnn::Runnable {
            Type::Runnable
        } else if let (0, TypeAnn::Named(name), true) = (tr.dims, &tr.base, functional::method_of(match &tr.base {
            TypeAnn::Named(n) if !self.class_name_to_id.contains_key(n) && self.lookup_type_param(n).is_none() => n,
            _ => "",
        }).is_some()) {
            let args = self.resolve_elem_types(&tr.type_args, span);
            functional::resolve(name, &args).unwrap_or(Type::Error)
        } else if let (0, TypeAnn::Named(name), false) = (tr.dims, &tr.base, tr.type_args.is_empty()) {
            let base = self.resolve_type_ann(&TypeAnn::Named(name.clone()), span, allow_void, allow_var);
            match base {
                Type::Class(cid) => {
                    let args: Vec<Type> = tr.type_args.iter().map(|a| self.resolve_type_arg(a, span)).collect();
                    self.check_bounds(cid, &args, false, span);
                    Type::Class(self.instantiate(cid, args))
                }
                other => other,
            }
        } else if tr.dims == 0 {
            self.resolve_type_ann(&tr.base, span, allow_void, allow_var)
        } else {
            match self.resolve_elem_type(&tr.base, span) {
                Some(elem) => Type::Array(elem, tr.dims),
                None => Type::Error,
            }
        }
    }

    fn resolve_type_ann(
        &mut self,
        ann: &TypeAnn,
        span: Span,
        allow_void: bool,
        allow_var: bool,
    ) -> Type {
        match ann {
            TypeAnn::Int | TypeAnn::BoxedInt | TypeAnn::Short | TypeAnn::BoxedShort | TypeAnn::Byte | TypeAnn::BoxedByte => Type::Int,
            TypeAnn::Long | TypeAnn::BoxedLong => Type::Long,
            TypeAnn::Float | TypeAnn::BoxedFloat => Type::Float,
            TypeAnn::Double | TypeAnn::BoxedDouble => Type::Double,
            TypeAnn::Char => Type::Char,
            TypeAnn::BoxedChar => {
                if let Some(&cid) = self.class_name_to_id.get("Character") {
                    Type::Class(cid)
                } else {
                    Type::Char
                }
            }
            TypeAnn::Boolean | TypeAnn::BoxedBoolean => Type::Boolean,
            TypeAnn::String => Type::String,
            TypeAnn::StringBuilder => Type::StringBuilder,
            TypeAnn::Object | TypeAnn::SuperOf(_) => Type::Object,
            TypeAnn::Named(name) if self.is_object_like(name) => Type::Object,
            TypeAnn::Named(name) if name == "CharSequence" => Type::String,
            TypeAnn::Named(name) => {
                if let Some(tp_ty) = self.lookup_type_param(name) {
                    tp_ty
                } else {
                    match self.class_name_to_id.get(name).copied() {
                        Some(id) => Type::Class(id),
                        None => {
                            if let Some(bc) = BuiltinClass::from_name(name) {
                                Type::Builtin(bc)
                            } else if let Some(ty) = Type::exception(name) {
                                ty
                            } else if let Some(ty) = functional::resolve(name, &[]) {
                                ty
                            } else {
                                self.error(format!("未定義の型 '{}' です", name), span);
                                Type::Error
                            }
                        }
                    }
                }
            }
            TypeAnn::List => Type::List(ElemType::Object),
            TypeAnn::Collection => Type::Collection(ElemType::Object),
            TypeAnn::Set => Type::Set(ElemType::Object),
            TypeAnn::Map => Type::Map(ElemType::Object, ElemType::Object),
            TypeAnn::Optional => Type::Optional(ElemType::Object),
            TypeAnn::Stream => Type::Stream(ElemType::Int),
            TypeAnn::Predicate
            | TypeAnn::Function
            | TypeAnn::BiFunction
            | TypeAnn::UnaryOperator
            | TypeAnn::BinaryOperator
            | TypeAnn::Consumer
            | TypeAnn::Supplier
            | TypeAnn::Comparator => Type::Runnable,
            TypeAnn::Runnable => Type::Runnable,
            TypeAnn::Void => {
                if allow_void {
                    Type::Void
                } else {
                    self.error("ここには void 型を指定できません", span);
                    Type::Error
                }
            }
            TypeAnn::Array(inner, dims) => {
                if let Some(elem) = self.resolve_elem_type(inner, span) {
                    Type::Array(elem, *dims)
                } else {
                    Type::Object
                }
            }
            TypeAnn::Parameterized(base, sub_args) => {
                if let Some(elem) = self.resolve_elem_type(&TypeAnn::Parameterized(base.clone(), sub_args.clone()), span) {
                    elem.to_type()
                } else {
                    Type::Object
                }
            }
            TypeAnn::Var => {
                if allow_var {
                    Type::Error
                } else {
                    self.error("var はローカル変数宣言でのみ使用できます", span);
                    Type::Error
                }
            }
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        if let Some(scope) = self.scopes.pop() {
            // 捕捉した変数は、仮のスロット番号を使うので数えない
            let own = scope.values().filter(|v| v.slot < CAPTURE_SLOT_BASE).count();
            self.next_slot -= own as u16;
        }
    }

    fn declare_var(
        &mut self,
        name: &str,
        ty: Type,
        is_final: bool,
        initialized: bool,
        span: Span,
    ) -> u16 {
        // Java 22+ unnamed variable `_` does not bind a name in scope
        if name == "_" {
            let slot = self.next_slot;
            self.next_slot += 1;
            if self.next_slot > self.max_slot {
                self.max_slot = self.next_slot;
            }
            return slot;
        }
        // Java disallows shadowing another local variable in an enclosing block
        let existing_slot = self.scopes.iter().find_map(|s| s.get(name).map(|v| v.slot));
        // ラムダ式の中でも、外側の変数と同じ名前は使えない
        let mut lambdas = self.capture_stack.iter().rev().take_while(|f| !f.is_class);
        let is_outer = !name.starts_with("__") && lambdas.any(|f| f.scopes.iter().any(|s| s.contains_key(name)));
        if existing_slot.is_none() && is_outer {
            self.error(format!("変数 '{name}' は、ラムダ式の外側で既に定義されています"), span);
        }
        if let Some(slot) = existing_slot {
            self.error(
                format!("変数 '{}' は既にこのスコープで定義されています", name),
                span,
            );
            return slot;
        }
        let slot = self.next_slot;
        self.next_slot += 1;
        if self.next_slot > self.max_slot {
            self.max_slot = self.next_slot;
        }
        let is_read_only = self.is_read_only_span(span);
        if let Some(current) = self.scopes.last_mut() {
            current.insert(
                name.to_string(),
                LocalVar {
                    slot,
                    ty,
                    is_final,
                    initialized,
                    reassigned: false,
                    captured: false,
                    boxed_int_group: None,
                    is_boxed: false,
                    narrow_bits: 0,
                    generic_arg0: None,
                    is_primitive: false,
                    is_declared_object: false,
                    written: None,
                    array_kind: None,
                    maybe_assigned: false,
                    constant: None,
                    int_width: 0,
                    is_read_only,
                },
            );
        }
        slot
    }

    fn is_outer_capture_var(&self, name: &str) -> bool {
        self.capture_stack
            .iter()
            .any(|f| f.scopes.iter().any(|s| s.contains_key(name)))
    }

    fn check_super_access(&mut self, ctor: &CtorInfo, parent: u16, span: Span) {
        if ctor.is_private && !self.can_access_private(parent) {
            let name = &self.classes[parent as usize].name;
            let message = format!("親クラス '{name}' のコンストラクタは private なので、呼び出せません");
            self.error(message, span);
        }
    }

    fn can_access_private(&self, target_cid: u16) -> bool {
        if self.is_compact_source || self.current_class == Some(self.origin(target_cid)) {
            return true;
        }
        if let Some(ref cur_host) = self.current_nest_host {
            if cur_host == &self.classes[target_cid as usize].nest_host {
                return true;
            }
        }
        false
    }

    fn apply_intersection_initialized(&mut self, snaps: &[Vec<HashMap<String, bool>>]) {
        if snaps.is_empty() {
            return;
        }
        for (si, scope) in self.scopes.iter_mut().enumerate() {
            for (k, lv) in scope.iter_mut() {
                if !lv.initialized
                    && snaps
                        .iter()
                        .all(|snap| snap.get(si).and_then(|m| m.get(k)).copied().unwrap_or(false))
                {
                    lv.initialized = true;
                }
            }
        }
    }

    fn snapshot_initialized(&self) -> Vec<HashMap<String, bool>> {
        self.scopes
            .iter()
            .map(|s| s.iter().map(|(k, v)| (k.clone(), v.initialized)).collect())
            .collect()
    }

    fn restore_initialized(&mut self, snap: &[HashMap<String, bool>]) {
        for (scope, snap_scope) in self.scopes.iter_mut().zip(snap.iter()) {
            for (k, v) in scope.iter_mut() {
                if let Some(&init) = snap_scope.get(k) {
                    v.initialized = init;
                }
            }
        }
    }

    fn merge_initialized(
        &mut self,
        pre: &[HashMap<String, bool>],
        then_snap: &[HashMap<String, bool>],
        else_snap: &[HashMap<String, bool>],
        then_exits: bool,
        else_exits: bool,
    ) {
        for (i, scope) in self.scopes.iter_mut().enumerate() {
            for (k, v) in scope.iter_mut() {
                let p = pre.get(i).and_then(|m| m.get(k)).copied().unwrap_or(v.initialized);
                let t = then_snap.get(i).and_then(|m| m.get(k)).copied().unwrap_or(p);
                let e = else_snap.get(i).and_then(|m| m.get(k)).copied().unwrap_or(p);
                v.initialized = if then_exits && !else_exits {
                    p || e
                } else if else_exits && !then_exits {
                    p || t
                } else {
                    p || (t && e)
                };
            }
        }
    }

    fn resolve_this_slot(&mut self, span: Span) -> u16 {
        if let Some(var) = self.lookup_var("this") {
            var.slot
        } else if let Some((slot, _)) = self.try_capture_outer_var("this", span) {
            slot
        } else {
            // static フィールドの初期値や static ブロックの中
            self.error("static の場所では、this やインスタンスメソッドは使えません", span);
            0
        }
    }

    fn try_capture_outer_var(&mut self, name: &str, span: Span) -> Option<(u16, Type)> {
        let level = self.capture_stack.len().checked_sub(1)?;
        let var = self.capture_from_level(level, name, span)?;
        if let Some(scope) = self.scopes.first_mut() {
            scope.insert(name.to_string(), var);
        }
        Some((var.slot, var.ty))
    }

    /// `capture_stack[level]` の関数から変数を捕捉し、直下のラムダでの変数として返す。
    /// 見つからなければさらに外側から捕捉し、途中のラムダにも順に引き継ぐ。
    fn capture_from_level(&mut self, level: usize, name: &str, span: Span) -> Option<LocalVar> {
        let found = self.capture_stack[level]
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name).copied());
        let outer = match found {
            Some(v) => v,
            None => {
                let v = self.capture_from_level(level.checked_sub(1)?, name, span)?;
                if let Some(scope) = self.capture_stack[level].scopes.first_mut() {
                    scope.insert(name.to_string(), v);
                }
                v
            }
        };
        if outer.reassigned {
            self.error(
                format!(
                    "ラムダ式や匿名クラスから参照するローカル変数 '{}' は final または実質的に final である必要があります",
                    name
                ),
                span,
            );
        }
        let captures = &mut self.capture_stack[level].captures;
        let slot = CAPTURE_SLOT_BASE + captures.len() as u16;
        captures.push((outer.slot, name.to_string()));
        Some(LocalVar {
            slot,
            is_final: true,
            initialized: true,
            reassigned: false,
            captured: false,
            ..outer
        })
    }

    fn expected_lambda_signature(&self, expected: Option<Type>) -> Option<(Vec<Type>, Type)> {
        if let Some(comp_ty) = self.comparator_lambda_param {
            match expected {
                None | Some(Type::Comparator(ElemType::Object)) => {
                    return Some((vec![comp_ty, comp_ty], Type::Int));
                }
                Some(Type::Function(ElemType::Object, r)) => {
                    return Some((vec![comp_ty], r.to_type()));
                }
                _ => {}
            }
        }
        match expected? {
            Type::Predicate(t) => Some((vec![t.to_type()], Type::Boolean)),
            Type::Function(a, r) => Some((vec![a.to_type()], r.to_type())),
            Type::BiFunction(a, b, r) => Some((vec![a.to_type(), b.to_type()], r.to_type())),
            Type::Consumer(t) => Some((vec![t.to_type()], Type::Void)),
            Type::BiConsumer(a, b) => Some((vec![a.to_type(), b.to_type()], Type::Void)),
            Type::Supplier(t) => Some((vec![], t.to_type())),
            Type::Comparator(t) => Some((vec![t.to_type(), t.to_type()], Type::Int)),
            Type::Runnable => Some((vec![], Type::Void)),
            Type::Class(cid) => {
                let ci = self.classes.get(cid as usize)?;
                if !ci.is_interface {
                    return None;
                }
                let mut abstract_methods: Vec<&ClassMethodInfo> = Vec::new();
                for v in ci.methods.values() {
                    for m in v {
                        if m.is_abstract {
                            abstract_methods.push(m);
                        }
                    }
                }
                if abstract_methods.len() == 1 {
                    let m = abstract_methods[0];
                    let g0 = self.comparator_lambda_param;
                    let params = m
                        .params
                        .iter()
                        .map(|&p| if p == Type::Any { g0.unwrap_or(Type::Object) } else { p })
                        .collect();
                    let ret = if m.return_type == Type::Any {
                        g0.unwrap_or(Type::Object)
                    } else {
                        m.return_type
                    };
                    Some((params, ret))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn analyze_lambda(
        &mut self,
        params: &[String],
        explicit_param_types: &[Option<TypeRef>],
        body: &LambdaBody,
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        if !self.next_lambda_is_class {
            self.check_functional_interface(expected, span);
        }
        let signature = self.expected_lambda_signature(expected);
        let must_return = signature.as_ref().is_some_and(|(_, r)| *r != Type::Void);
        if let Some(n) = signature.as_ref().map(|(p, _)| p.len()).filter(|&n| n != params.len()) {
            self.error(format!("ラムダ式の引数は {n}個必要ですが、{}個書かれています", params.len()), span);
        }
        let (mut param_types, ret_type) = match signature {
            Some((pts, rt)) => (pts, rt),
            None => (vec![Type::Object; params.len()], Type::Object),
        };
        if param_types.len() < params.len() {
            param_types.resize(params.len(), Type::Object);
        }
        for (i, opt_ref) in explicit_param_types.iter().enumerate() {
            if let Some(tr) = opt_ref {
                if i < param_types.len() {
                    let written = self.resolve_type_ref(tr, span, false, false);
                    let is_known = |t: Type| {
                        t.is_numeric() || matches!(t, Type::Boolean | Type::Char | Type::String | Type::Array(..))
                    };
                    if is_known(written) && is_known(param_types[i]) && written != param_types[i] {
                        self.error(
                            format!(
                                "ラムダ式の引数 '{}' の型は {} です（{} と書かれています）",
                                params[i],
                                self.format_type(param_types[i]),
                                self.format_type(written)
                            ),
                            span,
                        );
                    }
                    param_types[i] = written;
                }
            }
        }
        let lambda_ty = expected.unwrap_or(Type::Runnable);

        // Save current method analysis state and enter lambda scope
        let saved_scopes = std::mem::take(&mut self.scopes);
        let saved_next_slot = self.next_slot;
        let saved_max_slot = self.max_slot;
        let saved_ret = self.current_return_type;
        let saved_lambda_return = self.lambda_return.take();
        let saved_loop = self.loop_depth;
        let saved_labels = std::mem::take(&mut self.labels);
        let saved_switch = self.switch_depth;
        let lambda_throws = self.lambda_throws(expected);
        let saved_handled = lambda_throws.map(|t| std::mem::replace(&mut self.handled_exceptions, vec![t]));

        let is_class = std::mem::take(&mut self.next_lambda_is_class);
        let takes_primitive = std::mem::take(&mut self.next_lambda_takes_primitive);
        self.capture_stack.push(CaptureFrame {
            is_class,
            scopes: saved_scopes,
            captures: Vec::new(),
        });
        self.next_slot = 0;
        self.max_slot = 0;
        self.current_return_type = ret_type;
        let saved_returns_boxed = std::mem::replace(&mut self.returns_boxed, true);
        let saved_return_width = std::mem::take(&mut self.return_width);
        self.loop_depth = 0;
        self.switch_depth = 0;

        self.push_scope();
        for (i, pname) in params.iter().enumerate() {
            let pty = param_types.get(i).copied().unwrap_or(Type::Object);
            self.declare_var(pname, pty, false, true, span);
            let is_primitive = takes_primitive || self.takes_primitive_param(lambda_ty, i);
            if !is_primitive && (pty.is_numeric() || pty == Type::Boolean || pty == Type::Char) {
                if let Some(scope) = self.scopes.last_mut() {
                    if let Some(lv) = scope.get_mut(pname) {
                        lv.is_boxed = true;
                    }
                }
            }
        }

        let mut typed_body = Vec::new();
        let mut inferred_ret = ret_type;
        match body {
            LambdaBody::Expr(expr) => {
                let te = self.analyze_expr_with_expected(
                    expr,
                    if ret_type == Type::Void || ret_type == Type::Object {
                        None
                    } else {
                        Some(ret_type)
                    },
                );
                if ret_type == Type::Void {
                    self.check_void_lambda_body(expr);
                    typed_body.push(TypedStmt {
                        kind: TypedStmtKind::ExprStmt(te),
                        line,
                    });
                } else {
                    if inferred_ret == Type::Object && te.ty != Type::Void {
                        inferred_ret = te.ty;
                    }
                    let coerced = if ret_type == Type::Object || te.ty == Type::Null {
                        te
                    } else {
                        self.coerce_for_assignment(te, ret_type, expr.span, "ラムダ式の戻り値")
                    };
                    typed_body.push(TypedStmt {
                        kind: TypedStmtKind::Return(Some(coerced)),
                        line,
                    });
                }
            }
            LambdaBody::Block(stmts) => {
                for s in stmts {
                    typed_body.push(self.analyze_stmt(s));
                }
                if must_return && stmts_complete(&typed_body) {
                    self.error("ラムダ式は値を返す必要がありますが、return 文に到達しない経路があります", span);
                }
                if let (Type::Object, Some(t)) = (ret_type, self.lambda_return) {
                    inferred_ret = t;
                }
            }
        }
        self.lambda_return = saved_lambda_return;
        self.returns_boxed = saved_returns_boxed;
        self.return_width = saved_return_width;
        self.pop_scope();

        let lambda_local_count = self.max_slot;

        // Restore outer method analysis state
        let mut captures = Vec::new();
        if let Some(frame) = self.capture_stack.pop() {
            self.scopes = frame.scopes;
            captures = frame.captures;
        }
        for (_, cap_name) in &captures {
            if let Some(lv) = self.lookup_var_mut(cap_name) {
                lv.captured = true;
            }
        }
        self.next_slot = saved_next_slot;
        self.max_slot = saved_max_slot;
        self.current_return_type = saved_ret;
        self.loop_depth = saved_loop;
        self.labels = saved_labels;
        self.switch_depth = saved_switch;
        if let Some(handled) = saved_handled {
            self.handled_exceptions = handled;
        }

        let func_id = self.next_func_id;
        self.next_func_id += 1;
        let capture_slots: Vec<u16> = captures.iter().map(|(s, _)| *s).collect();
        let captured = captures.iter().map(|(_, name)| {
            let is_wide = self.lookup_var(name).is_some_and(|v| v.is_primitive && matches!(v.ty, Type::Long | Type::Double));
            JvmCapture { is_this: name == "this", width: if is_wide { 2 } else { 1 } }
        });
        let frame = JvmFrame {
            captures: captured.collect(),
            params: vec![JvmParam { class_name: String::new(), width: 1, declared: None }; params.len()],
            is_method_ref: self.in_method_ref,
            ..JvmFrame::default()
        };
        self.lambda_functions.push(TypedFunction {
            name: format!("<lambda#{}>", func_id),
            param_count: (params.len() + capture_slots.len()) as u8,
            capture_count: capture_slots.len() as u8,
            local_count: lambda_local_count,
            return_type: inferred_ret,
            body: typed_body,
            frame,
        });

        let final_ty = match lambda_ty {
            Type::Function(a, r) => {
                let fa = if a == ElemType::Object {
                    param_types.first().copied().and_then(type_to_elem_opt).unwrap_or(a)
                } else {
                    a
                };
                let fr = if r == ElemType::Object {
                    type_to_elem_opt(inferred_ret).unwrap_or(r)
                } else {
                    r
                };
                Type::Function(fa, fr)
            }
            Type::Supplier(ElemType::Object) => {
                Type::Supplier(type_to_elem_opt(inferred_ret).unwrap_or(ElemType::Object))
            }
            Type::BiFunction(a, b, ElemType::Object) => {
                Type::BiFunction(a, b, type_to_elem_opt(inferred_ret).unwrap_or(ElemType::Object))
            }
            Type::Predicate(ElemType::Object) => Type::Predicate(
                param_types.first().copied().and_then(type_to_elem_opt).unwrap_or(ElemType::Object),
            ),
            other => other,
        };

        let lambda = TypedExpr {
            kind: TypedExprKind::MakeClosure {
                func_id,
                capture_slots,
            },
            ty: final_ty,
            line,
        };
        if self.is_primitive_lambda(lambda_ty) {
            self.unbox_lambda_result(&lambda);
        }
        lambda
    }

    fn is_variable_name(&self, name: &str) -> bool {
        self.lookup_var(name).is_some()
            || self.is_outer_capture_var(name)
            || (!self.class_name_to_id.contains_key(name)
                && (self.lookup_current_class_field(name).is_some()
                    || self.lookup_global_or_static_field(name).is_some()))
    }

    fn analyze_method_ref(
        &mut self,
        target: &[String],
        method: &str,
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let outer = std::mem::replace(&mut self.in_method_ref, true);
        let closure = self.analyze_method_ref_body(target, method, expected, span);
        self.in_method_ref = outer;
        closure
    }

    fn analyze_method_ref_body(
        &mut self,
        target: &[String],
        method: &str,
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        self.check_functional_interface(expected, span);
        let (mut param_types, ret_ty) = match self.expected_lambda_signature(expected) {
            Some(sig) => sig,
            None => (vec![Type::Object], Type::Object),
        };
        // If this is an unbound instance method ref like `Student::score` or `String::toUpperCase`,
        // infer the receiver parameter type directly from `target[0]` when expected param is Object.
        if let [class_name] = target {
            if param_types.first().copied() == Some(Type::Object) {
                if class_name == "String" {
                    param_types[0] = Type::String;
                } else if let Some(&cid) = self.class_name_to_id.get(class_name) {
                    if !self.classes[cid as usize].static_methods.contains_key(method) {
                        param_types[0] = Type::Class(cid);
                    }
                }
            }
        }
        let refined_expected = if param_types.len() == 1 {
            match expected {
                Some(Type::Function(_, r)) => {
                    let a = type_to_elem_opt(param_types[0]).unwrap_or(ElemType::Object);
                    Some(Type::Function(a, r))
                }
                _ => expected,
            }
        } else {
            let _ = ret_ty;
            expected
        };
        let param_names: Vec<String> = (0..param_types.len()).map(|i| format!("__mr{}", i)).collect();

        let is_unbox_ref = matches!(
            (target, method),
            ([a], "intValue") if a == "Integer"
        ) || matches!(
            (target, method),
            ([a], "longValue") if a == "Long"
        ) || matches!(
            (target, method),
            ([a], "doubleValue") if a == "Double"
        ) || matches!(
            (target, method),
            ([a], "floatValue") if a == "Float"
        ) || matches!(
            (target, method),
            ([a], "booleanValue") if a == "Boolean"
        ) || matches!(
            (target, method),
            ([a], "charValue") if a == "Character"
        );
        if is_unbox_ref {
            let p0 = param_names.first().cloned().unwrap_or_else(|| "__mr0".to_string());
            let body = LambdaBody::Expr(Box::new(Expr {
                kind: ExprKind::Ident(p0),
                span,
            }));
            return self.analyze_lambda(&param_names, &[], &body, refined_expected, span);
        }

        let is_static_target = match target {
            [a] if type_ann_of_name(a).is_boxed_primitive() && method.ends_with("Value") => false,
            [a] if matches!(a.as_str(), "IO" | "Integer" | "Double" | "Long" | "Float" | "Character" | "Boolean" | "Short" | "Byte" | "Math" | "Arrays" | "Objects" | "Collections" | "UUID") => true,
            [a] if a == "String" && matches!(method, "valueOf" | "format" | "join") => true,
            [a, b] if a == "System" && (b == "out" || b == "err") => true,
            [a] if !self.class_name_to_id.contains_key(a) && signatures::is_static_only(a, method) => true,
            [a] if self.class_name_to_id.get(a).is_some_and(|&cid| {
                self.classes[cid as usize].static_methods.contains_key(method)
            }) => true,
            [a] if a == "this" || a == "super" => true,
            [a] if self.is_variable_name(a) => true,
            [a, _] if a == "this" || self.is_variable_name(a) => true,
            _ => false,
        };

        let body_expr = if method == "new" {
            let class_name = target.last().cloned().unwrap_or_default();
            if matches!(class_name.as_str(), "ArrayList" | "LinkedList" | "ArrayDeque" | "Vector") {
                Expr {
                    kind: ExprKind::NewList { elem_ty: None, init: None, stack: false, deque: class_name == "ArrayDeque", named: match class_name.as_str() {
                        "LinkedList" => Some("LinkedList"),
                        "Vector" => Some("Vector"),
                        _ => None,
                    } },
                    span,
                }
            } else if matches!(class_name.as_str(), "HashSet" | "LinkedHashSet" | "TreeSet") {
                Expr {
                    kind: ExprKind::NewSet {
                        elem_ty: None,
                        init: None,
                        linked: class_name == "LinkedHashSet",
                        sorted: class_name == "TreeSet",
                    },
                    span,
                }
            } else if matches!(class_name.as_str(), "HashMap" | "ConcurrentHashMap" | "LinkedHashMap" | "TreeMap" | "Hashtable") {
                Expr {
                    kind: ExprKind::NewMap {
                        key_ty: None,
                        val_ty: None,
                        init: None,
                        access_order: None,
                        linked: class_name == "LinkedHashMap",
                        sorted: class_name == "TreeMap",
                        legacy: class_name == "Hashtable",
                        concurrent: class_name == "ConcurrentHashMap",
                        is_enum_map: false,
                    },
                    span,
                }
            } else {
                let args: Vec<Expr> =
                    param_names.iter().map(|p| Expr { kind: ExprKind::Ident(p.clone()), span }).collect();
                if matches!(class_name.as_str(), "StringBuilder" | "StringBuffer")
                    && !self.class_name_to_id.contains_key(&class_name)
                {
                    let init = args.into_iter().next().map(Box::new);
                    let body = LambdaBody::Expr(Box::new(Expr { kind: ExprKind::NewStringBuilder { init }, span }));
                    return self.analyze_lambda(&param_names, &[], &body, refined_expected, span);
                }
                if class_name.ends_with("[]") {
                    // `int[][]::new` は、いちばん外側の大きさだけを受け取る
                    let base = class_name.trim_end_matches("[]");
                    let empty_dims = ((class_name.len() - base.len()) / 2 - 1) as u8;
                    let new_array = ExprKind::NewArray { elem_ty: type_ann_of_name(base), sizes: args, empty_dims };
                    let body = LambdaBody::Expr(Box::new(Expr { kind: new_array, span }));
                    return self.analyze_lambda(&param_names, &[], &body, refined_expected, span);
                }
                if matches!(type_ann_of_name(&class_name), t if t.is_boxed_primitive()) {
                    let target = Some(Box::new(Expr { kind: ExprKind::Ident(class_name), span }));
                    let value_of = ExprKind::MethodCall { target, name: "valueOf".to_string(), args };
                    let body = LambdaBody::Expr(Box::new(Expr { kind: value_of, span }));
                    return self.analyze_lambda(&param_names, &[], &body, refined_expected, span);
                }
                Expr {
                    kind: ExprKind::NewObject { class_name, args, type_args: Vec::new() },
                    span,
                }
            }
        } else if is_static_target {
            let mut recv: Expr = Expr {
                kind: match target[0].as_str() {
                    "this" => ExprKind::This,
                    "super" => ExprKind::Super,
                    name => ExprKind::Ident(name.to_string()),
                },
                span,
            };
            for part in &target[1..] {
                recv = Expr {
                    kind: ExprKind::FieldAccess {
                        target: Box::new(recv),
                        name: part.clone(),
                    },
                    span,
                };
            }
            let args = param_names
                .iter()
                .map(|p| Expr {
                    kind: ExprKind::Ident(p.clone()),
                    span,
                })
                .collect();
            Expr {
                kind: ExprKind::MethodCall {
                    target: Some(Box::new(recv)),
                    name: method.to_string(),
                    args,
                },
                span,
            }
        } else {
            // Unbound instance method reference: e.g. `String::toUpperCase`, `Student::getScore`
            let recv = Expr {
                kind: ExprKind::Ident(param_names.first().cloned().unwrap_or_else(|| "__mr0".to_string())),
                span,
            };
            let args = param_names
                .iter()
                .skip(1)
                .map(|p| Expr {
                    kind: ExprKind::Ident(p.clone()),
                    span,
                })
                .collect();
            Expr {
                kind: ExprKind::MethodCall {
                    target: Some(Box::new(recv)),
                    name: method.to_string(),
                    args,
                },
                span,
            }
        };

        self.analyze_lambda(&param_names, &[], &LambdaBody::Expr(Box::new(body_expr)), refined_expected, span)
    }

    fn try_analyze_functional_call(
        &mut self,
        receiver: &TypedExpr,
        name: &str,
        typed_args: &[TypedExpr],
        raw_args: &[Expr],
        span: Span,
    ) -> Option<TypedExpr> {
        let line = span.line;
        // `Callable` の `call()` は `throws Exception`
        if matches!(receiver.ty, Type::Supplier(_)) && name == "call" {
            self.check_thrown_exception("Exception", span);
        }
        match (receiver.ty, name) {
            (Type::Predicate(t), "test") => {
                let arg = typed_args.first()?.clone();
                let coerced = self.coerce_for_function(arg, t.to_type(), raw_args[0].span, "Predicate.test の引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallClosure {
                        callee: Box::new(receiver.clone()),
                        args: vec![coerced],
                    },
                    ty: Type::Boolean,
                    line,
                })
            }
            (Type::Function(a, r), "apply" | "applyAsInt" | "applyAsLong" | "applyAsDouble") => {
                let arg = typed_args.first()?.clone();
                let coerced = self.coerce_for_function(arg, a.to_type(), raw_args[0].span, "Function.apply の引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallClosure {
                        callee: Box::new(receiver.clone()),
                        args: vec![coerced],
                    },
                    ty: if r == ElemType::Object { Type::Any } else { r.to_type() },
                    line,
                })
            }
            (Type::BiFunction(a, b, r), "apply" | "test" | "applyAsInt" | "applyAsLong" | "applyAsDouble") => {
                if typed_args.len() != 2 {
                    return None;
                }
                let a0 = self.coerce_for_function(typed_args[0].clone(), a.to_type(), raw_args[0].span, "BiFunction.apply の第1引数");
                let a1 = self.coerce_for_function(typed_args[1].clone(), b.to_type(), raw_args[1].span, "BiFunction.apply の第2引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallClosure {
                        callee: Box::new(receiver.clone()),
                        args: vec![a0, a1],
                    },
                    ty: if r == ElemType::Object { Type::Any } else { r.to_type() },
                    line,
                })
            }
            (Type::Consumer(t), "accept") => {
                let arg = typed_args.first()?.clone();
                let coerced = self.coerce_for_function(arg, t.to_type(), raw_args[0].span, "Consumer.accept の引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallClosure {
                        callee: Box::new(receiver.clone()),
                        args: vec![coerced],
                    },
                    ty: Type::Void,
                    line,
                })
            }
            (Type::Supplier(t), "get" | "call" | "getAsInt" | "getAsLong" | "getAsDouble" | "getAsBoolean") => Some(TypedExpr {
                kind: TypedExprKind::CallClosure {
                    callee: Box::new(receiver.clone()),
                    args: vec![],
                },
                ty: if t == ElemType::Object { Type::Any } else { t.to_type() },
                line,
            }),
            (Type::BiConsumer(a, b), "accept") => {
                if typed_args.len() != 2 {
                    return None;
                }
                let a0 = self.coerce_for_function(typed_args[0].clone(), a.to_type(), raw_args[0].span, "BiConsumer.accept の第1引数");
                let a1 = self.coerce_for_function(typed_args[1].clone(), b.to_type(), raw_args[1].span, "BiConsumer.accept の第2引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallClosure {
                        callee: Box::new(receiver.clone()),
                        args: vec![a0, a1],
                    },
                    ty: Type::Void,
                    line,
                })
            }
            (Type::Comparator(t), "compare") => {
                if typed_args.len() != 2 {
                    return None;
                }
                let a0 = self.coerce_element(typed_args[0].clone(), t.to_type(), raw_args[0].span, "Comparator.compare の第1引数");
                let a1 = self.coerce_element(typed_args[1].clone(), t.to_type(), raw_args[1].span, "Comparator.compare の第2引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallClosure {
                        callee: Box::new(receiver.clone()),
                        args: vec![a0, a1],
                    },
                    ty: Type::Int,
                    line,
                })
            }
            (Type::Runnable, "run") => Some(TypedExpr {
                kind: TypedExprKind::CallClosure {
                    callee: Box::new(receiver.clone()),
                    args: vec![],
                },
                ty: Type::Void,
                line,
            }),
            _ => None,
        }
    }

    fn lookup_var(&self, name: &str) -> Option<LocalVar> {
        for scope in self.scopes.iter().rev() {
            if let Some(&v) = scope.get(name) {
                return Some(v);
            }
        }
        None
    }

    fn lookup_var_mut(&mut self, name: &str) -> Option<&mut LocalVar> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(v) = scope.get_mut(name) {
                return Some(v);
            }
        }
        None
    }

    /// イテレータの式が返す要素の型。分からなければ `None`
    fn iterated_type(&self, iterator: &TypedExpr) -> Option<Type> {
        if iterator.ty != Type::Builtin(BuiltinClass::Iterator) {
            return None;
        }
        match &iterator.kind {
            TypedExprKind::LocalGet(slot) => self.lookup_local_generic_arg0(*slot),
            TypedExprKind::CallNative { args, .. } => match args.first()?.ty {
                Type::List(elem) | Type::Set(elem) | Type::Collection(elem) => Some(elem.to_type()),
                _ => None,
            },
            _ => None,
        }
    }

    fn lookup_local_generic_arg0(&self, slot: u16) -> Option<Type> {
        for scope in self.scopes.iter().rev() {
            for v in scope.values() {
                if v.slot == slot {
                    return v.generic_arg0;
                }
            }
        }
        None
    }

    fn analyze_builtin_new(
        &mut self,
        bc: BuiltinClass,
        args: &[Expr],
        type_args: &[TypeAnn],
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let typed_args: Vec<TypedExpr> = if bc == BuiltinClass::PriorityQueue {
            let elem = match (type_args.first(), expected) {
                (Some(a), _) => self.resolve_elem_type(a, span),
                (None, Some(Type::List(e))) => Some(e),
                _ => self.comparator_lambda_param.and_then(ElemType::from_type),
            };
            let comparator = Type::Comparator(elem.unwrap_or(ElemType::Object));
            args.iter()
                .map(|a| self.analyze_expr_with_expected(a, Some(comparator)))
                .collect()
        } else {
            args.iter().map(|a| self.analyze_expr(a)).collect()
        };
        self.check_exception_args(bc.display_name(), &typed_args, span);
        self.check_null_constructor(bc.display_name(), &typed_args, span);
        if streams::is_stream(bc) && !streams::is_abstract(bc) {
            // 文字コードを文字列で渡すと、検査例外が起きることがある
            if typed_args.len() > 1 && typed_args.last().is_some_and(|a| a.ty == Type::String) {
                self.check_thrown_exception("UnsupportedEncodingException", span);
            }
            let kind = TypedExprKind::CallNative { name: format!("{}::new", bc.display_name()), args: typed_args };
            return TypedExpr { kind, ty: Type::Builtin(bc), line };
        }
        match bc {
            BuiltinClass::Random => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Random::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::Random),
                line,
            },
            BuiltinClass::StringJoiner => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "StringJoiner::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::StringJoiner),
                line,
            },
            BuiltinClass::BigDecimal => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "BigDecimal::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::BigDecimal),
                line,
            },
            BuiltinClass::BigInteger if typed_args.len() == 1 && typed_args[0].ty.is_array() => TypedExpr {
                kind: TypedExprKind::CallNative { name: "BigInteger::fromBytes".to_string(), args: typed_args },
                ty: Type::Builtin(BuiltinClass::BigInteger),
                line,
            },
            BuiltinClass::BigInteger => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "BigInteger::new".to_string(),
                    args: match <[TypedExpr; 2]>::try_from(typed_args) {
                        Ok([digits, radix]) => vec![
                            self.coerce_for_assignment(digits, Type::String, args[0].span, "BigInteger の引数"),
                            self.coerce_for_assignment(radix, Type::Int, args[1].span, "BigInteger の基数"),
                        ],
                        Err(typed_args) => typed_args,
                    },
                },
                ty: Type::Builtin(BuiltinClass::BigInteger),
                line,
            },
            BuiltinClass::Scanner => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Scanner::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::Scanner),
                line,
            },
            BuiltinClass::BitSet => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "BitSet::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::BitSet),
                line,
            },
            BuiltinClass::IntSummaryStatistics => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "IntSummaryStatistics::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::IntSummaryStatistics),
                line,
            },
            BuiltinClass::LongSummaryStatistics => TypedExpr {
                kind: TypedExprKind::CallNative { name: "LongSummaryStatistics::new".to_string(), args: typed_args },
                ty: Type::Builtin(BuiltinClass::LongSummaryStatistics),
                line,
            },
            BuiltinClass::DoubleSummaryStatistics => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "DoubleSummaryStatistics::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::DoubleSummaryStatistics),
                line,
            },
            BuiltinClass::DecimalFormat => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "DecimalFormat::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::DecimalFormat),
                line,
            },
            BuiltinClass::PriorityQueue => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "PriorityQueue::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::PriorityQueue),
                line,
            },
            BuiltinClass::Locale => TypedExpr {
                kind: TypedExprKind::CallNative { name: "Locale::of".to_string(), args: typed_args },
                ty: Type::Builtin(BuiltinClass::Locale),
                line,
            },
            BuiltinClass::StringTokenizer => TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "StringTokenizer::new".to_string(),
                    args: typed_args,
                },
                ty: Type::Builtin(BuiltinClass::StringTokenizer),
                line,
            },
            _ => {
                self.error(
                    format!("{} は new で直接インスタンス化できません", bc.display_name()),
                    span,
                );
                TypedExpr {
                    kind: TypedExprKind::NullLit,
                    ty: Type::Builtin(bc),
                    line,
                }
            }
        }
    }

    fn analyze_util_static_call(
        &mut self,
        class_name: &str,
        method: &str,
        args: &[Expr],
        expected: Option<Type>,
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let mut compare_ty = None;
        if let ("Collections", "reverseOrder", [comparator]) = (class_name, method, args) {
            let comparator = self.analyze_expr_with_expected(comparator, expected);
            if !matches!(comparator.ty, Type::Comparator(_) | Type::Error) {
                self.error("Collections.reverseOrder には Comparator を渡してください", span);
                return error_typed_expr(line);
            }
            return TypedExpr {
                ty: comparator.ty,
                kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::CompReversed, args: vec![comparator] },
                line,
            };
        }
        if class_name == "Objects" && method == "compare" && args.len() == 3 {
            let first = self.analyze_expr(&args[0]);
            compare_ty = type_to_elem_opt(first.ty).map(Type::Comparator);
        }
        if class_name == "Collections" && matches!(method, "sort" | "min" | "max") && args.len() == 2 {
            let list = self.analyze_expr(&args[0]);
            let list = self.as_collection(list);
            let elem = match list.ty {
                Type::List(e) | Type::Collection(e) | Type::Set(e) => e,
                _ => ElemType::Object,
            };
            let comp = self.analyze_expr_with_expected(&args[1], Some(Type::Comparator(elem)));
            return TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: format!("Collections::{method}"),
                    args: vec![list, comp],
                },
                ty: if method == "sort" { Type::Void } else { elem.to_type() },
                line,
            };
        }
        let mut typed_args: Vec<TypedExpr> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let of_list = match expected {
                    Some(Type::List(e)) if method == "asList" && closures::is_lambda_like(a) => Some(e.to_type()),
                    _ => compare_ty.filter(|_| i == 2),
                };
                let value = self.analyze_expr_with_expected(a, of_list);
                // `List.of(l)` や `Objects.requireNonNull(l)` では、クラスのまま渡す
                let keeps_class = class_name == "Objects" || method == "of" || method.starts_with("singleton");
                let is_number = matches!(class_name, "Math" | "Integer" | "Long" | "Double" | "Float" | "Boolean" | "Character");
                if is_number {
                    self.unbox(value)
                } else if keeps_class {
                    value
                } else {
                    self.as_collection(value)
                }
            })
            .collect();
        if let ("Collections", "sort" | "min" | "max", [list]) = (class_name, method, &typed_args[..]) {
            if let Type::List(e) | Type::Collection(e) | Type::Set(e) = list.ty {
                // 要素の型が分からないときも `Object` になるので、`new ArrayList<Object>()` と書いてあるときだけ調べる
                let is_object = matches!(&args[0].kind, ExprKind::NewList { elem_ty: Some(TypeAnn::Object), .. });
                if is_object && e == ElemType::Object {
                    self.report_not_comparable("Object", &format!("Collections.{method}"), span);
                } else {
                    self.check_comparable(e, &format!("Collections.{method}"), span);
                }
            }
        }
        if let ("Boolean" | "Character", "valueOf" | "parseBoolean", [arg]) = (class_name, method, &mut typed_args[..]) {
            let given = arg.ty;
            let is_text = class_name == "Boolean" && matches!(given, Type::String | Type::Null);
            if !is_text {
                let target = match (class_name, method) {
                    ("Character", _) => Type::Char,
                    (_, "parseBoolean") => Type::String,
                    _ => Type::Boolean,
                };
                let value = std::mem::replace(arg, error_typed_expr(line));
                *arg = self.coerce_for_assignment(value, target, args[0].span, &format!("{class_name}.{method} の引数"));
            }
        }
        if let ("Collections", "rotate", [_, distance]) = (class_name, method, &mut typed_args[..]) {
            let value = std::mem::replace(distance, error_typed_expr(line));
            *distance = self.coerce_to_primitive(value, Type::Int, args[1].span, "Collections.rotate の第2引数");
        }
        let ret_ty = match (class_name, method) {
            ("Objects", "equals" | "deepEquals" | "isNull" | "nonNull") => Type::Boolean,
            ("Objects", "checkIndex") => {
                let is_long = typed_args.iter().any(|a| a.ty == Type::Long);
                let ty = if is_long { Type::Long } else { Type::Int };
                for (arg, raw) in typed_args.iter_mut().zip(args) {
                    let value = std::mem::replace(arg, error_typed_expr(line));
                    *arg = self.coerce_to_primitive(value, ty, raw.span, "Objects.checkIndex の引数");
                }
                ty
            }
            ("Objects", "requireNonNull" | "requireNonNullElse") => {
                typed_args.first().map(|a| a.ty).unwrap_or(Type::Object)
            }
            ("Objects", "toString") => Type::String,
            ("Objects", "hash" | "hashCode" | "compare") => Type::Int,

            ("Collections", "reverseOrder") => Type::Comparator(ElemType::Object),
            ("Collections", "sort" | "reverse" | "shuffle" | "swap" | "fill" | "copy" | "rotate") => Type::Void,
            (
                "Collections",
                "synchronizedList" | "synchronizedSet" | "synchronizedMap" | "synchronizedCollection",
            ) if typed_args.len() == 1 => {
                // スレッドがないので、渡されたものをそのまま使う
                let value = typed_args.remove(0);
                return match expected {
                    Some(ty) if value.ty != ty => self.coerce_for_assignment(value, ty, args[0].span, "Collections の引数"),
                    _ => value,
                };
            }
            ("Collections", "min" | "max") => match typed_args.first().map(|a| a.ty) {
                Some(Type::List(e) | Type::Collection(e) | Type::Set(e)) => e.to_type(),
                _ => Type::Object,
            },
            ("Collections", "frequency" | "binarySearch" | "indexOfSubList" | "lastIndexOfSubList") => Type::Int,
            ("Collections", "disjoint" | "addAll" | "replaceAll") => Type::Boolean,
            ("Collections", "emptyList") => match expected {
                Some(Type::List(e)) => Type::List(e),
                _ => Type::List(ElemType::Object),
            },
            ("Collections", "emptySet") => match expected {
                Some(Type::Set(e)) => Type::Set(e),
                _ => Type::Set(ElemType::Object),
            },
            ("Collections", "emptyMap") => match expected {
                Some(Type::Map(k, v)) => Type::Map(k, v),
                _ => Type::Map(ElemType::Object, ElemType::Object),
            },
            ("Collections", "singletonMap") => {
                let elem = |i: usize| typed_args.get(i).and_then(|a| type_to_elem_opt(a.ty)).unwrap_or(ElemType::Object);
                Type::Map(elem(0), elem(1))
            }
            ("Collections", "singletonList") => {
                let e = typed_args
                    .first()
                    .and_then(|a| type_to_elem_opt(a.ty))
                    .unwrap_or(ElemType::Object);
                Type::List(e)
            }
            ("Collections", "singleton") => {
                let e = typed_args
                    .first()
                    .and_then(|a| type_to_elem_opt(a.ty))
                    .unwrap_or(ElemType::Object);
                Type::Set(e)
            }
            ("Collections", "nCopies") => {
                let e = typed_args
                    .get(1)
                    .and_then(|a| type_to_elem_opt(a.ty))
                    .unwrap_or(ElemType::Object);
                Type::List(e)
            }
            ("Collections", "unmodifiableList" | "unmodifiableSet" | "unmodifiableMap") => {
                typed_args.first().map(|a| a.ty).unwrap_or(Type::Object)
            }

            ("Arrays", "copyOf" | "copyOfRange") => {
                typed_args.first().map(|a| a.ty).unwrap_or(Type::Array(ElemType::Object, 1))
            }
            ("Arrays", "fill") => {
                let mut typed_args = typed_args;
                if let (Some(Type::Array(elem, 1)), Some(value)) = (typed_args.first().map(|a| a.ty), typed_args.pop()) {
                    let value_span = args.last().map_or(span, |a| a.span);
                    typed_args.push(self.coerce_for_assignment(value, elem.to_type(), value_span, "Arrays.fill の値"));
                }
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Arrays::fill".to_string(),
                        args: typed_args,
                    },
                    ty: Type::Void,
                    line,
                };
            }
            ("Arrays", "equals") => Type::Boolean,
            ("Arrays", "binarySearch") => Type::Int,
            ("Arrays", "hashCode" | "deepHashCode" | "compare" | "mismatch") => {
                let count = if method.ends_with("ashCode") { 1 } else { 2 };
                if typed_args.len() != count {
                    self.error(format!("Arrays.{method} の引数は {count}個である必要があります"), span);
                }
                for (typed, arg) in typed_args.iter().zip(args) {
                    if !typed.ty.is_array() && !matches!(typed.ty, Type::Null | Type::Error) {
                        let shown = self.format_type(typed.ty);
                        self.error(format!("Arrays.{method} には配列を渡す必要があります（実際は {shown} 型です）"), arg.span);
                    }
                }
                Type::Int
            }
            ("Arrays", "asList") => {
                if let Some(Type::List(e)) = expected.filter(|&t| t != Type::List(ElemType::Object)) {
                    for (arg, raw) in typed_args.iter_mut().zip(args).filter(|(a, _)| is_plain_value(a.ty)) {
                        let value = std::mem::replace(arg, error_typed_expr(line));
                        *arg = self.coerce_element(value, e.to_type(), raw.span, "Arrays.asList の引数");
                    }
                }
                if typed_args.len() == 1 {
                    if let (Type::Array(e, 1), false) = (typed_args[0].ty, self.is_primitive_array(&typed_args[0])) {
                        Type::List(e)
                    } else {
                        // `int[]` は、要素を並べるのではなく、1つの値になる
                        if typed_args[0].ty.is_array() {
                            let single = typed_args.remove(0);
                            let (ty, line) = (single.ty, single.line);
                            typed_args.push(TypedExpr { kind: TypedExprKind::BuildArray(vec![single]), ty, line });
                        }
                        let e = type_to_elem_opt(typed_args[0].ty).unwrap_or(ElemType::Object);
                        Type::List(e)
                    }
                } else {
                    let ty = match expected {
                        Some(Type::List(e)) => e.to_type(),
                        _ => self.common_elem_type(&typed_args),
                    };
                    for a in &mut typed_args {
                        if ty.is_numeric() && a.ty.is_numeric() && a.ty != ty {
                            *a = convert_numeric(a.clone(), ty);
                        }
                    }
                    Type::List(type_to_elem_opt(ty).unwrap_or(ElemType::Object))
                }
            }

            ("UUID", "randomUUID" | "fromString") => Type::Builtin(BuiltinClass::Uuid),
            ("BigDecimal", "valueOf") => Type::Builtin(BuiltinClass::BigDecimal),
            ("BigInteger", "valueOf") => Type::Builtin(BuiltinClass::BigInteger),
            ("LocalDate", "now" | "of" | "ofEpochDay" | "parse") => Type::Builtin(BuiltinClass::LocalDate),
            ("LocalTime", "now" | "of" | "parse") => Type::Builtin(BuiltinClass::LocalTime),
            ("LocalDateTime", "now" | "of" | "parse") => Type::Builtin(BuiltinClass::LocalDateTime),
            ("Instant", "now" | "ofEpochSecond" | "ofEpochMilli" | "parse") => Type::Builtin(BuiltinClass::Instant),
            ("Duration", "ofDays" | "ofHours" | "ofMinutes" | "ofSeconds" | "ofMillis" | "ofNanos" | "between") => {
                Type::Builtin(BuiltinClass::Duration)
            }
            ("Period", "of" | "ofYears" | "ofMonths" | "ofWeeks" | "ofDays" | "between") => {
                Type::Builtin(BuiltinClass::Period)
            }
            ("DateTimeFormatter", "ofPattern" | "ofLocalizedDate" | "ofLocalizedTime" | "ofLocalizedDateTime") => Type::Builtin(BuiltinClass::DateTimeFormatter),
            ("DayOfWeek", "of" | "valueOf") => Type::Builtin(BuiltinClass::DayOfWeek),
            ("Month", "of" | "valueOf") => Type::Builtin(BuiltinClass::Month),
            ("Locale", "of" | "forLanguageTag" | "getDefault") => Type::Builtin(BuiltinClass::Locale),
            ("Locale", "setDefault") => Type::Void,
            ("Locale", "$format" | "$widths") => Type::String,
            ("TextStyle", "valueOf") => Type::Builtin(BuiltinClass::TextStyle),
            ("FormatStyle", "valueOf") => Type::Builtin(BuiltinClass::FormatStyle),
            ("FormatStyle", "values") if args.is_empty() => Type::Array(ElemType::Builtin(BuiltinClass::FormatStyle), 1),
            ("TextStyle", "values") if args.is_empty() => Type::Array(ElemType::Builtin(BuiltinClass::TextStyle), 1),
            ("DayOfWeek", "values") if args.is_empty() => Type::Array(ElemType::Builtin(BuiltinClass::DayOfWeek), 1),
            ("Month", "values") if args.is_empty() => Type::Array(ElemType::Builtin(BuiltinClass::Month), 1),
            ("Pattern", "compile") => Type::Builtin(BuiltinClass::Pattern),
            ("Pattern", "matches") => Type::Boolean,
            ("Pattern", "quote") => Type::String,
            ("Base64", "getEncoder" | "getUrlEncoder") => Type::Builtin(BuiltinClass::Base64Encoder),
            ("Base64", "getDecoder" | "getUrlDecoder") => Type::Builtin(BuiltinClass::Base64Decoder),
            ("HexFormat", "of" | "ofDelimiter") => Type::Builtin(BuiltinClass::HexFormat),
            ("OptionalInt", "of" | "empty") => Type::Builtin(BuiltinClass::OptionalInt),
            ("OptionalDouble", "of" | "empty") => Type::Builtin(BuiltinClass::OptionalDouble),
            ("Charset", "forName" | "defaultCharset") => Type::Builtin(BuiltinClass::Charset),
            (
                "NumberFormat",
                "getInstance" | "getNumberInstance" | "getIntegerInstance" | "getPercentInstance"
                | "getCurrencyInstance",
            ) => Type::Builtin(BuiltinClass::NumberFormat),
            ("Year", "of" | "now") => Type::Builtin(BuiltinClass::Year),
            ("Year", "isLeap") => Type::Boolean,
            ("YearMonth", "of" | "now" | "parse") => Type::Builtin(BuiltinClass::YearMonth),
            ("MonthDay", "of" | "now") => Type::Builtin(BuiltinClass::MonthDay),
            ("ZoneId", "of" | "systemDefault") => Type::Builtin(BuiltinClass::ZoneId),
            ("ZoneOffset", "of" | "ofHours" | "ofHoursMinutes" | "ofTotalSeconds") => Type::Builtin(BuiltinClass::ZoneOffset),
            ("ZonedDateTime", "of" | "now") => Type::Builtin(BuiltinClass::ZonedDateTime),

            ("Character", "isDigit" | "isLetter" | "isAlphabetic" | "isLetterOrDigit" | "isWhitespace" | "isUpperCase" | "isLowerCase") => Type::Boolean,
            ("Character", "toUpperCase" | "toLowerCase") => Type::Char,
            ("Character", "getNumericValue" | "hashCode" | "compare") => Type::Int,
            ("Character", "toString") => Type::String,
            ("Character", "toChars") => Type::Array(ElemType::Char, 1),
            ("Character", "valueOf") => Type::Char,
            ("Boolean", "valueOf" | "parseBoolean" | "logicalAnd" | "logicalOr" | "logicalXor") => Type::Boolean,
            ("Boolean", "toString") => Type::String,
            ("Boolean", "compare") => Type::Int,

            ("Integer", "valueOf" | "compare" | "max" | "min" | "sum" | "signum" | "hashCode" | "bitCount" | "numberOfTrailingZeros" | "numberOfLeadingZeros") => Type::Int,
            ("Integer", "toString") if typed_args.len() == 2 => {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Integer::toStringRadix".to_string(),
                        args: typed_args,
                    },
                    ty: Type::String,
                    line,
                };
            }
            ("Integer", "toString" | "toBinaryString" | "toHexString" | "toOctalString" | "toUnsignedString") => Type::String,

            ("Long", "parseLong") if typed_args.len() == 2 => {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Long::parseLongRadix".to_string(),
                        args: typed_args,
                    },
                    ty: Type::Long,
                    line,
                };
            }
            ("Long", "parseLong" | "valueOf" | "max" | "min" | "sum") => Type::Long,
            ("Long", "compare" | "hashCode" | "signum" | "bitCount" | "numberOfTrailingZeros" | "numberOfLeadingZeros") => Type::Int,
            ("Long", "toString") if typed_args.len() == 2 => {
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: "Long::toStringRadix".to_string(),
                        args: typed_args,
                    },
                    ty: Type::String,
                    line,
                };
            }
            ("Long", "toString" | "toUnsignedString") => Type::String,
            ("Float", "parseFloat" | "valueOf") => Type::Float,
            ("Float", "toString") => Type::String,
            ("Float", "isNaN" | "isInfinite" | "isFinite") => Type::Boolean,
            ("Float", "compare" | "hashCode") => Type::Int,
            ("Boolean", "hashCode") => Type::Int,

            ("Double", "valueOf" | "max" | "min" | "sum") => Type::Double,
            ("Double", "toString") => Type::String,
            ("Double", "isNaN" | "isInfinite" | "isFinite") => Type::Boolean,
            ("Double", "compare" | "hashCode") => Type::Int,

            ("Math", "toIntExact") => {
                if let Some(a) = typed_args.pop() {
                    typed_args.push(self.coerce_to_primitive(a, Type::Long, args[0].span, "Math.toIntExact の引数"));
                }
                Type::Int
            }

            ("Math", "floorDiv" | "floorMod") => {
                // floorMod(long, int) だけは int を返す
                let wide = typed_args.get(1).is_some_and(|a| a.ty == Type::Long)
                    || (method == "floorDiv" && typed_args.first().is_some_and(|a| a.ty == Type::Long));
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: format!("Math::{}{}", method, if wide { "Long" } else { "" }),
                        args: typed_args,
                    },
                    ty: if wide { Type::Long } else { Type::Int },
                    line,
                };
            }

            (
                "Math",
                "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "log" | "log10"
                | "exp" | "cbrt" | "hypot" | "signum" | "toRadians" | "toDegrees" | "rint",
            ) => Type::Double,
            ("Math", "clamp") => {
                let is_double = typed_args.iter().any(|a| a.ty == Type::Double);
                // clamp(long, int, int) は int を返す
                let is_long = typed_args.iter().skip(1).any(|a| a.ty == Type::Long);
                let native = match (is_double, is_long) {
                    (true, _) => "Math::clampDouble",
                    (_, true) => "Math::clampLong",
                    _ => "Math::clampInt",
                };
                return TypedExpr {
                    kind: TypedExprKind::CallNative {
                        name: native.to_string(),
                        args: typed_args,
                    },
                    ty: match (is_double, is_long) {
                        (true, _) => Type::Double,
                        (_, true) => Type::Long,
                        _ => Type::Int,
                    },
                    line,
                };
            }
            _ => {
                self.error(
                    format!("標準ライブラリに '{}.{}' は存在しません", class_name, method),
                    span,
                );
                return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
            }
        };
        TypedExpr {
            kind: TypedExprKind::CallNative {
                name: format!("{}::{}", class_name, method),
                args: typed_args,
            },
            ty: ret_ty,
            line,
        }
    }

    /// ほかの呼び出しに言いかえられる `LocalDate` のメソッド
    fn analyze_date_shortcut(
        &mut self,
        receiver: &TypedExpr,
        bc: BuiltinClass,
        method: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<TypedExpr> {
        let line = span.line;
        let date = Type::Builtin(BuiltinClass::LocalDate);
        if bc != BuiltinClass::LocalDate {
            return None;
        }
        match (method, args) {
            ("until", [end]) => {
                let end_date = self.analyze_expr(end);
                let end_date = self.coerce_for_assignment(end_date, date, end.span, "LocalDate.until の引数");
                let args = vec![receiver.clone(), end_date];
                let kind = TypedExprKind::CallNative { name: "Period::between".to_string(), args };
                Some(TypedExpr { kind, ty: Type::Builtin(BuiltinClass::Period), line })
            }
            ("until", [end, unit]) => {
                let end_date = self.analyze_expr(end);
                let end_date = self.coerce_for_assignment(end_date, date, end.span, "LocalDate.until の引数");
                let unit_value = self.analyze_expr(unit);
                let chrono_unit = Type::Builtin(BuiltinClass::ChronoUnit);
                let unit_value = self.coerce_for_assignment(unit_value, chrono_unit, unit.span, "LocalDate.until の引数");
                let args = vec![unit_value, receiver.clone(), end_date];
                Some(TypedExpr { kind: TypedExprKind::CallNative { name: "ChronoUnit::between".to_string(), args }, ty: Type::Long, line })
            }
            // `TemporalAdjuster` は Java で書いてある
            ("with", [adjuster]) => {
                let typed = self.analyze_expr(adjuster);
                let adjuster_class = self.class_name_to_id.get("TemporalAdjuster").copied()?;
                let typed = self.coerce_for_assignment(typed, Type::Class(adjuster_class), adjuster.span, "LocalDate.with の引数");
                let method = self.classes[adjuster_class as usize].methods.get("adjustInto")?.first()?.key.clone();
                let kind = TypedExprKind::CallVirtual {
                    receiver: Box::new(typed),
                    method_name: method,
                    args: vec![receiver.clone()],
                    default_func: None,
                };
                Some(TypedExpr { kind, ty: date, line })
            }
            _ => None,
        }
    }

    fn analyze_builtin_instance_method(
        &mut self,
        receiver: TypedExpr,
        bc: BuiltinClass,
        method: &str,
        args: &[Expr],
        span: Span,
    ) -> TypedExpr {
        let line = span.line;
        let lambda_target = match (bc, method) {
            (BuiltinClass::Iterator, "forEachRemaining") => {
                let elem = self.iterated_type(&receiver).and_then(ElemType::from_type);
                Some(Type::Consumer(elem.unwrap_or(ElemType::Object)))
            }
            (BuiltinClass::Matcher, "replaceAll" | "replaceFirst") => {
                Some(Type::Function(ElemType::Builtin(BuiltinClass::Matcher), ElemType::String))
            }
            _ => None,
        };
        if let Some(call) = self.analyze_date_shortcut(&receiver, bc, method, args, span) {
            return call;
        }
        let mut call_args = vec![receiver];
        for a in args {
            call_args.push(self.analyze_expr_with_expected(a, lambda_target.filter(|_| closures::is_lambda_like(a))));
        }
        if method == "toString" && args.is_empty() {
            return TypedExpr {
                kind: TypedExprKind::ToString(Box::new(call_args.into_iter().next().unwrap())),
                ty: Type::String,
                line,
            };
        }
        if method == "hashCode" && args.is_empty() {
            return TypedExpr {
                kind: TypedExprKind::CallNative { name: "Object::hashCode".to_string(), args: call_args },
                ty: Type::Int,
                line,
            };
        }
        if method == "equals" && args.len() == 1 {
            return TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Objects::equals".to_string(),
                    args: call_args,
                },
                ty: Type::Boolean,
                line,
            };
        }
        if streams::is_stream(bc) {
            return self.analyze_stream_call(bc, method, call_args, args, span);
        }
        let ret_ty = match (bc, method) {
            (BuiltinClass::Random, _) if random_method(method, args.len()).is_some() => {
                let (param, ret) = random_method(method, args.len()).unwrap_or((Type::Int, Type::Error));
                let count = if matches!(method, "ints" | "longs" | "doubles") { args.len() % 2 } else { 0 };
                call_args = call_args
                    .into_iter()
                    .enumerate()
                    .map(|(i, a)| match i {
                        0 => a,
                        _ => {
                            let ty = if i == count { Type::Long } else { param };
                            self.coerce_for_assignment(a, ty, args[i - 1].span, &format!("Random.{method} の引数"))
                        }
                    })
                    .collect();
                ret
            }
            (BuiltinClass::StringJoiner, "add" | "merge" | "setEmptyValue") => {
                Type::Builtin(BuiltinClass::StringJoiner)
            }
            (BuiltinClass::StringJoiner, "length") => Type::Int,
            (BuiltinClass::Class, "getName" | "getSimpleName") if args.is_empty() => Type::String,
            (BuiltinClass::Class, "isInstance") if args.len() == 1 => Type::Boolean,
            (BuiltinClass::Class, "cast") if args.len() == 1 => Type::Any,
            (
                BuiltinClass::BigDecimal,
                "add" | "subtract" | "multiply" | "divide" | "remainder" | "pow" | "abs"
                | "negate" | "min" | "max" | "setScale" | "stripTrailingZeros" | "round" | "movePointLeft"
                | "movePointRight" | "plus",
            ) => Type::Builtin(BuiltinClass::BigDecimal),
            (BuiltinClass::BigDecimal, "unscaledValue" | "toBigInteger") => Type::Builtin(BuiltinClass::BigInteger),
            (BuiltinClass::BigDecimal, "compareTo" | "scale" | "precision" | "signum" | "intValue") => Type::Int,
            (BuiltinClass::BigDecimal, "longValue") => Type::Long,
            (BuiltinClass::BigDecimal, "doubleValue") => Type::Double,
            (BuiltinClass::BigDecimal, "toPlainString") => Type::String,
            (
                BuiltinClass::BigInteger,
                "add" | "subtract" | "multiply" | "divide" | "remainder" | "mod" | "pow" | "gcd"
                | "abs" | "negate" | "min" | "max" | "sqrt" | "and" | "or" | "xor" | "not" | "modPow"
                | "modInverse"
                | "nextProbablePrime",
            ) => Type::Builtin(BuiltinClass::BigInteger),
            (BuiltinClass::BigInteger, "shiftLeft" | "shiftRight" | "testBit" | "isProbablePrime" | "toString")
                if args.len() == 1 =>
            {
                let arg = call_args.remove(1);
                call_args.push(self.coerce_for_assignment(arg, Type::Int, args[0].span, &format!("BigInteger.{method} の引数")));
                match method {
                    "toString" => Type::String,
                    "testBit" | "isProbablePrime" => Type::Boolean,
                    _ => Type::Builtin(BuiltinClass::BigInteger),
                }
            }
            (BuiltinClass::BigInteger, "compareTo" | "signum" | "intValue" | "bitLength" | "bitCount") => Type::Int,
            (BuiltinClass::BigInteger, "divideAndRemainder") if args.len() == 1 => {
                Type::Array(ElemType::Builtin(BuiltinClass::BigInteger), 1)
            }
            (BuiltinClass::BigInteger, "longValue") => Type::Long,
            (BuiltinClass::BigInteger, "doubleValue") => Type::Double,

            // java.time instance methods
            (
                BuiltinClass::LocalDate,
                "getYear" | "getMonthValue" | "getDayOfMonth" | "getDayOfYear"
                | "lengthOfMonth" | "lengthOfYear" | "compareTo",
            ) => Type::Int,
            (BuiltinClass::LocalDate, "toEpochDay") => Type::Long,
            (BuiltinClass::LocalDate, "getMonth") => Type::Builtin(BuiltinClass::Month),
            (BuiltinClass::LocalDate, "getDayOfWeek") => Type::Builtin(BuiltinClass::DayOfWeek),
            (BuiltinClass::LocalDate, "isLeapYear" | "isBefore" | "isAfter" | "isEqual") => Type::Boolean,
            (
                BuiltinClass::LocalDate,
                "plusDays" | "minusDays" | "plusWeeks" | "minusWeeks" | "plusMonths"
                | "minusMonths" | "plusYears" | "minusYears" | "withYear" | "withMonth"
                | "withDayOfMonth",
            ) => Type::Builtin(BuiltinClass::LocalDate),
            (BuiltinClass::LocalDate | BuiltinClass::LocalTime | BuiltinClass::LocalDateTime, "plus" | "minus")
                if match call_args.get(1..) {
                    Some([amount]) => {
                        matches!(amount.ty, Type::Builtin(BuiltinClass::Period | BuiltinClass::Duration))
                    }
                    Some([_, unit]) => unit.ty == Type::Builtin(BuiltinClass::ChronoUnit),
                    _ => false,
                } =>
            {
                Type::Builtin(bc)
            }
            (
                BuiltinClass::LocalTime | BuiltinClass::LocalDateTime,
                "withHour" | "withMinute" | "withSecond" | "withNano" | "plusNanos" | "minusNanos",
            )
            | (BuiltinClass::LocalDateTime, "withYear" | "withMonth" | "withDayOfMonth") => Type::Builtin(bc),
            (BuiltinClass::LocalTime | BuiltinClass::LocalDateTime, "truncatedTo")
                if call_args.get(1).is_some_and(|unit| unit.ty == Type::Builtin(BuiltinClass::ChronoUnit)) =>
            {
                Type::Builtin(bc)
            }
            (BuiltinClass::LocalDate, "atStartOfDay" | "atTime") => {
                Type::Builtin(BuiltinClass::LocalDateTime)
            }
            (BuiltinClass::LocalDate, "format") => Type::String,

            (
                BuiltinClass::LocalTime,
                "getHour" | "getMinute" | "getSecond" | "getNano" | "toSecondOfDay" | "compareTo",
            ) => Type::Int,
            (BuiltinClass::LocalTime, "isBefore" | "isAfter") => Type::Boolean,
            (
                BuiltinClass::LocalTime,
                "plusHours" | "minusHours" | "plusMinutes" | "minusMinutes" | "plusSeconds"
                | "minusSeconds",
            ) => Type::Builtin(BuiltinClass::LocalTime),
            (BuiltinClass::LocalTime, "format") => Type::String,

            (BuiltinClass::LocalDateTime, "toLocalDate") => Type::Builtin(BuiltinClass::LocalDate),
            (BuiltinClass::LocalDateTime, "toLocalTime") => Type::Builtin(BuiltinClass::LocalTime),
            (
                BuiltinClass::LocalDateTime,
                "getYear" | "getMonthValue" | "getDayOfMonth" | "getDayOfYear" | "getHour"
                | "getMinute" | "getSecond" | "getNano" | "compareTo",
            ) => Type::Int,
            (BuiltinClass::LocalDateTime, "getMonth") => Type::Builtin(BuiltinClass::Month),
            (BuiltinClass::LocalDateTime, "getDayOfWeek") => Type::Builtin(BuiltinClass::DayOfWeek),
            (BuiltinClass::LocalDateTime, "isBefore" | "isAfter" | "isEqual") => Type::Boolean,
            (
                BuiltinClass::LocalDateTime,
                "plusDays" | "minusDays" | "plusWeeks" | "minusWeeks" | "plusMonths"
                | "minusMonths" | "plusYears" | "minusYears" | "plusHours" | "minusHours"
                | "plusMinutes" | "minusMinutes" | "plusSeconds" | "minusSeconds",
            ) => Type::Builtin(BuiltinClass::LocalDateTime),
            (BuiltinClass::LocalDateTime, "format") => Type::String,

            (BuiltinClass::Instant, "getEpochSecond" | "toEpochMilli") => Type::Long,
            (BuiltinClass::Instant, "compareTo") => Type::Int,
            (BuiltinClass::Instant, "isBefore" | "isAfter") => Type::Boolean,
            (
                BuiltinClass::Instant,
                "plusSeconds" | "minusSeconds" | "plusMillis" | "minusMillis",
            ) => Type::Builtin(BuiltinClass::Instant),

            (
                BuiltinClass::Duration,
                "toDays" | "toHours" | "toMinutes" | "toSeconds" | "getSeconds" | "toMillis" | "toNanos" | "toDaysPart",
            ) => Type::Long,
            (
                BuiltinClass::Duration,
                "toHoursPart" | "toMinutesPart" | "toSecondsPart" | "toMillisPart" | "toNanosPart" | "getNano" | "compareTo",
            ) => Type::Int,
            (BuiltinClass::Duration, "isNegative" | "isZero") => Type::Boolean,
            (
                BuiltinClass::Duration,
                "plus" | "minus" | "abs" | "negated" | "multipliedBy" | "plusDays" | "minusDays" | "plusHours" | "minusHours"
                | "plusMinutes" | "minusMinutes" | "plusSeconds" | "minusSeconds" | "plusMillis" | "minusMillis" | "plusNanos"
                | "minusNanos",
            ) => {
                Type::Builtin(BuiltinClass::Duration)
            }

            (BuiltinClass::Period, "getYears" | "getMonths" | "getDays") => Type::Int,
            (BuiltinClass::Period, "isZero" | "isNegative") => Type::Boolean,
            (BuiltinClass::Period, "toTotalMonths") => Type::Long,
            (
                BuiltinClass::Period,
                "plusDays" | "minusDays" | "plusMonths" | "minusMonths" | "plusYears" | "minusYears" | "multipliedBy"
                | "negated" | "normalized",
            ) => Type::Builtin(BuiltinClass::Period),

            (BuiltinClass::DateTimeFormatter, "format") => Type::String,
            (BuiltinClass::DateTimeFormatter, "withResolverStyle" | "withLocale") => {
                Type::Builtin(BuiltinClass::DateTimeFormatter)
            }
            (BuiltinClass::DayOfWeek | BuiltinClass::Month, "plus" | "minus") if args.len() == 1 => Type::Builtin(bc),
            (BuiltinClass::DayOfWeek | BuiltinClass::Month | BuiltinClass::TextStyle | BuiltinClass::FormatStyle, "ordinal" | "compareTo") => Type::Int,
            (BuiltinClass::DayOfWeek | BuiltinClass::Month, "getDisplayName") => Type::String,
            (BuiltinClass::TextStyle | BuiltinClass::FormatStyle, "name") => Type::String,
            (
                BuiltinClass::Locale,
                "getLanguage" | "getCountry" | "toLanguageTag" | "getDisplayLanguage" | "getDisplayCountry" | "getDisplayName",
            ) => Type::String,
            (BuiltinClass::DayOfWeek, "getValue") => Type::Int,
            (BuiltinClass::DayOfWeek, "name") => Type::String,
            (BuiltinClass::Month, "getValue" | "length") => Type::Int,
            (BuiltinClass::Month, "name") => Type::String,
            (BuiltinClass::ChronoUnit, "between") => Type::Long,
            (BuiltinClass::ChronoUnit, "name") if args.is_empty() => Type::String,
            (BuiltinClass::Pattern, "matcher") => Type::Builtin(BuiltinClass::Matcher),
            (BuiltinClass::Pattern, "pattern") => Type::String,
            (BuiltinClass::Pattern, "flags") => Type::Int,
            (BuiltinClass::Pattern, "split") => Type::Array(ElemType::String, 1),
            (BuiltinClass::Pattern, "splitAsStream") => Type::Stream(ElemType::String),
            (BuiltinClass::Matcher, "results") => Type::Stream(ElemType::Builtin(BuiltinClass::Matcher)),
            (BuiltinClass::Matcher, "matches" | "lookingAt" | "find") => Type::Boolean,
            (BuiltinClass::Matcher, "group" | "replaceAll" | "replaceFirst") => Type::String,
            (BuiltinClass::Matcher, "groupCount" | "start" | "end") => Type::Int,
            (BuiltinClass::Matcher, "reset") => Type::Builtin(BuiltinClass::Matcher),

            (BuiltinClass::Scanner, "useDelimiter") => Type::Builtin(BuiltinClass::Scanner),
            (
                BuiltinClass::Scanner,
                "hasNext"
                | "hasNextLine"
                | "hasNextInt"
                | "hasNextLong"
                | "hasNextFloat"
                | "hasNextDouble"
                | "hasNextBoolean"
                | "nextBoolean",
            ) => Type::Boolean,
            (BuiltinClass::Scanner, "next" | "nextLine") => Type::String,
            (BuiltinClass::Scanner, "nextInt") => Type::Int,
            (BuiltinClass::Scanner, "nextLong") => Type::Long,
            (BuiltinClass::Scanner, "nextFloat") => Type::Float,
            (BuiltinClass::Scanner, "nextDouble") => Type::Double,
            (BuiltinClass::Scanner, "close") => Type::Void,

            (BuiltinClass::Base64Encoder, "withoutPadding") => Type::Builtin(BuiltinClass::Base64Encoder),
            (BuiltinClass::Base64Encoder, "encodeToString") => Type::String,
            (BuiltinClass::Base64Decoder, "decode") => Type::Array(ElemType::Int, 1),

            (BuiltinClass::HexFormat, "withUpperCase" | "withLowerCase") => Type::Builtin(BuiltinClass::HexFormat),
            (BuiltinClass::HexFormat, "formatHex" | "toHexDigits") => Type::String,
            (BuiltinClass::HexFormat, "parseHex") => Type::Array(ElemType::Int, 1),
            (BuiltinClass::HexFormat, "fromHexDigits") => Type::Int,

            (BuiltinClass::BitSet, _) if bitset_method(method, &call_args[1..]).is_some() => {
                let (params, ret) = bitset_method(method, &call_args[1..]).unwrap_or((Vec::new(), Type::Error));
                let mut params = params.into_iter().zip(args);
                for (value, (ty, arg)) in call_args[1..].iter_mut().zip(&mut params) {
                    let context = format!("BitSet.{method} の引数");
                    *value = self.coerce_to_primitive(value.clone(), ty, arg.span, &context);
                }
                ret
            }

            (BuiltinClass::IntSummaryStatistics, "accept" | "combine") => Type::Void,
            (BuiltinClass::IntSummaryStatistics, "getMin" | "getMax") => Type::Int,
            (BuiltinClass::IntSummaryStatistics, "getCount" | "getSum") => Type::Long,
            (BuiltinClass::LongSummaryStatistics, "accept" | "combine") => Type::Void,
            (BuiltinClass::LongSummaryStatistics, "getCount" | "getSum" | "getMin" | "getMax") => Type::Long,
            (BuiltinClass::LongSummaryStatistics, "getAverage") => Type::Double,
            (BuiltinClass::IntSummaryStatistics, "getAverage") => Type::Double,

            (BuiltinClass::DoubleSummaryStatistics, "accept") => Type::Void,
            (BuiltinClass::DoubleSummaryStatistics, "getCount") => Type::Long,
            (BuiltinClass::DoubleSummaryStatistics, "getSum" | "getMin" | "getMax" | "getAverage") => Type::Double,

            (BuiltinClass::OptionalInt, "isPresent" | "isEmpty") => Type::Boolean,
            (BuiltinClass::OptionalInt, "getAsInt" | "orElse") => Type::Int,
            (BuiltinClass::OptionalDouble, "isPresent" | "isEmpty") => Type::Boolean,
            (BuiltinClass::OptionalDouble, "getAsDouble" | "orElse") => Type::Double,

            (BuiltinClass::Charset, "name") => Type::String,

            (BuiltinClass::DecimalFormat | BuiltinClass::NumberFormat, "format") => Type::String,
            (
                BuiltinClass::DecimalFormat | BuiltinClass::NumberFormat,
                "setMaximumFractionDigits" | "setMinimumFractionDigits" | "setMinimumIntegerDigits" | "setGroupingUsed" | "setRoundingMode",
            ) => Type::Void,
            (
                BuiltinClass::DecimalFormat | BuiltinClass::NumberFormat,
                "getMaximumFractionDigits" | "getMinimumFractionDigits" | "getMinimumIntegerDigits",
            ) => Type::Int,
            (BuiltinClass::DecimalFormat | BuiltinClass::NumberFormat, "isGroupingUsed") => Type::Boolean,
            (BuiltinClass::DecimalFormat | BuiltinClass::NumberFormat, "getRoundingMode") => {
                Type::Builtin(BuiltinClass::RoundingMode)
            }
            (
                BuiltinClass::DecimalFormat,
                "setGroupingSize" | "setDecimalSeparatorAlwaysShown" | "setPositivePrefix" | "setPositiveSuffix"
                | "setNegativePrefix" | "setNegativeSuffix",
            ) => Type::Void,

            (BuiltinClass::Year, "isLeap") => Type::Boolean,
            (BuiltinClass::Year, "getValue" | "length") => Type::Int,
            (BuiltinClass::Year, "plusYears" | "minusYears") => Type::Builtin(BuiltinClass::Year),

            (BuiltinClass::YearMonth, "getYear" | "getMonthValue" | "lengthOfMonth") => Type::Int,
            (BuiltinClass::YearMonth, "atDay" | "atEndOfMonth") => Type::Builtin(BuiltinClass::LocalDate),
            (BuiltinClass::YearMonth, "plusMonths" | "minusMonths") => Type::Builtin(BuiltinClass::YearMonth),

            (BuiltinClass::MonthDay, "getMonthValue" | "getDayOfMonth") => Type::Int,
            (BuiltinClass::MonthDay, "atYear") => Type::Builtin(BuiltinClass::LocalDate),

            (BuiltinClass::ZoneId | BuiltinClass::ZoneOffset, "getId") => Type::String,
            (BuiltinClass::ZoneOffset, "getTotalSeconds" | "compareTo") => Type::Int,

            (BuiltinClass::ZonedDateTime, "toLocalDateTime") => Type::Builtin(BuiltinClass::LocalDateTime),
            (BuiltinClass::ZonedDateTime, "toLocalDate") => Type::Builtin(BuiltinClass::LocalDate),
            (BuiltinClass::ZonedDateTime, "toLocalTime") => Type::Builtin(BuiltinClass::LocalTime),
            (BuiltinClass::ZonedDateTime, "format") => Type::String,
            (
                BuiltinClass::ZonedDateTime,
                "getYear" | "getMonthValue" | "getDayOfMonth" | "getDayOfYear" | "getHour" | "getMinute" | "getSecond"
                | "getNano",
            ) => Type::Int,
            (BuiltinClass::ZonedDateTime, "getMonth") => Type::Builtin(BuiltinClass::Month),
            (BuiltinClass::ZonedDateTime, "getDayOfWeek") => Type::Builtin(BuiltinClass::DayOfWeek),
            (
                BuiltinClass::ZonedDateTime,
                "withZoneSameInstant" | "withZoneSameLocal" | "plusYears" | "minusYears" | "plusMonths" | "minusMonths"
                | "plusWeeks" | "minusWeeks" | "plusDays" | "minusDays" | "plusHours" | "minusHours" | "plusMinutes"
                | "minusMinutes" | "plusSeconds" | "minusSeconds",
            ) => Type::Builtin(BuiltinClass::ZonedDateTime),
            (BuiltinClass::ZonedDateTime, "isBefore" | "isAfter" | "isEqual") => Type::Boolean,
            (BuiltinClass::ZonedDateTime, "toEpochSecond") => Type::Long,
            (BuiltinClass::ZonedDateTime, "getOffset") => Type::Builtin(BuiltinClass::ZoneOffset),
            (BuiltinClass::LocalDateTime | BuiltinClass::Instant, "atZone") => Type::Builtin(BuiltinClass::ZonedDateTime),
            (BuiltinClass::ZonedDateTime, "toInstant") => Type::Builtin(BuiltinClass::Instant),
            (BuiltinClass::ZonedDateTime, "getZone") => Type::Builtin(BuiltinClass::ZoneId),
            (BuiltinClass::MapEntry, "getKey" | "getValue") => Type::Any,
            (BuiltinClass::Iterator, "hasNext" | "hasPrevious") => Type::Boolean,
            (BuiltinClass::Iterator, "next" | "previous") => {
                self.iterated_type(&call_args[0]).filter(|&t| t != Type::Object).unwrap_or(Type::Any)
            }
            (BuiltinClass::Iterator, "nextIndex" | "previousIndex") => Type::Int,
            (BuiltinClass::Iterator, "remove" | "set" | "add" | "forEachRemaining") => Type::Void,
            (BuiltinClass::PriorityQueue, "add" | "offer") if args.len() == 1 => {
                let elem = self.priority_queue_elem(&call_args[0]).to_type();
                self.rejects_primitive(&call_args[1], elem, args[0].span, &format!("PriorityQueue.{method} の引数"));
                Type::Boolean
            }
            (BuiltinClass::PriorityQueue, "addAll" | "contains" | "isEmpty") => Type::Boolean,
            (BuiltinClass::PriorityQueue, "remove") if !args.is_empty() => Type::Boolean,
            (BuiltinClass::PriorityQueue, "poll" | "peek" | "remove" | "element") => {
                match self.priority_queue_elem(&call_args[0]) {
                    ElemType::Object => Type::Any,
                    e => e.to_type(),
                }
            }
            (BuiltinClass::PriorityQueue, "size") => Type::Int,
            (BuiltinClass::PriorityQueue, "clear") => Type::Void,
            (BuiltinClass::StringTokenizer, "hasMoreTokens" | "hasMoreElements") => Type::Boolean,
            (BuiltinClass::StringTokenizer, "nextToken" | "nextElement") => Type::String,
            (BuiltinClass::StringTokenizer, "countTokens") => Type::Int,
            _ => {
                self.error(
                    format!("{} 型にメソッド '.{}' は存在しません", bc.display_name(), method),
                    span,
                );
                return TypedExpr { kind: TypedExprKind::NullLit, ty: Type::Error, line };
            }
        };
        TypedExpr {
            kind: TypedExprKind::CallNative {
                name: format!("{}::{}", bc.display_name(), method),
                args: call_args,
            },
            ty: ret_ty,
            line,
        }
    }

    fn analyze_pattern(
        &mut self,
        pat: &Pattern,
        expected_ty: Option<Type>,
        is_boxed: bool,
        span: Span,
    ) -> TypedPattern {
        match pat {
            Pattern::Binding { ty, var_name } => {
                let resolved_ty = match ty {
                    None => expected_ty.unwrap_or(Type::Object),
                    Some(tr) if tr.base == TypeAnn::Var => expected_ty.unwrap_or(Type::Object),
                    Some(tr) => self.resolve_type_ref(tr, span, false, true),
                };
                let need_check = match (ty, expected_ty) {
                    (Some(tr), Some(exp))
                        if tr.base != TypeAnn::Var && (resolved_ty != exp || self.is_object_like_ref(tr)) =>
                    {
                        Some(self.type_ref_to_tag(tr, resolved_ty, span))
                    }
                    _ => None,
                };
                if let (Some(_), Some(expected)) = (ty, expected_ty) {
                    self.check_related(expected, resolved_ty, span);
                }
                let slot = if var_name == "_" {
                    None
                } else {
                    let s = self.next_slot;
                    self.next_slot += 1;
                    if self.next_slot > self.max_slot {
                        self.max_slot = self.next_slot;
                    }
                    if let Some(scope) = self.scopes.last_mut() {
                        scope.insert(
                            var_name.clone(),
                            LocalVar {
                                slot: s,
                                ty: resolved_ty,
                                is_final: false,
                                initialized: true,
                                reassigned: false,
                                captured: false,
                                boxed_int_group: None,
                                is_boxed: match ty {
                                    Some(tr) if tr.base != TypeAnn::Var => tr.base.is_boxed_primitive(),
                                    _ => is_boxed,
                                },
                                narrow_bits: 0,
                                generic_arg0: None,
                                is_primitive: false,
                    is_declared_object: false,
                    written: None,
                    array_kind: None,
                                maybe_assigned: false,
                                constant: None,
                                int_width: 0,
                                is_read_only: false,
                            },
                        );
                    }
                    Some(s)
                };
                TypedPattern::Binding {
                    tag: need_check,
                    slot,
                }
            }
            Pattern::Record { record_ty, components } => {
                let rec_t = self.resolve_type_ref(record_ty, span, false, false);
                let Type::Class(cid) = rec_t else {
                    self.error("レコードパターンには record 型が必要です", span);
                    return TypedPattern::Binding { tag: None, slot: None };
                };
                let cid = match expected_ty {
                    Some(Type::Class(e)) if self.origin(e) == cid => e,
                    _ => cid,
                };
                let cls_fields = self.classes[cid as usize].fields.clone();
                if !self.classes[cid as usize].is_record {
                    self.error(
                        format!("'{}' は record ではないためデコンストラクションできません", self.classes[cid as usize].name),
                        span,
                    );
                    return TypedPattern::Binding { tag: None, slot: None };
                }
                if components.len() != cls_fields.len() {
                    self.error(
                        format!(
                            "レコード '{}' のコンポーネント数が一致しません（期待: {}個、実際: {}個）",
                            self.classes[cid as usize].name,
                            cls_fields.len(),
                            components.len()
                        ),
                        span,
                    );
                }
                let mut typed_comps = Vec::with_capacity(components.len());
                for (comp_pat, field) in components.iter().zip(cls_fields.iter()) {
                    let temp_slot = self.next_slot;
                    self.next_slot += 1;
                    if self.next_slot > self.max_slot {
                        self.max_slot = self.next_slot;
                    }
                    let sub = self.analyze_pattern(comp_pat, Some(field.ty), field.is_boxed, span);
                    let accessor = self.classes[cid as usize].methods.get(&field.name).and_then(|methods| {
                        let custom = |m: &&ClassMethodInfo| m.params.is_empty() && self.custom_accessors.contains(&m.func_id);
                        methods.iter().find(custom).map(|m| m.func_id)
                    });
                    typed_comps.push(TypedComponent { field: field.idx, temp_slot, accessor, pattern: sub });
                }
                TypedPattern::Record {
                    tag: TypeTag::Class(self.origin(cid)),
                    components: typed_comps,
                }
            }
        }
    }

    fn check_compact_static_new(&mut self, class_name: &str, span: Span) {
        if let Some(&cid) = self.class_name_to_id.get(class_name) {
            if self.is_compact_source
                && self.in_static_method
                && !self.classes[cid as usize].is_static_nested
                && !self.classes[cid as usize].is_record
                && !self.classes[cid as usize].is_enum
                && !self.classes[cid as usize].is_interface
            {
                self.error(
                    format!(
                        "static コンテキストから非 static クラス '{}' をインスタンス化できません（メソッドから static を外すか、クラスに static を付けてください）",
                        class_name
                    ),
                    span,
                );
            }
        }
    }

    fn is_object_like_ref(&self, ty: &TypeRef) -> bool {
        matches!(&ty.base, TypeAnn::Named(n) if ty.dims == 0 && self.is_object_like(n))
    }

    /// `Object` として扱う、java.lang の型
    fn is_object_like(&self, name: &str) -> bool {
        matches!(name, "Number" | "Comparable" | "Cloneable")
            && !self.class_name_to_id.contains_key(name)
            && self.lookup_type_param(name).is_none()
    }

    fn push_type_params(&mut self, tps: &[(String, Option<String>)]) {
        let mut map = HashMap::new();
        for (name, bound) in tps {
            if bound.as_deref() == Some("Number") {
                self.number_type_params.insert(name.clone());
            } else {
                self.number_type_params.remove(name);
            }
            let ty = if let Some(bname) = bound {
                if let Some(&cid) = self.class_name_to_id.get(bname) {
                    Type::Class(cid)
                } else {
                    Type::Any
                }
            } else {
                Type::Any
            };
            let kind = declared::bound_kind(bound.as_deref()).filter(|_| !self.multi_bound_params.contains(name));
            if let Some(kind) = kind {
                map.insert(declared::bound_key(name), kind);
            }
            map.insert(name.clone(), ty);
        }
        self.active_type_params.push(map);
    }

    fn pop_type_params(&mut self) {
        self.active_type_params.pop();
    }

    fn lookup_type_param(&self, name: &str) -> Option<Type> {
        for frame in self.active_type_params.iter().rev() {
            if let Some(&ty) = frame.get(name) {
                return Some(ty);
            }
        }
        None
    }

    /// `type_to_tag` と同じだが、`Type` では区別しない型を、書かれた型名から補う
    fn type_ref_to_tag(&mut self, written: &TypeRef, target: Type, span: Span) -> TypeTag {
        if target.is_array() {
            return TypeTag::Array(self.written_array_type(&written.base, target));
        }
        if let (0, TypeAnn::Named(name)) = (written.dims, &written.base) {
            match name.as_str() {
                "Number" if self.is_object_like(name) => return TypeTag::Number,
                "Comparable" if self.is_object_like(name) => return TypeTag::Comparable,
                "CharSequence" if target == Type::String => return TypeTag::CharSequence,
                _ => {}
            }
        }
        self.type_to_tag(target, span)
    }

    fn type_to_tag(&mut self, target: Type, span: Span) -> TypeTag {
        match target {
            Type::String => TypeTag::String,
            Type::Int => TypeTag::Int,
            Type::Long => TypeTag::Long,
            Type::Float => TypeTag::Float,
            Type::Double => TypeTag::Double,
            Type::Char => TypeTag::Char,
            Type::Boolean => TypeTag::Boolean,
            Type::Class(cid) => TypeTag::Class(self.origin(cid)),
            Type::Builtin(bc) => TypeTag::Builtin(bc),
            Type::Array(..) => TypeTag::Array(self.array_type(target, None, 0)),
            Type::List(_) => TypeTag::List,
            Type::Collection(_) => TypeTag::Collection,
            Type::Set(_) => TypeTag::Set,
            Type::Map(_, _) => TypeTag::Map,
            Type::Optional(_) => TypeTag::Optional,
            Type::Object | Type::Any => TypeTag::Object,
            Type::Exception(i) => TypeTag::Exception(i),
            _ => {
                if target != Type::Error {
                    self.error(
                        format!(
                            "型パターン / instanceof に使用できない型です（{} 型）",
                            self.format_type(target)
                        ),
                        span,
                    );
                }
                TypeTag::Object
            }
        }
    }

    fn error(&mut self, message: impl Into<String>, span: Span) {
        self.diagnostics.push(Diagnostic::type_err(message, span));
    }
}

/// ソースに書かれたとおりのクラス名（同名のクラスに付けた `#番号` や `#$外側の名前` を除く）
fn source_name(name: &str) -> &str {
    name.split('#').next().unwrap_or(name)
}

fn type_ann_of_name(name: &str) -> TypeAnn {
    match name {
        "int" => TypeAnn::Int,
        "long" => TypeAnn::Long,
        "short" => TypeAnn::Short,
        "byte" => TypeAnn::Byte,
        "double" => TypeAnn::Double,
        "float" => TypeAnn::Float,
        "char" => TypeAnn::Char,
        "boolean" => TypeAnn::Boolean,
        "Integer" => TypeAnn::BoxedInt,
        "Long" => TypeAnn::BoxedLong,
        "Short" => TypeAnn::BoxedShort,
        "Byte" => TypeAnn::BoxedByte,
        "Double" => TypeAnn::BoxedDouble,
        "Float" => TypeAnn::BoxedFloat,
        "Character" => TypeAnn::BoxedChar,
        "Boolean" => TypeAnn::BoxedBoolean,
        "String" => TypeAnn::String,
        "Object" => TypeAnn::Object,
        "StringBuilder" | "StringBuffer" => TypeAnn::StringBuilder,
        "List" | "ArrayList" => TypeAnn::List,
        "Set" => TypeAnn::Set,
        "Map" => TypeAnn::Map,
        _ => TypeAnn::Named(name.to_string()),
    }
}

/// 最後の引数の関数が返す値を、結果とする Collector
fn finish_collecting(native: &str, args: Vec<TypedExpr>, line: u32) -> TypedExpr {
    let ty = match args.last().map(|f| f.ty) {
        Some(Type::Function(_, r) | Type::BiFunction(_, _, r)) if r != ElemType::Object => r.to_type(),
        Some(Type::Function(..) | Type::BiFunction(..)) => Type::Any,
        _ => Type::Error,
    };
    TypedExpr { kind: TypedExprKind::CallNative { name: native.to_string(), args }, ty, line }
}

/// 引数と戻り値の型が決まっている、基本型のクラスの static メソッド
fn small_static_signature(class_name: &str, method: &str, arg_count: usize) -> Option<(&'static [Type], Type)> {
    use Type::{Char, Double, Float, Int, Long, String};
    const INT: &[Type] = &[Int];
    const INTS: &[Type] = &[Int, Int];
    let (params, ret): (&'static [Type], Type) = match (class_name, method) {
        ("Short", "parseShort") | ("Byte", "parseByte") => (&[String], Int),
        ("Short" | "Byte", "valueOf" | "hashCode" | "toUnsignedInt") => (INT, Int),
        ("Short" | "Byte", "toString") => (INT, String),
        ("Short" | "Byte", "compare") => (INTS, Int),
        ("Double", "toString") => (&[Double], String),
        ("Float", "toString") => (&[Float], String),
        ("Character", "forDigit") => (INTS, Char),
        ("Character", "digit") => (&[Char, Int], Int),
        ("Integer", "reverse" | "reverseBytes" | "highestOneBit" | "lowestOneBit") => (INT, Int),
        ("Integer", "rotateLeft" | "rotateRight") => (INTS, Int),
        ("Integer", "decode") => (&[String], Int),
        ("Integer", "compareUnsigned" | "divideUnsigned" | "remainderUnsigned") => (INTS, Int),
        ("Long", "compareUnsigned") => (&[Long, Long], Int),
        ("Long", "divideUnsigned" | "remainderUnsigned") => (&[Long, Long], Long),
        ("Math", "fma") => (&[Double, Double, Double], Double),
        ("Long", "reverse" | "reverseBytes" | "highestOneBit" | "lowestOneBit") => (&[Long], Long),
        ("Long", "rotateLeft" | "rotateRight") => (&[Long, Int], Long),
        _ => return None,
    };
    (params.len() == arg_count).then_some((params, ret))
}

fn is_builtin_exception_name(name: &str) -> bool {
    exceptions::index_of(name).is_some()
}

fn type_to_elem_opt(ty: Type) -> Option<ElemType> {
    ElemType::from_type(ty)
}

fn default_typed_expr(ty: Type, line: u32) -> TypedExpr {
    let kind = match ty {
        Type::Int => TypedExprKind::IntLit(0),
        Type::Long => TypedExprKind::LongLit(0),
        Type::Float => TypedExprKind::FloatLit(0.0),
        Type::Double => TypedExprKind::DoubleLit(0.0),
        Type::Char => TypedExprKind::CharLit(0),
        Type::Boolean => TypedExprKind::BoolLit(false),
        _ => TypedExprKind::NullLit,
    };
    TypedExpr { kind, ty, line }
}

fn type_to_default_elem(ty: Type) -> ElemType {
    match ty {
        Type::Int => ElemType::Int,
        Type::Long => ElemType::Long,
        Type::Float => ElemType::Float,
        Type::Double => ElemType::Double,
        Type::Char => ElemType::Char,
        Type::Boolean => ElemType::Boolean,
        Type::Class(id) => ElemType::Class(id),
        _ => ElemType::String,
    }
}

fn promote_char_to_int(expr: TypedExpr) -> TypedExpr {
    if expr.ty != Type::Char {
        return expr;
    }
    let line = expr.line;
    TypedExpr {
        kind: TypedExprKind::CharToInt(Box::new(expr)),
        ty: Type::Int,
        line,
    }
}

#[allow(dead_code)]
fn promote_to_double(expr: TypedExpr) -> TypedExpr {
    if expr.ty == Type::Double {
        return expr;
    }
    let expr = if expr.ty == Type::Char {
        promote_char_to_int(expr)
    } else {
        expr
    };
    let line = expr.line;
    TypedExpr {
        kind: TypedExprKind::IntToDouble(Box::new(expr)),
        ty: Type::Double,
        line,
    }
}

fn convert_numeric(expr: TypedExpr, target: Type) -> TypedExpr {
    if expr.ty == target {
        return expr;
    }
    let from = expr.ty;
    let line = expr.line;
    TypedExpr {
        kind: TypedExprKind::ConvertNum {
            expr: Box::new(expr),
            from,
            to: target,
        },
        ty: target,
        line,
    }
}

fn unify_numeric(left: TypedExpr, right: TypedExpr) -> (Type, TypedExpr, TypedExpr) {
    let target = if left.ty == Type::Double || right.ty == Type::Double {
        Type::Double
    } else if left.ty == Type::Float || right.ty == Type::Float {
        Type::Float
    } else if left.ty == Type::Long || right.ty == Type::Long {
        Type::Long
    } else {
        Type::Int
    };
    (target, convert_numeric(left, target), convert_numeric(right, target))
}

/// `IntStream` / `LongStream` / `DoubleStream` に当たる式なら true。
/// 型の上では `Stream<Integer>` などと区別しないため、式の形から判断する
/// コンパイル時に決まる定数式か（JLS 15.29）。`names` は、同じクラスで先に宣言した定数
fn is_constant_expr(expr: &Expr, names: &[String]) -> bool {
    let is_constant = |e: &Expr| is_constant_expr(e, names);
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::LongLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::DoubleLit(_)
        | ExprKind::CharLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StringLit(_) => true,
        ExprKind::Ident(name) => names.contains(name),
        ExprKind::Unary { operand, .. } => is_constant(operand),
        // 0 で割る式は定数ではない
        ExprKind::Binary { op: BinaryOp::Div | BinaryOp::Mod, left, right } => {
            is_constant(left) && matches!(right.kind, ExprKind::IntLit(1..) | ExprKind::DoubleLit(_))
        }
        ExprKind::Binary { left, right, .. } => is_constant(left) && is_constant(right),
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            is_constant(cond) && is_constant(then_expr) && is_constant(else_expr)
        }
        ExprKind::Cast { target_ty, expr } => {
            (target_ty.is_primitive() || matches!(target_ty, TypeAnn::String)) && is_constant(expr)
        }
        _ => false,
    }
}

fn is_primitive_stream(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::CallNative { name, args } => match name.as_str() {
            "String::chars" | "Stream::mapToInt" | "Stream::mapToLong" | "Stream::mapToDouble" => true,
            "LongStream::range" | "LongStream::rangeClosed" => true,
            "Stream::takeWhile" | "Stream::dropWhile" => args.first().is_some_and(is_primitive_stream),
            _ => false,
        },
        TypedExprKind::CallBuiltin { builtin, args } => match builtin {
            BuiltinId::StreamRange | BuiltinId::StreamRangeClosed => true,
            BuiltinId::StreamFromCollection => args.first().is_some_and(|a| {
                matches!(a.ty, Type::Array(ElemType::Int | ElemType::Long | ElemType::Double, 1))
            }),
            BuiltinId::StreamFilter
            | BuiltinId::StreamPeek
            | BuiltinId::StreamDistinct
            | BuiltinId::StreamSorted
            | BuiltinId::StreamLimit
            | BuiltinId::StreamSkip => args.first().is_some_and(is_primitive_stream),
            _ => false,
        },
        _ => false,
    }
}

/// `String` や、基本型とそのラッパー型
fn is_plain_value(ty: Type) -> bool {
    ty.is_numeric() || matches!(ty, Type::Char | Type::Boolean | Type::String)
}

/// `List` と `ArrayList` のように、同じものとして扱っていても、書かれている型の名前が違うか
fn has_other_names(a: &MethodDecl, b: &MethodDecl) -> bool {
    let is_other = |(p, q): (&Param, &Param)| {
        !matches!(p.ty.base, TypeAnn::Named(_)) && !p.type_name.is_empty() && !q.type_name.is_empty() && p.type_name != q.type_name
    };
    a.params.iter().zip(&b.params).any(is_other)
}

fn error_typed_expr(line: u32) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::NullLit,
        ty: Type::Error,
        line,
    }
}

/// `Type` では int として扱う byte / short の幅（それ以外は 0）
fn narrow_bits_of(ty: &TypeRef) -> u8 {
    match ty.base {
        TypeAnn::Byte if ty.dims == 0 => 8,
        TypeAnn::Short if ty.dims == 0 => 16,
        _ => 0,
    }
}

/// `CharSequence` の引数に渡した `StringBuilder` を、文字列にする
fn char_sequence(expr: TypedExpr) -> TypedExpr {
    if expr.ty == Type::StringBuilder {
        to_string_if_needed(expr)
    } else {
        expr
    }
}

/// `s.indexOf(97)` のように、文字コードで渡した文字
fn code_point_text(expr: TypedExpr) -> TypedExpr {
    let line = expr.line;
    TypedExpr {
        kind: TypedExprKind::CallNative { name: "Character::toString".to_string(), args: vec![expr] },
        ty: Type::String,
        line,
    }
}

/// `String.format("%s %s", 配列)` のように、可変長引数へ配列をそのまま渡しているか

fn to_string_if_needed(expr: TypedExpr) -> TypedExpr {
    if expr.ty == Type::String {
        return expr;
    }
    let line = expr.line;
    TypedExpr {
        kind: TypedExprKind::ToString(Box::new(expr)),
        ty: Type::String,
        line,
    }
}

impl Analyzer {
    fn to_string_with_array_prefix(&self, expr: TypedExpr) -> TypedExpr {
        if let Type::Array(elem, dims) = expr.ty {
            let line = expr.line;
            let elem_desc = match elem {
                ElemType::Int => "I".to_string(),
                ElemType::Long => "J".to_string(),
                ElemType::Double => "D".to_string(),
                ElemType::Float => "F".to_string(),
                ElemType::Boolean => "Z".to_string(),
                ElemType::Char => "C".to_string(),
                ElemType::String => "Ljava.lang.String;".to_string(),
                ElemType::Class(cid) => {
                    let jvm_name = self
                        .classes
                        .get(cid as usize)
                        .map(|c| c.jvm_name.as_str())
                        .unwrap_or("java.lang.Object");
                    format!("L{};", jvm_name)
                }
                _ => "Ljava.lang.Object;".to_string(),
            };
            let prefix = format!("{}{}", "[".repeat(dims as usize), elem_desc);
            return TypedExpr {
                kind: TypedExprKind::CallNative {
                    name: "Array::toStringWithPrefix".to_string(),
                    args: vec![
                        expr,
                        TypedExpr {
                            kind: TypedExprKind::StringLit(prefix),
                            ty: Type::String,
                            line,
                        },
                    ],
                },
                ty: Type::String,
                line,
            };
        }
        to_string_if_needed(expr)
    }
}

/// `List<Integer>[] g = new ArrayList[3];` のような、型引数のない要素の配列の代入
fn is_raw_collection_array(from: Type, to: Type) -> bool {
    use SimpleElemType::Object;
    match (from, to) {
        (Type::Array(a, d1), Type::Array(b, d2)) => {
            d1 == d2
                && matches!(
                    (a, b),
                    (ElemType::List(Object), ElemType::List(_))
                        | (ElemType::Set(Object), ElemType::Set(_))
                        | (ElemType::Map(Object, Object), ElemType::Map(_, _))
                )
        }
        _ => false,
    }
}

fn extract_java_qualified_class(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::FieldAccess { target, name } => {
            let mut cur = target.as_ref();
            loop {
                match &cur.kind {
                    ExprKind::Ident(root) if root == "java" => return Some(name.clone()),
                    ExprKind::FieldAccess { target: inner, .. } => cur = inner.as_ref(),
                    _ => return None,
                }
            }
        }
        _ => None,
    }
}

fn is_close_typo(actual: &str, candidate: &str) -> bool {
    let a: Vec<char> = actual.chars().collect();
    let b: Vec<char> = candidate.chars().collect();
    let m = a.len();
    let n = b.len();
    if m.abs_diff(n) > 2 {
        return false;
    }
    let mut dp = vec![vec![0usize; n + 1]; m + 1];
    for (i, row) in dp.iter_mut().enumerate().take(m + 1) {
        row[0] = i;
    }
    for (j, cell) in dp[0].iter_mut().enumerate().take(n + 1) {
        *cell = j;
    }
    for i in 1..=m {
        for j in 1..=n {
            let cost = if a[i - 1] == b[j - 1] { 0 } else { 1 };
            dp[i][j] = (dp[i - 1][j] + 1)
                .min(dp[i][j - 1] + 1)
                .min(dp[i - 1][j - 1] + cost);
        }
    }
    dp[m][n] <= 2
}

/// `IntStream.max()` などの結果を、`OptionalInt`・`OptionalLong`・`OptionalDouble` にする
fn to_primitive_optional(expr: TypedExpr) -> TypedExpr {
    let class = match expr.ty {
        Type::Optional(ElemType::Int) => BuiltinClass::OptionalInt,
        Type::Optional(ElemType::Long) => BuiltinClass::OptionalLong,
        Type::Optional(ElemType::Double) => BuiltinClass::OptionalDouble,
        _ => return expr,
    };
    let line = expr.line;
    TypedExpr {
        kind: TypedExprKind::CallNative { name: format!("{}::from", class.display_name()), args: vec![expr] },
        ty: Type::Builtin(class),
        line,
    }
}

/// `Random` のメソッドの、引数の型と戻り値の型
/// `BitSet` のメソッドの（引数の型, 戻り値の型）
fn bitset_method(method: &str, args: &[TypedExpr]) -> Option<(Vec<Type>, Type)> {
    let bit_set = Type::Builtin(BuiltinClass::BitSet);
    Some(match (method, args.len()) {
        ("set" | "clear" | "flip", 1) => (vec![Type::Int], Type::Void),
        ("set", 2) if args[1].ty == Type::Boolean => (vec![Type::Int, Type::Boolean], Type::Void),
        ("set" | "clear" | "flip", 2) => (vec![Type::Int, Type::Int], Type::Void),
        ("set", 3) => (vec![Type::Int, Type::Int, Type::Boolean], Type::Void),
        ("clear", 0) => (Vec::new(), Type::Void),
        ("get", 1) => (vec![Type::Int], Type::Boolean),
        ("get", 2) => (vec![Type::Int, Type::Int], bit_set),
        ("and" | "or" | "xor" | "andNot", 1) => (vec![bit_set], Type::Void),
        ("isEmpty", 0) => (Vec::new(), Type::Boolean),
        ("cardinality" | "length", 0) => (Vec::new(), Type::Int),
        ("nextSetBit", 1) => (vec![Type::Int], Type::Int),
        _ => return None,
    })
}

fn random_method(method: &str, arg_count: usize) -> Option<(Type, Type)> {
    Some(match (method, arg_count) {
        ("setSeed", 1) => (Type::Long, Type::Void),
        ("nextInt", 0..=2) => (Type::Int, Type::Int),
        ("nextLong", 0..=2) => (Type::Long, Type::Long),
        ("nextDouble", 0..=2) => (Type::Double, Type::Double),
        ("nextFloat", 0) => (Type::Float, Type::Float),
        ("nextBoolean", 0) => (Type::Boolean, Type::Boolean),
        ("nextGaussian", 0) => (Type::Double, Type::Double),
        ("ints", 0..=3) => (Type::Int, Type::Stream(ElemType::Int)),
        ("longs", 0..=3) => (Type::Long, Type::Stream(ElemType::Long)),
        ("doubles", 0..=3) => (Type::Double, Type::Stream(ElemType::Double)),
        _ => return None,
    })
}

fn switch_label_key(expr: &TypedExpr) -> Option<String> {
    match &expr.kind {
        TypedExprKind::IntLit(n) => Some(format!("int:{}", n)),
        TypedExprKind::LongLit(n) => Some(format!("long:{}", n)),
        TypedExprKind::CharLit(c) => Some(format!("int:{}", c)),
        TypedExprKind::BoolLit(b) => Some(format!("bool:{}", b)),
        TypedExprKind::StringLit(s) => Some(format!("str:{}", s)),
        TypedExprKind::GlobalGet(slot) => Some(format!("global:{}", slot)),
        TypedExprKind::CallNative { name, args } if name == "DayOfWeek::const" || name == "Month::const" => {
            args.first().and_then(switch_label_key)
        }
        _ => None,
    }
}
