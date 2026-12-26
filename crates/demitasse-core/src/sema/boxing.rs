//! `Integer` の値を `int` として使う場所（アンボクシング）。
//! `null` かもしれない値には、`NullPointerException` を起こす検査を付ける。

use super::*;

/// 配列の要素が基本型か、`Integer` などのラッパー型か
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ArrayKind {
    Primitive,
    Boxed,
}

impl ArrayKind {
    pub(super) fn of(ty: &TypeRef) -> Option<Self> {
        match &ty.base {
            _ if ty.dims == 0 => None,
            base if base.is_primitive() => Some(Self::Primitive),
            base if base.is_boxed_primitive() => Some(Self::Boxed),
            _ => None,
        }
    }
}

/// ラムダ式が基本型の値を返す、標準の関数型インターフェースか
fn returns_primitive(interface: &str) -> bool {
    let to_primitive = ["ToInt", "ToLong", "ToDouble"].iter().any(|s| interface.starts_with(s));
    to_primitive
        || interface.ends_with("Predicate")
        || interface.ends_with("ToIntFunction")
        || interface.ends_with("ToLongFunction")
        || interface.ends_with("ToDoubleFunction")
        || interface == "BooleanSupplier"
        || ["Int", "Long", "Double"].iter().any(|p| {
            interface.strip_prefix(p).is_some_and(|rest| matches!(rest, "Supplier" | "UnaryOperator" | "BinaryOperator"))
        })
}

/// `IntConsumer` のように、ラムダ式の引数がすべて基本型になる、標準の関数型インターフェースか
pub(super) fn takes_primitive(ty: &TypeRef) -> bool {
    let TypeAnn::Named(name) = &ty.base else { return false };
    ["Int", "Long", "Double"].iter().any(|p| name.strip_prefix(p).is_some_and(|rest| rest.starts_with(char::is_uppercase)))
        && ["Consumer", "Function", "Predicate", "UnaryOperator", "BinaryOperator"].iter().any(|s| name.ends_with(s))
}

/// 渡したラムダ式の結果を、基本型として使うメソッドか
fn uses_primitive_result(method: &str) -> bool {
    let kinds = ["Int", "Long", "Double"];
    let prefixes = ["mapTo", "summing", "averaging", "summarizing", "comparing", "thenComparing"];
    prefixes.iter().any(|p| method.strip_prefix(p).is_some_and(|kind| kinds.contains(&kind)))
}

/// 要素を `Integer` などのラッパー型で持つ、標準ライブラリの型か（`OptionalInt` は `int` で持つ）
fn holds_elements(ty: Type) -> bool {
    match ty {
        Type::List(_) | Type::Collection(_) | Type::Set(_) | Type::Map(..) | Type::MapEntry(..) | Type::Optional(_) => true,
        Type::Builtin(bc) => matches!(bc, BuiltinClass::Iterator | BuiltinClass::PriorityQueue),
        _ => false,
    }
}

/// `size` や `indexOf` のような `int` ではなく、入れておいた要素を返すメソッドか
fn returns_element(method: &str) -> bool {
    let prefixes = ["get", "peek", "poll", "remove", "first", "last", "orElse", "compute", "floor", "ceiling", "higher", "lower"];
    let names = [
        "pop", "push", "element", "next", "previous", "max", "min", "merge",
        "put", "putIfAbsent", "replace", "set", "elementAt",
    ];
    prefixes.iter().any(|p| method.starts_with(p)) && method != "lastIndexOf" || names.contains(&method)
}

/// `map.putIfAbsent(k, v)` や `queue.poll()` のように、入れておいた要素（なければ `null`）を返す呼び出しか。
/// `list.remove(値)` や `set.remove(値)` のように、`boolean` を返すものは含めない
pub(super) fn is_element_result(expr: &TypedExpr) -> bool {
    let (args, is_named) = match &expr.kind {
        TypedExprKind::CallNative { name, args } => {
            let method = name.rsplit("::").next().unwrap_or(name);
            (args, returns_element(method) && !method.starts_with("getAs"))
        }
        TypedExprKind::CallBuiltin { builtin, args } => {
            use BuiltinId::*;
            (args, matches!(builtin, ListGet | ListSet | ListRemove | MapGet | MapGetOrDefault | MapPut | MapRemove | OptGet))
        }
        _ => return false,
    };
    let holds = |ty: Type| match ty {
        Type::List(e) | Type::Collection(e) | Type::Set(e) | Type::Optional(e) => e.to_type() == expr.ty,
        Type::Map(k, v) => k.to_type() == expr.ty || v.to_type() == expr.ty,
        Type::MapEntry(k, v) => k.to_elem().to_type() == expr.ty || v.to_elem().to_type() == expr.ty,
        _ => holds_elements(ty),
    };
    is_named && is_value_type(expr.ty) && args.first().is_some_and(|a| holds(a.ty))
}

pub(super) fn is_value_type(ty: Type) -> bool {
    ty.is_numeric() || ty == Type::Boolean
}

impl Analyzer {
    /// `String.format(Locale.US, "%tA", date)` を `String.format(Locale.$format(Locale.US, "%tA"), date)` に直す。
    /// 最初の引数が `Locale` でなければ `None`
    pub(super) fn localized_format_args(&mut self, name: &str, args: &[Expr]) -> Option<Vec<Expr>> {
        let [locale, format, rest @ ..] = args else { return None };
        if !matches!(name, "format" | "printf") || !self.is_locale(locale) {
            return None;
        }
        let span = format.span;
        let owner = Expr { kind: ExprKind::Ident("Locale".to_string()), span };
        let marked = ExprKind::MethodCall {
            target: Some(Box::new(owner)),
            name: "$format".to_string(),
            args: vec![locale.clone(), format.clone()],
        };
        Some(std::iter::once(Expr { kind: marked, span }).chain(rest.iter().cloned()).collect())
    }

    /// 書式 `args[format]` に、その後ろの引数のうち `byte` と `short` のものの印を付ける（`%x` で表示する桁数が違う）
    pub(super) fn mark_small_args(&self, args: &mut [TypedExpr], format: usize) {
        let widths = args[format + 1..].iter().map(|a| match if a.ty == Type::Int { self.int_width_of(a) } else { 0 } {
            8 => 'B',
            16 => 'S',
            _ => '-',
        });
        let widths: String = widths.collect();
        if args[format].ty != Type::String || widths.chars().all(|w| w == '-') {
            return;
        }
        let line = args[format].line;
        let text = |kind| TypedExpr { kind, ty: Type::String, line };
        let original = std::mem::replace(&mut args[format], text(TypedExprKind::NullLit));
        let marked = vec![text(TypedExprKind::StringLit(widths)), original];
        args[format] = text(TypedExprKind::CallNative { name: "Locale::$widths".to_string(), args: marked });
    }

    /// `String.format(Locale.US, "%.1f", x)` の `Locale` か
    pub(super) fn is_locale(&mut self, arg: &Expr) -> bool {
        if !matches!(arg.kind, ExprKind::Ident(_) | ExprKind::FieldAccess { .. } | ExprKind::MethodCall { .. } | ExprKind::Cast { .. }) {
            return false;
        }
        let reported = self.diagnostics.len();
        let ty = self.analyze_expr(arg).ty;
        self.diagnostics.truncate(reported);
        ty == Type::Builtin(BuiltinClass::Locale)
    }

    /// `Integer` など、`null` かもしれない値か。普通の `int` の計算を遅くしないように、分かるものだけを答える
    pub(super) fn is_boxed_value(&self, expr: &TypedExpr) -> bool {
        if !is_value_type(expr.ty) {
            return false;
        }
        match &expr.kind {
            TypedExprKind::NullLit | TypedExprKind::CheckCast { .. } => true,
            TypedExprKind::GlobalGet(slot) => self.boxed_globals.contains(slot),
            TypedExprKind::ArrayGet { target, .. } => self.array_kind(target) == Some(ArrayKind::Boxed),
            TypedExprKind::CallClosure { .. } => true,
            TypedExprKind::Ternary { then_expr, else_expr, .. } => {
                [then_expr, else_expr].iter().any(|e| e.ty == Type::Null || self.is_boxed_value(e))
            }
            TypedExprKind::CallBuiltin { builtin: BuiltinId::OptOrElse | BuiltinId::OptOrElseGet, .. } => true,
            _ => self.is_nullable_boxed(expr) || Self::is_boxed_int_element(expr),
        }
    }

    /// `list.remove(x)` の `x` が、`int`（番号）ではなく `Integer`（値）か。`char` と `Character` も同じように見分ける。
    /// `is_boxed_value` と違い、`int` を返すものを「かもしれない」で含めない。`source` は `expr` の元のコード
    pub(super) fn is_wrapper_object(&self, expr: &TypedExpr, source: &Expr) -> bool {
        matches!(expr.ty, Type::Int | Type::Char) && self.is_wrapper_value(expr, source)
    }

    /// `Short` か `Byte` として宣言した変数や、`Short.valueOf(…)` の、型の名前
    pub(super) fn narrow_wrapper(&self, expr: &TypedExpr, source: &Expr) -> Option<&'static str> {
        if expr.ty != Type::Int || !self.is_wrapper_value(expr, source) {
            return None;
        }
        match &source.kind {
            ExprKind::Ident(name) => match self.lookup_var(name)?.int_width {
                8 => Some("Byte"),
                16 => Some("Short"),
                _ => None,
            },
            ExprKind::MethodCall { target: Some(owner), name, .. } if name == "valueOf" => match &owner.kind {
                ExprKind::Ident(class) if class == "Byte" => Some("Byte"),
                ExprKind::Ident(class) if class == "Short" => Some("Short"),
                _ => None,
            },
            _ => None,
        }
    }

    /// `Integer` や `Double` など、ラッパー型の値か（`x.getClass()` は、ラッパー型でだけ使える）
    pub(super) fn is_wrapper_value(&self, expr: &TypedExpr, source: &Expr) -> bool {
        if !is_value_type(expr.ty) {
            return false;
        }
        match (&expr.kind, &source.kind) {
            (TypedExprKind::UnboxCheck(_), _) => false,
            // `Integer` の変数への代入や `++` は、式の型も `Integer`
            (TypedExprKind::Assign { slot, .. } | TypedExprKind::Update { slot, .. }, _) => {
                self.is_boxed_var_expr(&TypedExpr { kind: TypedExprKind::LocalGet(*slot), ty: expr.ty, line: expr.line })
            }
            (_, ExprKind::Cast { target_ty, .. }) => target_ty.is_boxed_primitive(),
            // 片方が `int` なら、全体も `int` になる
            (
                TypedExprKind::Ternary { then_expr, else_expr, .. },
                ExprKind::Ternary { then_expr: then_source, else_expr: else_source, .. },
            ) => [(then_expr, then_source), (else_expr, else_source)]
                .iter()
                .all(|(e, s)| matches!(s.kind, ExprKind::NullLit) || self.is_wrapper_value(e, s)),
            (_, ExprKind::MethodCall { name, args, .. }) => match &expr.kind {
                TypedExprKind::CallClosure { .. } => matches!(name.as_str(), "get" | "call" | "apply"),
                TypedExprKind::CallBuiltin { args: typed, .. } | TypedExprKind::CallNative { args: typed, .. } => {
                    let receiver = typed.first().map(|a| a.ty);
                    match name.as_str() {
                        "valueOf" | "decode" => true,
                        "requireNonNull" | "requireNonNullElse" | "requireNonNullElseGet" => true,
                        "reduce" => args.len() > 1 && !typed.first().is_some_and(is_primitive_stream),
                        _ => receiver.is_some_and(holds_elements) && returns_element(name),
                    }
                }
                _ => self.is_boxed_value(expr),
            },
            _ => self.is_boxed_value(expr),
        }
    }

    /// `int` として使う値。`null` なら `NullPointerException` にする
    pub(super) fn unbox(&self, expr: TypedExpr) -> TypedExpr {
        if !self.is_boxed_value(&expr) {
            return expr;
        }
        TypedExpr { ty: expr.ty, line: expr.line, kind: TypedExprKind::UnboxCheck(Box::new(expr)) }
    }

    /// 基本型の変数・引数・添字などに入れる値
    pub(super) fn coerce_to_primitive(&mut self, expr: TypedExpr, target: Type, span: Span, context: &str) -> TypedExpr {
        let expr = if is_value_type(target) { self.unbox(expr) } else { expr };
        self.coerce_for_assignment(expr, target, span, context)
    }

    /// 宣言が `int` か `Integer` か分かっている場所に入れる値
    pub(super) fn coerce_declared(
        &mut self,
        expr: TypedExpr,
        target: Type,
        is_boxed: bool,
        span: Span,
        context: &str,
    ) -> TypedExpr {
        if is_boxed && expr.ty == Type::Null {
            TypedExpr { ty: target, ..expr }
        } else if is_boxed {
            self.coerce_for_assignment(expr, target, span, context)
        } else {
            self.coerce_to_primitive(expr, target, span, context)
        }
    }

    /// 配列の式が、`int[]` と `Integer[]` のどちらで宣言されたものか。分からなければ `None`
    pub(super) fn array_kind(&self, expr: &TypedExpr) -> Option<ArrayKind> {
        match &expr.kind {
            TypedExprKind::LocalGet(slot) => {
                let mut vars = self.scopes.iter().rev().flat_map(|s| s.values());
                vars.find(|v| v.slot == *slot)?.array_kind
            }
            TypedExprKind::GlobalGet(slot) => self.global_arrays.get(slot).copied(),
            TypedExprKind::GetField { target, field_idx } => {
                let Type::Class(cid) = target.ty else { return None };
                let field = self.classes[cid as usize].fields.iter().find(|f| f.idx == *field_idx)?;
                self.field_arrays.get(&(field.owner, field.name.clone())).copied()
            }
            TypedExprKind::ArrayGet { target, .. } => self.array_kind(target),
            TypedExprKind::CallUser { func_id, .. } => self.func_arrays.get(func_id).copied(),
            TypedExprKind::CallVirtual { receiver, method_name, .. } => {
                let Type::Class(cid) = receiver.ty else { return None };
                let mut methods = self.classes[cid as usize].methods.values().flatten();
                let func_id = methods.find(|m| &m.key == method_name)?.func_id;
                self.func_arrays.get(&func_id).copied()
            }
            TypedExprKind::CallNative { name, args } if name == "Array::clone" => self.array_kind(args.first()?),
            TypedExprKind::TagArray { array_type, .. } => match array_type.base {
                ArrayBase::Primitive(_) => Some(ArrayKind::Primitive),
                ArrayBase::Boxed(_) => Some(ArrayKind::Boxed),
                _ => None,
            },
            _ => None,
        }
    }

    /// `Object...` に渡した `int[]` か。要素を並べるのではなく、配列を1つの値として渡す
    pub(super) fn is_single_element(&self, arg: &TypedExpr, params: Type) -> bool {
        matches!(params, Type::Array(ElemType::Object, 1)) && self.is_primitive_array(arg)
    }

    /// `String.format("%s %s", array)` のように、書式の引数を1つの配列で渡しているか
    pub(super) fn passes_array(&self, args: &[TypedExpr]) -> bool {
        matches!(args, [_, array] if matches!(array.ty, Type::Array(..)) && !self.is_primitive_array(array))
    }

    /// `int[]` など、基本型の1次元の配列か
    pub(super) fn is_primitive_array(&self, array: &TypedExpr) -> bool {
        matches!(array.ty, Type::Array(elem, 1) if is_value_type(elem.to_type()))
            && self.array_kind(array) != Some(ArrayKind::Boxed)
    }

    /// 実行時に覚えさせる配列の型。`int[]` か `Integer[]` かが分からなければ `None`
    pub(super) fn array_type(&self, ty: Type, kind: Option<ArrayKind>, width: u8) -> Option<ArrayType> {
        let Type::Array(elem, mut dims) = ty else { return None };
        let mut elem = elem.to_type();
        while let Type::Array(e, d) = elem {
            dims += d;
            elem = e.to_type();
        }
        let letter = match (elem, width) {
            (Type::Int, 8) => b'B',
            (Type::Int, 16) => b'S',
            (Type::Int, 32) => b'I',
            (Type::Int, _) => 0,
            (Type::Long, _) => b'J',
            (Type::Float, _) => b'F',
            (Type::Double, _) => b'D',
            (Type::Char, _) => b'C',
            (Type::Boolean, _) => b'Z',
            _ => {
                let base = match elem {
                    Type::Any | Type::Error => return None,
                    Type::String => ArrayBase::String,
                    Type::Object => ArrayBase::Object,
                    Type::Class(cid) => ArrayBase::Class(self.origin(cid)),
                    Type::Exception(i) => ArrayBase::Exception(i),
                    Type::Builtin(bc) => ArrayBase::Builtin(bc),
                    _ => ArrayBase::Other,
                };
                return Some(ArrayType { base, dims });
            }
        };
        let base = match kind? {
            _ if letter == 0 => return None,
            ArrayKind::Primitive => ArrayBase::Primitive(letter),
            ArrayKind::Boxed => ArrayBase::Boxed(letter),
        };
        Some(ArrayType { base, dims })
    }

    /// 書かれた配列の型。`Number[]` などは `Object[]` と区別しないので、`ArrayBase::Other` にする
    pub(super) fn written_array_type(&self, written: &TypeAnn, ty: Type) -> Option<ArrayType> {
        let mut base = written;
        while let TypeAnn::Array(inner, _) | TypeAnn::Parameterized(inner, _) = base {
            base = inner;
        }
        let scalar = TypeRef { dims: 1, ..TypeRef::scalar(base.clone()) };
        let mut found = self.array_type(ty, ArrayKind::of(&scalar), int_width(&scalar))?;
        if found.base == ArrayBase::Object && *base != TypeAnn::Object {
            found.base = ArrayBase::Other;
        }
        Some(found)
    }

    pub(super) fn tag_array(array: TypedExpr, array_type: Option<ArrayType>) -> TypedExpr {
        let (ty, line) = (array.ty, array.line);
        match array_type {
            Some(array_type) => TypedExpr { kind: TypedExprKind::TagArray { array: Box::new(array), array_type }, ty, line },
            None => array,
        }
    }

    /// `var a = new int[3];` のように、`var` で宣言した変数の配列の種類
    pub(super) fn inferred_array_kind(&self, init: &Expr, value: &TypedExpr) -> Option<ArrayKind> {
        match &init.kind {
            ExprKind::NewArray { elem_ty, .. } => ArrayKind::of(&TypeRef { dims: 1, ..TypeRef::scalar(elem_ty.clone()) }),
            ExprKind::ArrayLiteral { elem_ty: Some(ty), .. } => ArrayKind::of(ty),
            _ => self.array_kind(value),
        }
    }

    /// 宣言した型に合わせて、ラムダ式の結果を検査する
    pub(super) fn check_declared_lambda(&mut self, declared: &TypeRef, value: &TypedExpr) {
        if matches!(&declared.base, TypeAnn::Named(name) if returns_primitive(name)) {
            self.unbox_lambda_result(value);
        }
    }

    /// `mapToInt(x -> x)` のように、結果を基本型として使うメソッドに渡したラムダ式を検査する
    pub(super) fn check_lambda_args(&mut self, method: &str, call: &TypedExpr) {
        let (method, args) = match &call.kind {
            // `collect(Collectors.summingInt(...))` は、1つの呼び出しにまとめられている
            TypedExprKind::CallNative { name, args } => (name.strip_prefix("Collectors::").unwrap_or(method), args),
            TypedExprKind::CallBuiltin { args, .. } => (method, args),
            _ => return,
        };
        let is_number = method == "averaging" || uses_primitive_result(method);
        if is_number || (method == "map" && args.first().is_some_and(is_primitive_stream)) {
            for arg in args {
                self.unbox_lambda_result(arg);
            }
        }
    }

    /// `Predicate` や、`int` を返す自作のインターフェースとして使うラムダ式か
    pub(super) fn is_primitive_lambda(&self, target: Type) -> bool {
        match target {
            Type::Predicate(_) | Type::Comparator(_) => true,
            Type::Class(cid) => {
                let mut methods = self.classes[cid as usize].methods.values().flatten();
                methods.find(|m| m.is_abstract).is_some_and(|m| !m.returns_boxed)
            }
            _ => false,
        }
    }

    /// 自作のインターフェースで、`index` 番目の引数が `int` などの基本型か
    pub(super) fn takes_primitive_param(&self, target: Type, index: usize) -> bool {
        let Type::Class(cid) = target else { return false };
        let mut methods = self.classes[cid as usize].methods.values().flatten();
        methods.find(|m| m.is_abstract).is_some_and(|m| self.primitive_params.contains(&(m.func_id, index)))
    }

    /// ラムダ式が返す値を基本型として扱い、`null` なら `NullPointerException` にする
    pub(super) fn unbox_lambda_result(&mut self, lambda: &TypedExpr) {
        let TypedExprKind::MakeClosure { func_id, .. } = lambda.kind else { return };
        let name = format!("<lambda#{func_id}>");
        let mut nulls = Vec::new();
        if let Some(function) = self.lambda_functions.iter_mut().rev().find(|f| f.name == name) {
            function.body.iter_mut().for_each(|s| unbox_returns(s, &mut nulls));
        }
        for line in nulls {
            self.error("基本型を返すラムダ式で、null を返すことはできません", Span::new(0, 0, line, 1));
        }
    }

    /// 自作のメソッドやコンストラクタの、`index` 番目の引数。
    /// `null` を `int` の引数に渡せないことは、オーバーロードを選ぶときに調べている
    pub(super) fn coerce_argument(
        &mut self,
        arg: TypedExpr,
        param: Type,
        (func_id, index): (u16, usize),
        span: Span,
        context: &str,
    ) -> TypedExpr {
        if arg.ty == Type::Null {
            return arg;
        }
        let is_boxed = !self.primitive_params.contains(&(func_id, index));
        // `int...` は両方に入っているので、要素が基本型かどうかも見る
        if is_boxed && self.reference_params.contains(&(func_id, index)) && self.rejects_primitive(&arg, param, span, context) {
            return arg;
        }
        self.coerce_declared(arg, param, is_boxed, span, context)
    }

    /// `List<Integer>` に `char` を入れるなど、ラッパー型の中身と違う基本型の値ならエラーにする
    pub(super) fn rejects_primitive(&mut self, value: &TypedExpr, target: Type, span: Span, context: &str) -> bool {
        if !self.is_other_primitive(value, target) {
            return false;
        }
        let given = self.format_type(value.ty);
        let wrapper = ElemType::from_type(target).map_or_else(String::new, |e| e.boxed_display_name());
        self.error(
            format!("{context} には {wrapper} 型が必要ですが、{given} 型が渡されました（{given} から {wrapper} へは自動で変換されません）"),
            span,
        );
        true
    }

    /// 比較や論理演算で、`int` や `boolean` として扱われる値の検査。
    /// 足し算などの計算は、VM が調べている
    pub(super) fn unbox_operands(&self, op: BinaryOp, left: TypedExpr, right: TypedExpr) -> (TypedExpr, TypedExpr) {
        match op {
            BinaryOp::Eq | BinaryOp::Ne => {
                let is_plain = |e: &TypedExpr| is_value_type(e.ty) && !self.may_be_null_boxed(e);
                match (is_plain(&left), is_plain(&right)) {
                    (true, false) => (left, self.unbox(right)),
                    (false, true) => (self.unbox(left), right),
                    _ => (left, right),
                }
            }
            BinaryOp::Add if !is_value_type(left.ty) || !is_value_type(right.ty) => (left, right),
            _ => (self.unbox(left), self.unbox(right)),
        }
    }
}

/// 文の中の `return` の値に、`null` の検査を付ける。`return null` の行は `nulls` に加える
fn unbox_returns(stmt: &mut TypedStmt, nulls: &mut Vec<u32>) {
    match &mut stmt.kind {
        TypedStmtKind::Return(Some(value)) => {
            let is_safe = matches!(
                value.kind,
                TypedExprKind::UnboxCheck(_)
                    | TypedExprKind::IntLit(_)
                    | TypedExprKind::BoolLit(_)
                    | TypedExprKind::Binary { .. }
                    | TypedExprKind::Unary { .. }
                    | TypedExprKind::InstanceOf { .. }
            );
            if !is_safe {
                let line = value.line;
                if value.ty == Type::Null {
                    nulls.push(line);
                }
                let inner = std::mem::replace(value, error_typed_expr(line));
                *value = TypedExpr { ty: inner.ty, line, kind: TypedExprKind::UnboxCheck(Box::new(inner)) };
            }
        }
        TypedStmtKind::Block(body) => body.iter_mut().for_each(|s| unbox_returns(s, nulls)),
        TypedStmtKind::If { then_branch, else_branch, .. } => {
            unbox_returns(then_branch, nulls);
            else_branch.iter_mut().for_each(|b| unbox_returns(b, nulls));
        }
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::DoWhile { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::ForEach { body, .. }
        | TypedStmtKind::Labeled { stmt: body, .. } => unbox_returns(body, nulls),
        TypedStmtKind::Switch { arms, .. } => {
            arms.iter_mut().flat_map(|arm| &mut arm.body).for_each(|s| unbox_returns(s, nulls));
        }
        TypedStmtKind::TryCatch { try_body, catches, finally_body } => {
            try_body.iter_mut().for_each(|s| unbox_returns(s, nulls));
            catches.iter_mut().flat_map(|c| &mut c.body).for_each(|s| unbox_returns(s, nulls));
            finally_body.iter_mut().flatten().for_each(|s| unbox_returns(s, nulls));
        }
        _ => {}
    }
}
