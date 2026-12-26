//! ラムダ・匿名クラス・関数型インターフェースの引数の解析

use super::*;
use std::cell::Cell;

/// ジェネリックメソッドの宣言。呼び出しごとに型引数を推論するために、消去前の型を持つ
#[derive(Debug)]
pub(super) struct GenericSig {
    class_type_params: Vec<(String, Option<String>)>,
    /// クラスの型パラメータに当てはめる型（分かっているときだけ）
    class_args: HashMap<String, Type>,
    type_params: Vec<(String, Option<String>)>,
    params: Vec<TypeRef>,
    ret: TypeRef,
}

fn has_lower_bound(ty: &TypeRef) -> bool {
    ty.type_args.iter().any(|a| matches!(a, TypeAnn::SuperOf(_)))
}

/// `Function<? super T, R>` を、ラムダ式の引数の型が分かる `Function<T, R>` にする
fn with_lower_bound(ty: &TypeRef) -> TypeRef {
    TypeRef { type_args: ty.type_args.iter().map(TypeAnn::with_lower_bound).collect(), ..ty.clone() }
}

impl GenericSig {
    pub(super) fn of(method: &MethodDecl, class_type_params: &[(String, Option<String>)]) -> Option<Rc<Self>> {
        (!method.type_params.is_empty() || method.params.iter().any(|p| has_lower_bound(&p.ty))).then(|| {
            Rc::new(Self {
                class_type_params: class_type_params.to_vec(),
                class_args: HashMap::new(),
                type_params: method.type_params.clone(),
                params: method.params.iter().map(|p| p.ty.clone()).collect(),
                ret: method.return_type.clone(),
            })
        })
    }

    /// メソッド自身が型パラメータを持つか
    pub(super) fn has_type_params(&self) -> bool {
        !self.type_params.is_empty()
    }

    pub(super) fn type_params(&self) -> &[(String, Option<String>)] {
        &self.type_params
    }

    pub(super) fn params(&self) -> &[TypeRef] {
        &self.params
    }

    pub(super) fn with_class_args(&self, class_args: HashMap<String, Type>) -> Rc<Self> {
        Rc::new(Self {
            class_type_params: self.class_type_params.clone(),
            class_args,
            type_params: self.type_params.clone(),
            params: self.params.clone(),
            ret: self.ret.clone(),
        })
    }

    /// コンストラクタの引数から、クラスの型引数を推論するための宣言
    pub(super) fn of_ctor(type_params: &[(String, Option<String>)], params: &[Param]) -> Self {
        Self {
            class_type_params: Vec::new(),
            class_args: HashMap::new(),
            type_params: type_params.to_vec(),
            params: params.iter().map(|p| p.ty.clone()).collect(),
            ret: TypeRef::scalar(TypeAnn::Void),
        }
    }
}

/// 呼び出し先の候補の引数
pub(super) struct ArgSpec {
    params: Vec<Type>,
    is_varargs: bool,
    generic: Option<Rc<GenericSig>>,
}

impl ArgSpec {
    fn accepts_count(&self, n: usize) -> bool {
        self.params.len() == n || (self.is_varargs && n + 1 >= self.params.len())
    }

    fn param(&self, i: usize, n: usize) -> Option<Type> {
        let last = self.params.len().checked_sub(1)?;
        if self.is_varargs && i >= last && (n != self.params.len() || i > last) {
            return self.params[last].array_element_type();
        }
        self.params.get(i).copied()
    }
}

impl From<&FuncSig> for ArgSpec {
    fn from(s: &FuncSig) -> Self {
        let params = if s.is_main_with_args { Vec::new() } else { s.params.clone() };
        Self { params, is_varargs: s.is_varargs, generic: s.generic.clone() }
    }
}

impl From<&ClassMethodInfo> for ArgSpec {
    fn from(m: &ClassMethodInfo) -> Self {
        Self { params: m.params.clone(), is_varargs: m.is_varargs, generic: m.generic.clone() }
    }
}

impl From<&CtorInfo> for ArgSpec {
    fn from(c: &CtorInfo) -> Self {
        Self { params: c.params.clone(), is_varargs: c.is_varargs, generic: None }
    }
}

pub(super) type Bindings = HashMap<String, Type>;

/// 関数本体ごとの解析状態。匿名クラスの本体を `new` の位置で解析する間、囲む側の分を退避する
#[derive(Default)]
pub(super) struct BodyEnv {
    scopes: Vec<HashMap<String, LocalVar>>,
    capture_stack: Vec<CaptureFrame>,
    next_slot: u16,
    max_slot: u16,
    return_type: Option<Type>,
    lambda_return: Option<Type>,
    loop_depth: u32,
    labels: Vec<super::flow::LabelContext>,
    switch_depth: u32,
    in_static_method: bool,
    current_class: Option<u16>,
    nest_host: Option<String>,
    loop_break_inits: Vec<Vec<Vec<HashMap<String, bool>>>>,
    comparator_lambda_param: Option<Type>,
    handled_exceptions: Vec<Vec<String>>,
    thrown_exceptions: Vec<Vec<String>>,
    returns_boxed: bool,
    return_width: u8,
}

pub(super) struct AnonFrame {
    cid: u16,
    /// 囲む側の解析状態
    outer: BodyEnv,
    /// 捕捉した値（フィールド番号, 囲む側で評価する式）
    captures: Vec<(u16, TypedExpr)>,
}

/// 匿名クラスの宣言と、登録済みのメソッド情報
pub(super) struct AnonClass {
    decl: ClassDecl,
    methods: Vec<ClassMethodInfo>,
    /// 捕捉用のフィールドを除いたフィールド数
    field_count: Cell<usize>,
}

impl AnonClass {
    pub(super) fn field_count(&self) -> usize {
        self.field_count.get()
    }
}

pub(super) fn is_anon_class_name(name: &str) -> bool {
    name.starts_with("__Anon_")
}

pub(super) fn is_lambda_like(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Lambda { .. } | ExprKind::MethodRef { .. })
}

/// `List.of(x -> …, y -> …)` のように、ラムダ式を並べた式
fn holds_lambdas(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::MethodCall { target: Some(target), args, .. }
        if matches!(&target.kind, ExprKind::Ident(c) if matches!(c.as_str(), "List" | "Set" | "Arrays" | "Stream" | "Optional"))
            && args.iter().any(is_lambda_like))
}

/// 代入先の型が決まらないと、型を決められない式
fn needs_target_type(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::NewList { elem_ty: None, .. }
            | ExprKind::NewSet { elem_ty: None, .. }
            | ExprKind::NewMap { key_ty: None, .. }
            | ExprKind::NewObject { .. }
            | ExprKind::MethodCall { .. }
            | ExprKind::Ternary { .. }
    )
}

impl Analyzer {
    fn swap_env(&mut self, env: &mut BodyEnv) {
        use std::mem::swap;
        swap(&mut self.scopes, &mut env.scopes);
        swap(&mut self.capture_stack, &mut env.capture_stack);
        swap(&mut self.next_slot, &mut env.next_slot);
        swap(&mut self.max_slot, &mut env.max_slot);
        let ret = env.return_type.replace(self.current_return_type);
        self.current_return_type = ret.unwrap_or(Type::Void);
        swap(&mut self.lambda_return, &mut env.lambda_return);
        swap(&mut self.loop_depth, &mut env.loop_depth);
        swap(&mut self.labels, &mut env.labels);
        swap(&mut self.switch_depth, &mut env.switch_depth);
        swap(&mut self.in_static_method, &mut env.in_static_method);
        swap(&mut self.current_class, &mut env.current_class);
        swap(&mut self.current_nest_host, &mut env.nest_host);
        swap(&mut self.loop_break_inits, &mut env.loop_break_inits);
        swap(&mut self.comparator_lambda_param, &mut env.comparator_lambda_param);
        swap(&mut self.handled_exceptions, &mut env.handled_exceptions);
        swap(&mut self.thrown_exceptions, &mut env.thrown_exceptions);
        swap(&mut self.returns_boxed, &mut env.returns_boxed);
        swap(&mut self.return_width, &mut env.return_width);
    }

    pub(super) fn register_anon_class(&mut self, cid: u16, decl: &ClassDecl, methods: Vec<ClassMethodInfo>) {
        let field_count = self.classes[cid as usize].fields.len();
        self.anon_classes
            .insert(cid, Rc::new(AnonClass { decl: decl.clone(), methods, field_count: Cell::new(field_count) }));
    }

    /// `new Base(args) { ... }`。本体をここで解析し、使われた外側の変数をフィールドとして持たせる
    pub(super) fn analyze_new_anon(&mut self, cid: u16, args: &[Expr], span: Span) -> TypedExpr {
        let line = span.line;
        let anon = self.anon_classes[&cid].clone();
        let ci = &self.classes[cid as usize];
        let base_name = anon.decl.super_class.clone().unwrap_or_default();
        let mut call_args = Vec::new();
        let mut super_ctor = None;
        if let Some(pid) = ci.parent {
            let ctors = self.classes[pid as usize].constructors.clone();
            let outer = self.implicit_outer_arg(pid, span);
            let mut spans: Vec<Span> = args.iter().map(|a| a.span).collect();
            let mut typed = self.analyze_call_args(args, &ctors, usize::from(outer.is_some()));
            if let Some(outer) = outer {
                typed.insert(0, outer);
                spans.insert(0, span);
            }
            let types: Vec<Type> = typed.iter().map(|a| a.ty).collect();
            let Some(ctor) = self.resolve_ctor_overload(&ctors, &types, &self.boxed_args(&typed)) else {
                self.error(format!("引数に一致するコンストラクタ '{}' が見つかりません", base_name), span);
                return error_typed_expr(line);
            };
            for ex in &ctor.throws {
                self.check_thrown_exception(ex, span);
            }
            let ctx = format!("new {} の引数", base_name);
            call_args = self.coerce_ctor_args(typed, spans, &ctor, &ctx, line);
            super_ctor = Some(ctor);
        } else if !args.is_empty() {
            self.error(
                format!("インターフェース '{}' の匿名クラスには、コンストラクタの引数を渡せません", base_name),
                span,
            );
        }

        self.inherit_captures(cid, &anon);
        let ci = &mut self.classes[cid as usize];
        ci.fields.truncate(anon.field_count());
        ci.constructors[0].params = super_ctor.as_ref().map(|c| c.params.clone()).unwrap_or_default();
        let ctor_func_id = ci.constructors[0].func_id;

        let mut frame = AnonFrame { cid, outer: BodyEnv::default(), captures: Vec::new() };
        self.swap_env(&mut frame.outer);
        self.current_class = Some(cid);
        self.current_nest_host = frame.outer.nest_host.clone().or_else(|| Some(anon.decl.name.clone()));
        self.anon_stack.push(frame);

        self.push_type_params(&anon.decl.outer_type_params);
        self.anon_super_ctor = super_ctor;
        let ctor = self.analyze_constructor(&anon.decl, cid, None, 0);
        self.anon_results.insert(ctor_func_id, ctor);
        for (m, info) in anon.decl.methods.iter().zip(&anon.methods) {
            self.push_type_params(&m.type_params);
            let body = self.analyze_class_method(&anon.decl, m, info.func_id, info);
            self.pop_type_params();
            self.anon_results.insert(info.func_id, body);
        }

        self.pop_type_params();
        let mut frame = self.anon_stack.pop().expect("匿名クラスの解析状態");
        self.swap_env(&mut frame.outer);
        if let Some(parent) = self.classes[cid as usize].parent {
            frame.captures.extend(self.local_capture_values(parent, span));
        }
        TypedExpr {
            kind: TypedExprKind::NewObject {
                class_id: cid,
                ctor_func_id,
                args: call_args,
                captures: frame.captures,
            },
            ty: Type::Class(cid),
            line,
        }
    }

    /// メソッドの中のクラス宣言。本体をここで解析し、使われた外側の変数をフィールドとして持たせる
    pub(super) fn analyze_local_class(&mut self, name: &str) {
        let Some(&cid) = self.class_name_to_id.get(name) else { return };
        let Some(local) = self.anon_classes.get(&cid).cloned() else { return };
        if let Some(host) = self.current_nest_host.clone() {
            // 中に書かれたクラスも、同じ一番外側のクラスに属する
            let old = std::mem::replace(&mut self.classes[cid as usize].nest_host, host.clone());
            for class in self.classes.iter_mut().filter(|c| c.nest_host == old) {
                class.nest_host.clone_from(&host);
            }
        }
        self.inherit_captures(cid, &local);
        let diagnostics = self.diagnostics.len();
        if self.analyze_local_body(cid, &local) {
            // 自分自身を new する式にも、捕捉した変数を渡せるように、もう一度解析する
            self.diagnostics.truncate(diagnostics);
            self.analyze_local_body(cid, &local);
        }
    }

    /// 親もローカルクラスなら、親が捕捉した変数のフィールドの分だけ、自分のフィールドの番号をずらす
    fn inherit_captures(&mut self, cid: u16, class: &AnonClass) {
        let Some(parent) = self.classes[cid as usize].parent.filter(|p| self.local_captures.contains_key(p)) else { return };
        let own = &self.classes[cid as usize].fields[..class.field_count()];
        let mut fields = self.classes[parent as usize].fields.clone();
        fields.extend(own.iter().filter(|f| f.owner == cid).cloned());
        for (idx, field) in fields.iter_mut().enumerate() {
            field.idx = idx as u16;
        }
        class.field_count.set(fields.len());
        self.classes[cid as usize].fields = fields;
    }

    /// 新しく捕捉した変数があれば true
    fn analyze_local_body(&mut self, cid: u16, local: &AnonClass) -> bool {
        let mut frame = AnonFrame { cid, outer: BodyEnv::default(), captures: Vec::new() };
        self.swap_env(&mut frame.outer);
        self.current_class = Some(cid);
        self.current_nest_host = Some(self.classes[cid as usize].nest_host.clone());
        self.anon_stack.push(frame);
        self.push_type_params(&local.decl.type_params);
        let ctor_ids: Vec<u16> = self.classes[cid as usize].constructors.iter().map(|c| c.func_id).collect();
        for (i, id) in ctor_ids.into_iter().enumerate() {
            let ctor = self.analyze_constructor(&local.decl, cid, local.decl.constructors.get(i), i);
            self.anon_results.insert(id, ctor);
        }
        for (m, info) in local.decl.methods.iter().zip(&local.methods) {
            let body = self.analyze_member_method(&local.decl, m, info);
            self.anon_results.insert(info.func_id, body);
        }
        self.pop_type_params();
        let mut frame = self.anon_stack.pop().expect("ローカルクラスの解析状態");
        self.swap_env(&mut frame.outer);
        let class = &self.classes[cid as usize];
        let inherited = class.parent.and_then(|p| self.local_captures.get(&p)).cloned().unwrap_or_default();
        let own = class.fields[local.field_count()..].iter().map(|f| (f.idx, f.name.clone()));
        let captured = inherited.into_iter().chain(own).collect();
        self.local_captures.insert(cid, captured);
        !frame.captures.is_empty()
    }

    pub(super) fn analyze_member_method(&mut self, cls: &ClassDecl, m: &MethodDecl, info: &ClassMethodInfo) -> TypedFunction {
        self.push_type_params(&m.type_params);
        let body = if m.is_static {
            let sig = FuncSig {
                id: info.func_id,
                params: info.params.clone(),
                param_boxed: vec![false; info.params.len()],
                enclosing_class: Some(cls.name.clone()),
                is_varargs: info.is_varargs,
                return_type: info.return_type,
                is_main_with_args: false,
                throws: info.throws.clone(),
                generic: None,
            };
            self.analyze_method(m, &sig)
        } else {
            self.analyze_class_method(cls, m, info.func_id, info)
        };
        self.pop_type_params();
        body
    }

    /// `new` するローカルクラスに渡す、捕捉した変数の値
    pub(super) fn local_capture_values(&mut self, cid: u16, span: Span) -> Vec<(u16, TypedExpr)> {
        let mut values = Vec::new();
        for (idx, name) in self.local_captures.get(&cid).cloned().unwrap_or_default() {
            let value = if name == "__outer" {
                self.implicit_outer_arg(cid, span)
            } else {
                Some(self.analyze_expr(&Expr { kind: ExprKind::Ident(name), span }))
            };
            values.extend(value.map(|v| (idx, v)));
        }
        values
    }

    /// `List` や `list.iterator()` を、`Collection` や、`prelude.java` の `Iterable`・`Iterator` として使えるか
    pub(super) fn fits_prelude(&self, from: Type, to: Type) -> bool {
        if let Type::Collection(target) = to {
            return match from {
                Type::List(elem) | Type::Set(elem) | Type::Collection(elem) => {
                    elem == ElemType::Object
                        || self.same_generic(Type::List(elem), Type::List(target))
                        || matches!((elem, target), (ElemType::Class(a), ElemType::Class(b)) if self.is_subclass(a, b))
                }
                Type::Builtin(BuiltinClass::PriorityQueue) => true,
                _ => false,
            };
        }
        let Type::Class(cid) = to else { return false };
        if !self.has_prelude {
            return false;
        }
        let name = &self.classes[self.origin(cid) as usize].name;
        let accepts = |elem: ElemType| match self.classes[cid as usize].type_args.first() {
            Some(&arg) if elem != ElemType::Object => self.is_assignable(elem.to_type(), arg),
            _ => true,
        };
        match from {
            Type::List(elem) | Type::Set(elem) | Type::Collection(elem) => name == "Iterable" && accepts(elem),
            Type::Builtin(BuiltinClass::Iterator) => name == "Iterator",
            _ => false,
        }
    }

    /// 自作の `Iterable` に対する拡張 for 文を、`iterator()` を使うループに書き換える
    pub(super) fn iterator_loop(&mut self, iterable: &Expr, element: Stmt, body: &Stmt, span: Span) -> Stmt {
        let name = format!("__it{}", self.next_slot);
        let expr = |kind| Expr { kind, span };
        let call = |target: Expr, method: &str| {
            expr(ExprKind::MethodCall { target: Some(Box::new(target)), name: method.to_string(), args: Vec::new() })
        };
        let iterator = expr(ExprKind::Ident(name.clone()));
        let decl = |is_final, ty, name, init| StmtKind::VarDecl { is_final, ty, name, init: Some(init) };
        let element = match element.kind {
            StmtKind::VarDecl { is_final, ty, name, .. } => decl(is_final, ty, name, call(iterator.clone(), "next")),
            other => other,
        };
        let stmt = |kind| Stmt { kind, span };
        let init = decl(true, TypeRef::scalar(TypeAnn::Var), name, call(iterable.clone(), "iterator"));
        let body = stmt(StmtKind::Block(vec![stmt(element), body.clone()]));
        let cond = call(iterator, "hasNext");
        stmt(StmtKind::Block(vec![stmt(init), stmt(StmtKind::While { cond, body: Box::new(body) })]))
    }

    /// 解析中の匿名クラス `cid` から見て、囲む側のローカル変数なら捕捉してフィールドにする
    pub(super) fn capture_into_anon(&mut self, cid: u16, name: &str, span: Span) -> Option<FieldInfo> {
        self.with_anon_frame(cid, |s| {
            if s.lookup_var(name).is_some() || s.is_outer_capture_var(name) {
                if let Some(var) = s.lookup_var(name) {
                    if var.reassigned {
                        s.error(
                            format!(
                                "ラムダ式や匿名クラスから参照するローカル変数 '{}' は final または実質的に final である必要があります",
                                name
                            ),
                            span,
                        );
                    }
                }
                let value = s.analyze_expr(&Expr { kind: ExprKind::Ident(name.to_string()), span });
                let var = s.lookup_var(name)?;
                if let Some(v) = s.lookup_var_mut(name) {
                    v.captured = true;
                }
                return Some((value, var.narrow_bits, var.is_boxed));
            }
            // 匿名クラスの中の匿名クラス：もう一つ外側の変数を、間の匿名クラスを経由して捕捉する
            let outer_cid = s.current_class.filter(|_| s.has_this())?;
            if s.lookup_class_field(outer_cid, name).is_some_and(|f| !s.is_anon_capture(outer_cid, f.idx)) {
                return None;
            }
            let f = match s.lookup_class_field(outer_cid, name) {
                Some(f) => f,
                None => s.capture_into_anon(outer_cid, name, span)?,
            };
            let this = s.this_expr(outer_cid, span);
            let value = TypedExpr {
                kind: TypedExprKind::GetField { target: Box::new(this), field_idx: f.idx },
                ty: f.ty,
                line: span.line,
            };
            Some((value, f.narrow_bits, f.is_boxed))
        }, name)
    }

    /// 匿名クラスを囲むインスタンスを `__outer` として捕捉する
    pub(super) fn capture_outer_this(&mut self, cid: u16, span: Span) -> Option<FieldInfo> {
        self.with_anon_frame(cid, |s| {
            let outer_cid = s.current_class.filter(|_| s.has_this())?;
            Some((s.this_expr(outer_cid, span), 0, false))
        }, "__outer")
    }

    /// `Outer.this`
    pub(super) fn qualified_this(&mut self, class: u16, span: Span) -> TypedExpr {
        let mut current = match self.current_class.filter(|_| self.has_this()) {
            Some(cid) => self.this_expr(cid, span),
            None => {
                self.error("this はインスタンスメソッドまたはコンストラクタ内でのみ使用できます", span);
                return error_typed_expr(span.line);
            }
        };
        while let Type::Class(cid) = current.ty {
            if self.origin(cid) == class {
                return current;
            }
            let outer = match self.lookup_class_field(cid, "__outer") {
                Some(field) => Some(field),
                None => self.capture_outer_this(cid, span),
            };
            let Some(outer) = outer else { break };
            current = TypedExpr {
                kind: TypedExprKind::GetField { target: Box::new(current), field_idx: outer.idx },
                ty: outer.ty,
                line: span.line,
            };
        }
        let name = self.classes[class as usize].name.clone();
        self.error(format!("ここでは '{name}.this' を使用できません（{name} のインスタンスの中ではありません）"), span);
        error_typed_expr(span.line)
    }

    /// `Collection` のメソッド。List と同じように解析し、実行時に Set などへ振り分ける
    pub(super) fn collection_as_list(&mut self, receiver: TypedExpr, name: &str, args: &[Expr], span: Span) -> Option<TypedExpr> {
        let Type::Collection(elem) = receiver.ty else { return Some(receiver) };
        let is_collection_method = match (name, args.len()) {
            ("size" | "isEmpty" | "clear" | "iterator" | "stream" | "toString" | "hashCode" | "getClass", 0) => true,
            ("add" | "remove" | "contains" | "equals" | "forEach" | "removeIf", 1) => true,
            ("addAll" | "removeAll" | "retainAll" | "containsAll", 1) => true,
            ("toArray", 0 | 1) => true,
            // SequencedCollection
            ("getFirst" | "getLast" | "removeFirst" | "removeLast" | "reversed", 0) => true,
            _ => false,
        };
        if !is_collection_method {
            self.error(format!("Collection 型にメソッド '.{name}' は存在しません"), span);
            return None;
        }
        Some(TypedExpr { ty: Type::List(elem), ..receiver })
    }

    fn this_expr(&mut self, cid: u16, span: Span) -> TypedExpr {
        let slot = self.resolve_this_slot(span);
        TypedExpr { kind: TypedExprKind::LocalGet(slot), ty: Type::Class(cid), line: span.line }
    }

    fn with_anon_frame(
        &mut self,
        cid: u16,
        read: impl FnOnce(&mut Self) -> Option<(TypedExpr, u8, bool)>,
        name: &str,
    ) -> Option<FieldInfo> {
        if self.anon_stack.last()?.cid != cid {
            return None;
        }
        let mut frame = self.anon_stack.pop()?;
        self.swap_env(&mut frame.outer);
        let found = read(self);
        self.swap_env(&mut frame.outer);
        let field = found.map(|(value, narrow_bits, is_boxed)| {
            let fields = &mut self.classes[cid as usize].fields;
            let info = FieldInfo {
                name: name.to_string(),
                idx: fields.len() as u16,
                ty: value.ty,
                narrow_bits,
                is_boxed,
                owner: cid,
                is_final: false,
                has_init: false,
            };
            fields.push(info.clone());
            frame.captures.push((info.idx, value));
            info
        });
        self.anon_stack.push(frame);
        field
    }

    fn is_anon_capture(&self, cid: u16, field_idx: u16) -> bool {
        self.anon_classes.get(&cid).is_some_and(|a| field_idx as usize >= a.field_count())
    }

    /// 匿名クラスの中から、捕捉した変数へ代入しようとしていたらエラーにする
    pub(super) fn reject_captured_assign(&mut self, target: &TypedExpr, field: &FieldInfo, span: Span) {
        let Type::Class(cid) = target.ty else { return };
        if self.is_anon_capture(cid, field.idx) {
            self.error(
                format!(
                    "匿名クラスの中からは、外のローカル変数 '{}' に代入できません（final または実質的に final である必要があります）",
                    field.name
                ),
                span,
            );
        }
    }

    /// 修飾なしのメソッド呼び出しを、外側のインスタンスのメソッドとして解決する
    pub(super) fn resolve_outer_method(&mut self, name: &str, span: Span) -> Option<(TypedExpr, u16)> {
        self.resolve_outer(span, |a, cid| a.classes[cid as usize].methods.contains_key(name))
    }

    /// `this` の外側のインスタンスのうち、`accepts` に合う最も内側のもの
    pub(super) fn resolve_outer(&mut self, span: Span, accepts: impl Fn(&Self, u16) -> bool) -> Option<(TypedExpr, u16)> {
        if !self.has_this() {
            return None;
        }
        let mut cid = self.current_class?;
        let mut receiver = self.this_expr(cid, span);
        loop {
            let outer = match self.lookup_class_field(cid, "__outer") {
                Some(f) => f,
                None => self.capture_outer_this(cid, span)?,
            };
            let Type::Class(outer_cid) = outer.ty else { return None };
            receiver = TypedExpr {
                kind: TypedExprKind::GetField { target: Box::new(receiver), field_idx: outer.idx },
                ty: outer.ty,
                line: span.line,
            };
            cid = outer_cid;
            if accepts(self, cid) {
                return Some((receiver, cid));
            }
        }
    }

    /// 修飾なしで呼べる static メソッドを持つ、外側のクラス
    pub(super) fn enclosing_static_owner(&self, name: &str) -> Option<u16> {
        let has = |cid: &u16| self.classes[*cid as usize].static_methods.contains_key(name);
        let anon_outer = self.anon_stack.iter().rev().filter_map(|f| f.outer.current_class);
        let host = self.current_nest_host.as_ref().and_then(|h| self.class_name_to_id.get(h)).copied();
        self.current_class.into_iter().chain(anon_outer).chain(host).find(has)
    }

    /// 標準の関数型インターフェースを実装したクラスなら、その型と実装メソッドのキー
    pub(super) fn functional_type_of(&self, cid: u16) -> Option<(Type, String)> {
        for c in self.ancestors(cid) {
            for iface in &self.classes[c as usize].builtin_interfaces {
                let Some((mname, arity)) = functional::method_of(iface) else { continue };
                let m = self.classes[cid as usize]
                    .methods
                    .get(mname)?
                    .iter()
                    .filter(|m| m.params.len() == arity)
                    .max_by_key(|m| (0..arity).filter(|&i| self.reference_params.contains(&(m.func_id, i))).count())?;
                let elem = |t: Type| type_to_elem_opt(t).unwrap_or(ElemType::Object);
                let p: Vec<ElemType> = m.params.iter().map(|&t| elem(t)).collect();
                let ty = match mname {
                    "run" => Type::Runnable,
                    "accept" if arity == 1 => Type::Consumer(p[0]),
                    "accept" => Type::BiConsumer(p[0], p[1]),
                    "compare" => Type::Comparator(p[0]),
                    "test" if arity == 1 => Type::Predicate(p[0]),
                    _ => match arity {
                        0 => Type::Supplier(elem(m.return_type)),
                        1 => Type::Function(p[0], elem(m.return_type)),
                        _ => Type::BiFunction(p[0], p[1], elem(m.return_type)),
                    },
                };
                return Some((ty, m.key.clone()));
            }
        }
        None
    }

    /// クラスのインスタンスを、`target` の関数型インターフェースの値に変換する
    pub(super) fn to_functional(&self, expr: TypedExpr, target: Type) -> Result<TypedExpr, TypedExpr> {
        let Type::Class(cid) = expr.ty else { return Err(expr) };
        match self.functional_type_of(cid) {
            Some((ty, key)) if self.functional_fits(ty, target) => {
                Ok(self.bind_functional(expr, ty, key))
            }
            _ => Err(expr),
        }
    }

    /// `l.sort(new ByLen())` のように関数が必要な位置の式を変換する。型引数が合わなければエラーにする
    pub(super) fn to_expected_functional(&mut self, expr: TypedExpr, target: Type, span: Span) -> TypedExpr {
        let te = match self.to_functional(expr, target) {
            Ok(bound) => return bound,
            Err(te) => te,
        };
        let Type::Class(cid) = te.ty else { return te };
        let same_kind = self
            .functional_type_of(cid)
            .is_some_and(|(ty, _)| std::mem::discriminant(&ty) == std::mem::discriminant(&target));
        if !same_kind {
            return te;
        }
        self.error(
            format!("{} 型が必要ですが、{} 型が渡されました", self.format_type(target), self.format_type(te.ty)),
            span,
        );
        error_typed_expr(te.line)
    }

    /// 実装クラスの関数の型 `from` を `to` として使えるか（引数は広い型でもよい）
    pub(super) fn functional_fits(&self, from: Type, to: Type) -> bool {
        use Type::*;
        let sub = |a: ElemType, b: ElemType| {
            a == b
                || a == ElemType::Object
                || b == ElemType::Object
                || matches!((a, b), (ElemType::Class(x), ElemType::Class(y)) if self.is_subclass(x, y))
        };
        match (from, to) {
            (Predicate(a), Predicate(b)) | (Consumer(a), Consumer(b)) | (Comparator(a), Comparator(b)) => sub(b, a),
            (Supplier(a), Supplier(b)) => sub(a, b),
            (BiConsumer(a, b), BiConsumer(c, d)) => sub(c, a) && sub(d, b),
            (Function(a, r), Function(b, s)) => sub(b, a) && sub(r, s),
            (BiFunction(a, b, r), BiFunction(c, d, s)) => sub(c, a) && sub(d, b) && sub(r, s),
            _ => from == to,
        }
    }

    pub(super) fn bind_functional(&self, expr: TypedExpr, ty: Type, key: String) -> TypedExpr {
        let line = expr.line;
        // 中身がラムダ式のときは、default メソッドだけを番号で呼ぶ（なければ、ラムダ式がそのまま使える）
        let default_method = match expr.ty {
            Type::Class(cid) if self.classes[cid as usize].is_interface => {
                let mut methods = self.classes[cid as usize].methods.values().flatten();
                methods.find(|m| m.key == key && !m.is_abstract).map(|m| i32::from(m.func_id))
            }
            _ => None,
        };
        TypedExpr {
            kind: TypedExprKind::CallNative {
                name: "Functional::bind".to_string(),
                args: vec![
                    expr,
                    TypedExpr { kind: TypedExprKind::StringLit(key), ty: Type::String, line },
                    TypedExpr { kind: TypedExprKind::IntLit(default_method.unwrap_or(-1)), ty: Type::Int, line },
                ],
            },
            ty,
            line,
        }
    }

    /// 代入先の変数の型（ラムダなどの型を決めるために、右辺より先に調べる）
    pub(super) fn assign_target_type(&self, name: &str) -> Option<Type> {
        if let Some(v) = self.lookup_var(name) {
            return Some(v.ty);
        }
        if let Some((_, f)) = self.lookup_current_class_field(name) {
            return Some(f.ty);
        }
        self.lookup_global_or_static_field(name).map(|g| g.ty)
    }

    /// 呼び出しの引数を解析する。ラムダは、候補の引数の型が決まってから解析する。
    /// `skip` は、`args` に含まれない先頭の引数（外側のインスタンス）の数
    pub(super) fn analyze_call_args<'a, C>(&mut self, args: &[Expr], candidates: &'a [C], skip: usize) -> Vec<TypedExpr>
    where
        ArgSpec: From<&'a C>,
    {
        if !args.iter().any(|a| is_lambda_like(a) || needs_target_type(a)) {
            return args.iter().map(|a| self.analyze_expr(a)).collect();
        }
        let expected = self.call_expected.take();
        let n = args.len();
        let mut specs: Vec<ArgSpec> = candidates.iter().map(ArgSpec::from).collect();
        for s in &mut specs {
            s.params.drain(..skip.min(s.params.len()));
        }
        specs.retain(|s| s.accepts_count(n));

        let mut typed: Vec<Option<TypedExpr>> = Vec::with_capacity(n);
        for (i, a) in args.iter().enumerate() {
            // `T` が決まってから解析する
            let is_deferred = holds_lambdas(a) && specs.first().is_some_and(|s| s.generic.is_some());
            typed.push(if is_lambda_like(a) || is_deferred {
                None
            } else {
                let expected = match specs.as_slice() {
                    [only] if only.generic.is_none() && needs_target_type(a) => only.param(i, n),
                    _ => None,
                };
                Some(self.analyze_expr_with_expected(a, expected.filter(|&t| t != Type::Any)))
            });
        }
        let fits = |s: &ArgSpec| {
            args.iter().enumerate().all(|(i, a)| {
                let Some(p) = s.param(i, n) else { return false };
                match (&typed[i], &a.kind) {
                    (Some(t), _) => t.ty == Type::Error || self.is_assignable(t.ty, p),
                    (None, ExprKind::Lambda { params, body, .. }) => {
                        // 値を返すと分かるラムダ式は、戻り値が void のものには渡せない
                        let returns_value = match body {
                            LambdaBody::Expr(e) => !is_statement_expr(e),
                            LambdaBody::Block(b) => matches!(b.last().map(|s| &s.kind), Some(StmtKind::Return(Some(_)))),
                        };
                        self.expected_lambda_signature(Some(p))
                            .is_some_and(|(ps, r)| ps.len() == params.len() && !(returns_value && r == Type::Void))
                    }
                    _ if holds_lambdas(a) => true,
                    _ => self.expected_lambda_signature(Some(p)).is_some(),
                }
            })
        };
        let spec = specs.iter().find(|s| fits(s)).or(specs.first());
        let mut bindings = Bindings::new();
        let generic = spec.and_then(|s| s.generic.clone());
        if let Some(g) = &generic {
            for (r, t) in g.params.iter().zip(&typed) {
                if let Some(t) = t {
                    self.infer_from_ref(g, r, self.inference_type(t), &mut bindings);
                }
            }
            // 引数だけでは決まらない型は、代入先の型から決める
            if let Some(expected) = expected {
                let mut from_result = Bindings::new();
                self.infer_from_ref(g, &g.ret, expected, &mut from_result);
                for (name, ty) in from_result {
                    bindings.entry(name).or_insert(ty);
                }
            }
        }
        for (i, a) in args.iter().enumerate() {
            if typed[i].is_some() {
                continue;
            }
            let expected = match &generic {
                Some(g) if i < g.params.len() && g.params[i].dims == 0 => {
                    Some(self.resolve_with_bindings(g, &with_lower_bound(&g.params[i]), &bindings, a.span))
                }
                _ => spec.and_then(|s| s.param(i, n)),
            };
            let t = self.analyze_expr_with_expected(a, expected);
            if let Some(g) = &generic {
                if let Some(r) = g.params.get(i) {
                    self.infer_from_ref(g, r, self.inference_type(&t), &mut bindings);
                }
            }
            typed[i] = Some(t);
        }
        typed.into_iter().flatten().collect()
    }

    /// ジェネリックメソッドの戻り値の型を、実引数の型から求める
    /// メソッドの型パラメータ `name` を、引数の型から決める
    /// 型引数を決めるときに使う、引数の型。`A.class` は、型引数を持つ `Optional<A>` で代わりに表す
    pub(super) fn inference_type(&self, arg: &TypedExpr) -> Type {
        let TypedExprKind::CallNative { name, args } = &arg.kind else { return arg.ty };
        let Some(TypedExprKind::StringLit(class)) = args.first().map(|a| &a.kind).filter(|_| name == "Class::of") else {
            return arg.ty;
        };
        let ty = match class.strip_prefix("java.lang.").unwrap_or(class) {
            "String" => Type::String,
            "Integer" | "int" => Type::Int,
            "Long" | "long" => Type::Long,
            "Double" | "double" => Type::Double,
            "Float" | "float" => Type::Float,
            "Character" | "char" => Type::Char,
            "Boolean" | "boolean" => Type::Boolean,
            _ => match self.classes.iter().position(|c| &c.jvm_name == class) {
                Some(cid) => Type::Class(cid as u16),
                None => return arg.ty,
            },
        };
        ElemType::from_type(ty).map_or(arg.ty, Type::Optional)
    }

    pub(super) fn infer_type_param(&self, g: &GenericSig, name: &str, arg_types: &[Type]) -> Option<Type> {
        let mut bindings = Bindings::new();
        for (r, &t) in g.params.iter().zip(arg_types) {
            self.infer_from_ref(g, r, t, &mut bindings);
        }
        bindings.get(name).copied()
    }

    pub(super) fn infer_return_type(
        &mut self,
        generic: &Option<Rc<GenericSig>>,
        declared: Type,
        arg_types: &[Type],
        span: Span,
    ) -> Type {
        let Some(g) = generic else { return declared };
        let mut bindings = Bindings::new();
        for (r, &t) in g.params.iter().zip(arg_types) {
            self.infer_from_ref(g, r, t, &mut bindings);
        }
        self.check_method_bounds(g, &bindings, arg_types, span);
        if bindings.is_empty() || declared == Type::Void {
            return declared;
        }
        self.resolve_with_bindings(g, &g.ret, &bindings, span)
    }

    /// `Function<? super T, R>` のような引数に渡すラムダ式の型。`? super` がなければ `None`
    pub(super) fn lower_bound_param(&mut self, g: &GenericSig, index: usize, span: Span) -> Option<Type> {
        let declared = g.params.get(index)?;
        if !has_lower_bound(declared) {
            return None;
        }
        Some(self.resolve_with_bindings(g, &with_lower_bound(declared), &Bindings::new(), span))
    }

    fn resolve_with_bindings(&mut self, g: &GenericSig, r: &TypeRef, b: &Bindings, span: Span) -> Type {
        self.push_type_params(&g.class_type_params);
        self.active_type_params.push(g.class_args.clone());
        self.push_type_params(&g.type_params);
        self.active_type_params.push(b.clone());
        let ty = self.resolve_type_ref(r, span, true, false);
        for _ in 0..4 {
            self.pop_type_params();
        }
        ty
    }

    pub(super) fn infer_from_ref(&self, g: &GenericSig, r: &TypeRef, ty: Type, b: &mut Bindings) {
        if r.dims > 0 {
            if let Type::Array(e, d) = ty {
                if d == r.dims {
                    self.infer_from_ann(g, &r.base, e.to_type(), b);
                }
            } else if r.dims == 1 {
                // 可変長引数に、要素を1つずつ渡したとき
                self.infer_from_ann(g, &r.base, ty, b);
            }
            return;
        }
        if r.type_args.is_empty() {
            self.infer_from_ann(g, &r.base, ty, b);
        } else {
            self.infer_from_args(g, &r.base, &r.type_args, ty, b);
        }
    }

    fn infer_from_ann(&self, g: &GenericSig, ann: &TypeAnn, ty: Type, b: &mut Bindings) {
        match ann {
            TypeAnn::Named(n) if g.type_params.iter().any(|(p, _)| p == n) => {
                if matches!(ty, Type::Null | Type::Error | Type::Void | Type::Any | Type::Object) {
                    return;
                }
                let merged = match (b.get(n).copied(), ty) {
                    (None, _) => ty,
                    (Some(old), new) if old == new => old,
                    (Some(Type::Class(x)), Type::Class(y)) if self.is_subclass(x, y) => ty,
                    (Some(old @ Type::Class(x)), Type::Class(y)) if self.is_subclass(y, x) => old,
                    _ => Type::Any,
                };
                b.insert(n.clone(), merged);
            }
            TypeAnn::Parameterized(base, args) => self.infer_from_args(g, base, args, ty, b),
            TypeAnn::Array(inner, d) => {
                if let Type::Array(e, dims) = ty {
                    if dims == *d {
                        self.infer_from_ann(g, inner, e.to_type(), b);
                    }
                }
            }
            _ => {}
        }
    }

    fn infer_from_args(&self, g: &GenericSig, base: &TypeAnn, args: &[TypeAnn], ty: Type, b: &mut Bindings) {
        let name = match base {
            TypeAnn::Named(n) => n.as_str(),
            _ => "",
        };
        for (i, a) in args.iter().enumerate() {
            let part = match (ty, i) {
                (Type::List(e) | Type::Collection(e) | Type::Set(e) | Type::Optional(e) | Type::Stream(e), 0) => Some(e),
                (Type::Map(k, _), 0) => Some(k),
                (Type::Map(_, v), 1) => Some(v),
                (Type::MapEntry(k, _), 0) => Some(k.to_elem()),
                (Type::MapEntry(_, v), 1) => Some(v.to_elem()),
                (Type::Class(cid), _) => {
                    let target = self.class_name_to_id.get(name);
                    let args = target.and_then(|&t| self.type_args_as(cid, t));
                    if let Some(&t) = args.and_then(|args| args.get(i)) {
                        self.infer_from_ann(g, a, t, b);
                    }
                    None
                }
                _ => functional::type_argument(name, i, ty),
            };
            if let Some(e) = part {
                self.infer_from_ann(g, a, e.to_type(), b);
            }
        }
    }
}

impl Analyzer {
    /// `andThen` / `negate` / `reversed` / `thenComparing` など、関数を組み合わせるメソッド
    pub(super) fn analyze_functional_combinator(
        &mut self,
        receiver: &TypedExpr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<TypedExpr> {
        let line = span.line;
        let any = ElemType::Object;
        let builtin = |builtin, args, ty| {
            Some(TypedExpr { kind: TypedExprKind::CallBuiltin { builtin, args }, ty, line })
        };
        let recv = receiver.clone();
        match (receiver.ty, name, args) {
            (Type::Function(a, r), "andThen", [f]) => {
                let after = self.analyze_expr_with_expected(f, Some(Type::Function(r, any)));
                let Type::Function(_, last) = after.ty else { return self.not_functional(after, f.span) };
                builtin(BuiltinId::FuncAndThen, vec![recv, after], Type::Function(a, last))
            }
            (Type::BiFunction(a, b, r), "andThen", [f]) => {
                let after = self.analyze_expr_with_expected(f, Some(Type::Function(r, any)));
                let Type::Function(_, last) = after.ty else { return self.not_functional(after, f.span) };
                builtin(BuiltinId::FuncAndThen, vec![recv, after], Type::BiFunction(a, b, last))
            }
            (Type::Function(a, r), "compose", [f]) => {
                let before = self.analyze_expr_with_expected(f, Some(Type::Function(any, a)));
                let Type::Function(first, _) = before.ty else { return self.not_functional(before, f.span) };
                builtin(BuiltinId::FuncCompose, vec![recv, before], Type::Function(first, r))
            }
            (ty @ (Type::Consumer(_) | Type::BiConsumer(_, _)), "andThen", [f]) => {
                let next = self.analyze_expr_with_expected(f, Some(ty));
                let next = self.coerce_for_assignment(next, ty, f.span, "andThen の引数");
                Some(TypedExpr {
                    kind: TypedExprKind::CallNative { name: "Consumer::andThen".to_string(), args: vec![recv, next] },
                    ty,
                    line,
                })
            }
            (ty @ (Type::Predicate(_) | Type::BiFunction(_, _, ElemType::Boolean)), "negate", []) => {
                builtin(BuiltinId::FuncNegate, vec![recv], ty)
            }
            (ty @ (Type::Predicate(_) | Type::BiFunction(_, _, ElemType::Boolean)), "and" | "or", [f]) => {
                let other = self.analyze_expr_with_expected(f, Some(ty));
                let other = self.coerce_for_assignment(other, ty, f.span, &format!("{} の引数", name));
                let id = if name == "and" { BuiltinId::FuncAnd } else { BuiltinId::FuncOr };
                builtin(id, vec![recv, other], ty)
            }
            (ty @ Type::Comparator(_), "reversed", []) => builtin(BuiltinId::CompReversed, vec![recv], ty),
            (
                ty @ Type::Comparator(elem),
                "thenComparing" | "thenComparingInt" | "thenComparingLong" | "thenComparingDouble",
                [key, rest @ ..],
            ) if rest.len() <= usize::from(name == "thenComparing") => {
                let takes_key = name != "thenComparing"
                    || !rest.is_empty()
                    || matches!(&key.kind, ExprKind::MethodRef { .. })
                    || matches!(&key.kind, ExprKind::MethodCall { name, args, .. } if name == "identity" && args.is_empty())
                    || matches!(&key.kind, ExprKind::Lambda { params, .. } if params.len() == 1);
                let mut other = if takes_key {
                    self.analyze_expr_with_expected(key, Some(Type::Function(elem, any)))
                } else {
                    self.analyze_expr_with_expected(key, Some(ty))
                };
                if let Some(comp) = rest.first() {
                    let key_ty = match other.ty {
                        Type::Function(_, r) => r,
                        _ => any,
                    };
                    let comp = self.analyze_expr_with_expected(comp, Some(Type::Comparator(key_ty)));
                    other = TypedExpr {
                        kind: TypedExprKind::CallNative {
                            name: "Comparator::comparingWith".to_string(),
                            args: vec![other, comp],
                        },
                        ty,
                        line,
                    };
                } else if let Type::Function(_, key_ty) = other.ty {
                    self.check_comparable(key_ty, "thenComparing", key.span);
                    other = builtin(BuiltinId::CompComparing, vec![other], ty)?;
                }
                let other = self.coerce_for_assignment(other, ty, key.span, &format!("{} の引数", name));
                builtin(BuiltinId::CompThenComparing, vec![recv, other], ty)
            }
            _ => None,
        }
    }

    fn not_functional(&mut self, arg: TypedExpr, span: Span) -> Option<TypedExpr> {
        if arg.ty != Type::Error {
            let shown = self.format_type(arg.ty);
            self.error(format!("関数を渡す必要がありますが、{} 型が渡されました", shown), span);
        }
        Some(error_typed_expr(arg.line))
    }
}
