//! 型引数を当てはめたクラス（`Box<String>` など）と、要素の型の推論

use super::closures::{Bindings, GenericSig};
use super::*;

/// 当てはめたクラスの数の上限（`Foo<Foo<T>>` のように増え続ける宣言への備え）
const MAX_CLASSES: usize = 5000;

/// 型パラメータを持つクラスの宣言
pub(super) struct GenericDecl {
    type_params: Vec<(String, Option<String>)>,
    fields: Vec<(String, TypeRef)>,
    ctors: Vec<Vec<Param>>,
    /// （関数番号, 型パラメータ, 引数の型, 戻り値の型）
    methods: Vec<(u16, Vec<(String, Option<String>)>, Vec<TypeRef>, TypeRef)>,
}

/// クラスで使える型パラメータと、親ごとの型引数
pub(super) type SuperArgs = (Vec<(String, Option<String>)>, Vec<(u16, Vec<TypeAnn>)>);

/// 内部クラスから使える、外側のクラスのものも含めた型パラメータ
pub(super) fn type_params_in_scope(program: &Program, cls: &ClassDecl) -> Vec<(String, Option<String>)> {
    let mut params = Vec::new();
    let mut cur = Some(cls);
    for _ in 0..32 {
        let Some(c) = cur else { break };
        for p in &c.type_params {
            if !params.iter().any(|(n, _)| n == &p.0) {
                params.push(p.clone());
            }
        }
        cur = c
            .enclosing_class
            .as_ref()
            .filter(|_| !c.is_static_nested)
            .and_then(|name| program.classes.iter().find(|o| &o.name == name));
    }
    params.extend(cls.outer_type_params.iter().cloned());
    params
}

impl GenericDecl {
    pub(super) fn new(cls: &ClassDecl, type_params: Vec<(String, Option<String>)>, method_ids: Vec<u16>) -> Self {
        Self {
            type_params,
            fields: cls.fields.iter().filter(|f| !f.is_static).map(|f| (f.name.clone(), f.ty.clone())).collect(),
            ctors: cls.constructors.iter().map(|c| c.params.clone()).collect(),
            methods: cls
                .methods
                .iter()
                .zip(method_ids)
                .filter(|(m, _)| !m.is_static)
                .map(|(m, id)| {
                    let params = m.params.iter().map(|p| p.ty.clone()).collect();
                    (id, m.type_params.clone(), params, m.return_type.clone())
                })
                .collect(),
        }
    }
}

impl GenericDecl {
    pub(super) fn type_params(&self) -> &[(String, Option<String>)] {
        &self.type_params
    }

    pub(super) fn field_type(&self, name: &str) -> Option<&TypeRef> {
        self.fields.iter().find(|(n, _)| n == name).map(|f| &f.1)
    }

    /// メソッド `func_id` を宣言したクラスなら、型パラメータ `name` の位置と上限
    pub(super) fn type_param_of(&self, func_id: u16, name: &str) -> Option<(usize, Option<String>)> {
        self.methods.iter().find(|m| m.0 == func_id)?;
        let index = self.type_params.iter().position(|(n, _)| n == name)?;
        Some((index, self.type_params[index].1.clone()))
    }
}

impl Analyzer {
    pub(super) fn origin(&self, cid: u16) -> u16 {
        self.classes[cid as usize].origin
    }

    pub(super) fn is_generic(&self, cid: u16) -> bool {
        self.classes[cid as usize].type_param_count > 0
    }

    /// 型引数の型。`Object` と区別するため、型が決まらない型パラメータは `Any` のまま返す
    pub(super) fn resolve_type_arg(&mut self, ann: &TypeAnn, span: Span) -> Type {
        if let TypeAnn::Named(n) = ann {
            if let Some(ty) = self.lookup_type_param(n) {
                return ty;
            }
        }
        self.resolve_elem_type(ann, span).map_or(Type::Error, ElemType::to_type)
    }

    /// `Function<String>` のように、型引数の数が違っていればエラーにする
    pub(super) fn check_type_arg_count(&mut self, tr: &TypeRef, span: Span) -> bool {
        if tr.type_args.is_empty() {
            return true;
        }
        let name = match &tr.base {
            TypeAnn::Named(n) => n.as_str(),
            TypeAnn::List | TypeAnn::Set | TypeAnn::Collection | TypeAnn::Optional | TypeAnn::Stream => "List",
            TypeAnn::Predicate | TypeAnn::Consumer | TypeAnn::Supplier | TypeAnn::Comparator => "List",
            TypeAnn::UnaryOperator | TypeAnn::BinaryOperator => "List",
            TypeAnn::Map | TypeAnn::Function => "Map",
            TypeAnn::BiFunction => "BiFunction",
            TypeAnn::Runnable => "Runnable",
            TypeAnn::String | TypeAnn::StringBuilder | TypeAnn::Object => "String",
            base if base.is_boxed_primitive() => "Integer",
            _ => return true,
        };
        // `List` などの専用の型は、自作のクラスではないことが分かっている
        let own = matches!(tr.base, TypeAnn::Named(_)).then(|| self.class_name_to_id.get(name).copied()).flatten();
        let count = match own {
            _ if self.lookup_type_param(name).is_some() => None,
            Some(cid) => self.generic_decls.get(&self.origin(cid)).map(|decl| decl.type_params.len()),
            None => functional::type_param_count(name),
        };
        let Some(count) = count.filter(|&n| n != tr.type_args.len()) else { return true };
        let message = match count {
            0 => "この型には型引数を付けられません".to_string(),
            n => format!("型引数の数が違います（{n}個必要ですが、{}個書かれています）", tr.type_args.len()),
        };
        if !self.diagnostics.iter().any(|d| d.span == span && d.message == message) {
            self.error(message, span);
        }
        false
    }

    /// `Comparable` でないことが分かっている型で順序を決めようとしていれば、エラーにする
    pub(super) fn check_comparable(&mut self, elem: ElemType, method: &str, span: Span) {
        let ty = elem.to_type();
        let is_wrong = match ty {
            Type::Class(c) => !self.classes[c as usize].is_comparable,
            Type::Array(..) | Type::List(_) | Type::Set(_) | Type::Collection(_) | Type::Map(..) | Type::MapEntry(..) | Type::Optional(_) => true,
            _ => false,
        };
        if is_wrong {
            let name = self.format_type(ty);
            self.report_not_comparable(&name, method, span);
        }
    }

    pub(super) fn report_not_comparable(&mut self, name: &str, method: &str, span: Span) {
        let message = format!("'{name}' は Comparable を実装していないので、{method} で順序を決められません（Comparator を渡してください）");
        if !self.diagnostics.iter().any(|d| d.span == span && d.message == message) {
            self.error(message, span);
        }
    }

    /// `A<T extends Number>` に `A<String>` のような、上限に合わない型引数を当てはめていないか。
    /// `is_exact` でなければ `? extends X` の `X` かもしれないので、合うことがありえない型だけを調べる
    pub(super) fn check_bounds(&mut self, cid: u16, args: &[Type], is_exact: bool, span: Span) {
        let cid = self.origin(cid);
        if let Some(pending) = &mut self.pending_bounds {
            pending.push((cid, args.to_vec(), is_exact, span));
            return;
        }
        let Some(decl) = self.generic_decls.get(&cid).cloned() else { return };
        for ((name, bound), &arg) in decl.type_params.iter().zip(args) {
            let Some(bound) = bound else { continue };
            if self.fits_bound(arg, bound, is_exact) {
                continue;
            }
            let shown = ElemType::from_type(arg).map_or_else(|| self.format_type(arg), |e| e.boxed_display_name());
            let class = self.classes[cid as usize].name.clone();
            let message = format!("{shown} 型は、'{class}' の型パラメータ {name} の上限（extends {bound}）に合いません");
            if !self.diagnostics.iter().any(|d| d.span == span && d.message == message) {
                self.error(message, span);
            }
        }
    }

    pub(super) fn fits_bound(&self, arg: Type, bound: &str, is_exact: bool) -> bool {
        if let Some(&b) = self.class_name_to_id.get(bound) {
            return match arg {
                Type::Class(a) if is_exact => self.is_subclass(self.origin(a), b),
                _ => !self.never_related(arg, Type::Class(b)),
            };
        }
        match (bound, arg) {
            ("Number", Type::Class(a)) => self.classes[a as usize].is_interface,
            ("Number", _) => !matches!(arg, Type::String | Type::Boolean | Type::Char),
            ("Comparable", Type::Class(a)) => {
                let info = &self.classes[self.origin(a) as usize];
                info.is_comparable || info.is_interface || info.is_enum
            }
            _ => true,
        }
    }

    /// クラスに型引数を当てはめる。型引数が分からなければ元のクラスを返す
    pub(super) fn instantiate(&mut self, cid: u16, args: Vec<Type>) -> u16 {
        let cid = self.origin(cid);
        if args.len() != self.classes[cid as usize].type_param_count {
            return cid;
        }
        self.instantiate_unchecked(cid, args)
    }

    /// `BST<String, Integer>` から見た内部クラス `Node` に、外側の型引数を当てはめる
    fn bind_inner(&mut self, ty: Type, class_args: &Bindings) -> Type {
        match ty {
            Type::Class(cid) => {
                let Some(decl) = self.inner_decls.get(&cid).cloned() else { return ty };
                let args = decl.type_params.iter().map(|(n, _)| class_args.get(n).copied().unwrap_or(Type::Any));
                Type::Class(self.instantiate_unchecked(cid, args.collect()))
            }
            Type::Array(e, dims) => {
                let bound = self.bind_inner(e.to_type(), class_args);
                ElemType::from_type(bound).map_or(ty, |e| Type::Array(e, dims))
            }
            Type::List(e) => {
                let bound = self.bind_inner(e.to_type(), class_args);
                ElemType::from_type(bound).map_or(ty, Type::List)
            }
            _ => ty,
        }
    }

    fn instantiate_unchecked(&mut self, cid: u16, args: Vec<Type>) -> u16 {
        if args.iter().all(|a| matches!(a, Type::Any | Type::Object | Type::Error))
        {
            return cid;
        }
        if let Some(&id) = self.instances.get(&(cid, args.clone())) {
            return id;
        }
        let depth = args.iter().map(|&a| self.type_depth(a)).max().unwrap_or(0);
        if self.classes.len() >= MAX_CLASSES || depth > 8 {
            return cid;
        }
        let id = self.classes.len() as u16;
        let shown: Vec<String> = args
            .iter()
            .map(|&a| ElemType::from_type(a).unwrap_or(ElemType::Object).boxed_display_name())
            .collect();
        let name = self.classes[cid as usize].name.clone();
        push_class_name(if self.is_generic(cid) { format!("{name}<{}>", shown.join(", ")) } else { name });
        let mut info = self.classes[cid as usize].clone();
        info.type_args = args.clone();
        self.classes.push(info);
        self.instances.insert((cid, args), id);
        match &mut self.pending_instances {
            Some(pending) => pending.push(id),
            None => self.fill_instance(id),
        }
        id
    }

    fn type_depth(&self, ty: Type) -> usize {
        match ty {
            Type::Class(c) => {
                1 + self.classes[c as usize].type_args.iter().map(|&a| self.type_depth(a)).max().unwrap_or(0)
            }
            Type::List(e) | Type::Collection(e) | Type::Set(e) | Type::Optional(e) | Type::Array(e, _) => 1 + self.type_depth(e.to_type()),
            Type::Map(k, v) => 1 + self.type_depth(k.to_type()).max(self.type_depth(v.to_type())),
            _ => 0,
        }
    }

    /// 宣言の登録が終わったあとで、それまでに現れたクラスのメンバーを当てはめる
    pub(super) fn fill_pending_instances(&mut self) {
        let pending = self.pending_instances.take().unwrap_or_default();
        let mut with_supers: Vec<u16> = self.super_args.keys().copied().collect();
        with_supers.sort_unstable();
        for id in with_supers {
            let mut info = self.classes[id as usize].clone();
            self.apply_super_args(&mut info, &Bindings::new());
            self.classes[id as usize] = info;
        }
        for id in pending {
            let (origin, args) = (self.origin(id), self.classes[id as usize].type_args.clone());
            self.classes[id as usize] = ClassInfo { type_args: args, ..self.classes[origin as usize].clone() };
            self.fill_instance(id);
        }
        for (cid, args, is_exact, span) in self.pending_bounds.take().unwrap_or_default() {
            self.check_bounds(cid, &args, is_exact, span);
        }
    }

    /// `class Str extends Base<String>` の、親から受け継いだメンバーの型を決める
    fn apply_super_args(&mut self, info: &mut ClassInfo, class_args: &Bindings) {
        let Some(decl) = self.super_args.get(&info.origin).cloned() else { return };
        let reported = self.diagnostics.len();
        let outer = std::mem::take(&mut self.active_type_params);
        self.push_type_params(&decl.0);
        self.active_type_params.push(class_args.clone());
        info.super_instances.clear();
        for (sup, args) in &decl.1 {
            let args = args.iter().map(|a| self.resolve_type_arg(a, Span::new(0, 0, 1, 1))).collect();
            let sup = self.instantiate(*sup, args);
            info.super_instances.push(sup);
            let sup = &self.classes[sup as usize];
            if info.parent == Some(sup.origin) {
                for (f, inherited) in info.fields.iter_mut().zip(&sup.fields) {
                    f.ty = inherited.ty;
                }
            }
            for m in info.methods.values_mut().flatten() {
                if let Some(inherited) = sup.methods.values().flatten().find(|s| s.func_id == m.func_id) {
                    m.params.clone_from(&inherited.params);
                    m.return_type = inherited.return_type;
                    m.generic.clone_from(&inherited.generic);
                }
            }
        }
        self.active_type_params = outer;
        self.diagnostics.truncate(reported);
    }

    /// `cid` を親クラス・インターフェース `target` として見たときの型引数
    pub(super) fn type_args_as(&self, cid: u16, target: u16) -> Option<&[Type]> {
        let mut queue = vec![cid];
        let mut i = 0;
        while i < queue.len() && i < 64 {
            let info = &self.classes[queue[i] as usize];
            if info.origin == target {
                return Some(&info.type_args);
            }
            queue.extend(info.super_instances.iter().chain(&info.parent).chain(&info.interfaces));
            i += 1;
        }
        None
    }

    fn fill_instance(&mut self, id: u16) {
        let origin = self.origin(id);
        let decl = self.generic_decls.get(&origin).or_else(|| self.inner_decls.get(&origin)).cloned();
        let Some(decl) = decl else { return };
        let mut info = self.classes[id as usize].clone();
        let class_args: Bindings = decl
            .type_params
            .iter()
            .zip(&info.type_args)
            .filter(|(_, t)| !matches!(t, Type::Any | Type::Error))
            .map(|((name, _), &t)| (name.clone(), t))
            .collect();
        // 宣言側のエラーは、宣言を登録したときに報告している
        let reported = self.diagnostics.len();
        let outer = std::mem::take(&mut self.active_type_params);
        self.push_type_params(&decl.type_params);
        self.active_type_params.push(class_args.clone());
        let span = Span::new(0, 0, 1, 1);

        for (name, ty) in &decl.fields {
            let ty = self.resolve_type_ref(ty, span, false, false);
            let ty = self.bind_inner(ty, &class_args);
            if let Some(f) = info.fields.iter_mut().rev().find(|f| &f.name == name) {
                f.is_boxed |= f.ty == Type::Any;
                f.ty = ty;
            }
        }
        for (ctor, params) in info.constructors.iter_mut().zip(&decl.ctors) {
            ctor.params = params.iter().map(|p| self.resolve_type_ref(&p.ty, p.span, false, false)).collect();
        }
        for (func_id, type_params, params, ret) in &decl.methods {
            self.push_type_params(type_params);
            let params: Vec<Type> = params.iter().map(|p| self.resolve_type_ref(p, span, false, false)).collect();
            let ret = self.resolve_type_ref(ret, span, true, false);
            let ret = self.bind_inner(ret, &class_args);
            self.pop_type_params();
            for m in info.methods.values_mut().flatten().filter(|m| m.func_id == *func_id) {
                m.params = params.clone();
                m.return_type = ret;
                m.generic = m.generic.as_ref().map(|g| g.with_class_args(class_args.clone()));
            }
        }

        self.active_type_params = outer;
        self.diagnostics.truncate(reported);
        self.apply_super_args(&mut info, &class_args);
        self.classes[id as usize] = info;
    }

    /// `new Box<>("a")` の型引数を、コンストラクタの引数から求める
    pub(super) fn infer_instance(&mut self, cid: u16, ctor_func_id: u16, arg_types: &[Type], _span: Span) -> u16 {
        let Some(decl) = self.generic_decls.get(&cid).cloned() else { return cid };
        let ctor = self.classes[cid as usize].constructors.iter().position(|c| c.func_id == ctor_func_id);
        let Some(params) = ctor.and_then(|i| decl.ctors.get(i)) else { return cid };
        let sig = GenericSig::of_ctor(&decl.type_params, params);
        let mut bindings = Bindings::new();
        for (p, &ty) in params.iter().zip(arg_types) {
            self.infer_from_ref(&sig, &p.ty, ty, &mut bindings);
        }
        let args = decl.type_params.iter().map(|(n, _)| bindings.get(n).copied().unwrap_or(Type::Any)).collect();
        self.instantiate(cid, args)
    }

    /// 仮想呼び出しの表で使う名前。オーバーライドの対応が取れるように、型引数を消す。
    /// `g(int)` と `g(Integer)` は、別のメソッドとして扱う
    pub(super) fn method_key(&self, name: &str, params: &[Type], func_id: u16) -> String {
        let show = |(i, &p): (usize, &Type)| match self.erase(p) {
            p if self.reference_params.contains(&(func_id, i)) => {
                ElemType::from_type(p).map_or_else(|| p.display_name(), ElemType::boxed_display_name)
            }
            p => p.display_name(),
        };
        let shown: Vec<String> = params.iter().enumerate().map(show).collect();
        format!("{}({})", name, shown.join(","))
    }

    /// クラス `view` から見て、`child` が `parent` をオーバーライドしているか。
    /// `Repo<T extends Animal>` の `add(T)` は、`Repo<Dog>` を実装したクラスでは `add(Dog)` になる
    pub(super) fn overrides_with_type_args(&self, program: &Program, view: u16, parent: u16, child: u16) -> bool {
        let find = |id: u16| {
            let &(class, index) = self.method_decls.get(&id)?;
            Some((class, program.classes[class as usize].methods.get(index)?))
        };
        let (Some((a, parent)), Some((b, child))) = (find(parent), find(child)) else { return false };
        let shown = |class: u16, m: &MethodDecl, p: &Param| {
            let index = match &p.ty.base {
                TypeAnn::Named(n) if !m.type_params.iter().any(|(t, _)| t == n) => {
                    program.classes[class as usize].type_params.iter().position(|(t, _)| t == n)
                }
                _ => None,
            };
            let base = match index {
                Some(i) => self.type_arg_seen_from(program, view, class, i, 0)?,
                None => p.ty.base.clone(),
            };
            Some(if let TypeAnn::Parameterized(head, _) = base { *head } else { base })
        };
        parent.params.len() == child.params.len()
            && parent.params.iter().zip(&child.params).all(|(p, q)| {
                p.ty.dims == q.ty.dims
                    && match shown(a, parent, p) {
                        Some(ty) => shown(b, child, q) == Some(ty),
                        // `new Repo<>() { … }` の型引数は、ここではまだ決まっていない
                        None => is_anon_class_name(&program.classes[view as usize].name) && self.within_bound(program, a, p, q),
                    }
            })
    }

    /// 引数 `q` の型が、クラス `class` の型パラメータを書いた引数 `p` の上限に合うか
    fn within_bound(&self, program: &Program, class: u16, p: &Param, q: &Param) -> bool {
        let (TypeAnn::Named(param), TypeAnn::Named(actual)) = (&p.ty.base, &q.ty.base) else { return false };
        let bound = program.classes[class as usize].type_params.iter().find(|(n, _)| n == param).and_then(|(_, b)| b.as_ref());
        match (bound.and_then(|b| self.class_name_to_id.get(b)), self.class_name_to_id.get(actual)) {
            (Some(&bound), Some(&actual)) => self.is_subclass(actual, bound),
            _ => false,
        }
    }

    /// クラス `view` から見た、親クラスやインターフェース `target` の `index` 番目の型引数
    fn type_arg_seen_from(&self, program: &Program, view: u16, target: u16, index: usize, depth: usize) -> Option<TypeAnn> {
        let class = &program.classes[view as usize];
        if view == target {
            return Some(TypeAnn::Named(class.type_params.get(index)?.0.clone()));
        }
        if depth > 32 {
            return None;
        }
        class.super_class.iter().chain(&class.interfaces).find_map(|name| {
            let &sup = self.class_name_to_id.get(name)?;
            let found = self.type_arg_seen_from(program, sup, target, index, depth + 1)?;
            let params = &program.classes[sup as usize].type_params;
            let position = params.iter().position(|(t, _)| matches!(&found, TypeAnn::Named(n) if n == t));
            match position {
                Some(i) => class.super_args.iter().find(|(n, _)| n == name)?.1.get(i).cloned(),
                None => Some(found),
            }
        })
    }

    fn erase(&self, ty: Type) -> Type {
        let any = ElemType::Object;
        match ty {
            Type::Class(c) => Type::Class(self.origin(c)),
            Type::Array(e, d) => Type::Array(ElemType::from_type(self.erase(e.to_type())).unwrap_or(any), d),
            Type::List(_) => Type::List(any),
            Type::Collection(_) => Type::Collection(any),
            Type::Set(_) => Type::Set(any),
            Type::Map(_, _) => Type::Map(any, any),
            Type::Optional(_) => Type::Optional(any),
            Type::Stream(_) => Type::Stream(any),
            Type::MapEntry(_, _) => Type::Builtin(BuiltinClass::MapEntry),
            other => other,
        }
    }

    /// 同じ種類のコレクションやクラスで、型引数も食い違わないか。
    /// `Object` は、内側では型が分からない部分として扱う
    pub(super) fn same_generic(&self, a: Type, b: Type) -> bool {
        let same = |x: ElemType, y: ElemType| x == y || self.same_generic(x.to_type(), y.to_type());
        let is_raw = |e: ElemType| e == ElemType::Object;
        match (a, b) {
            (Type::Class(x), Type::Class(y)) => self.origin(x) == self.origin(y),
            (Type::List(x), Type::List(y))
            | (Type::Collection(x), Type::Collection(y))
            | (Type::Set(x), Type::Set(y))
            | (Type::Optional(x), Type::Optional(y))
            | (Type::Stream(x), Type::Stream(y)) => is_raw(x) || is_raw(y) || same(x, y),
            (Type::Map(k, v), Type::Map(l, w)) => {
                (is_raw(k) && is_raw(v)) || (is_raw(l) && is_raw(w)) || (same(k, l) && same(v, w))
            }
            (Type::Array(x, d), Type::Array(y, e)) => d == e && same(x, y),
            (Type::Builtin(BuiltinClass::PriorityQueue), Type::List(_)) => true,
            (Type::Supplier(x), Type::Supplier(y)) | (Type::Comparator(x), Type::Comparator(y)) if same(x, y) => true,
            (Type::Function(x, r), Type::Function(y, s)) if same(x, y) && same(r, s) => true,
            (Type::BiFunction(x, y, r), Type::BiFunction(z, w, s)) if same(x, z) && same(y, w) && same(r, s) => true,
            _ => functional::is_assignable(a, b),
        }
    }

    /// `List.of(a, b, c)` などの要素の型
    pub(super) fn common_elem_type(&self, items: &[TypedExpr]) -> Type {
        let mut common = Type::Null;
        for ty in items.iter().map(|i| i.ty) {
            common = match (common, ty) {
                (Type::Error, _) | (_, Type::Error) => Type::Error,
                (a, b) if a == b => a,
                (Type::Null, b) => b,
                (a, Type::Null) => a,
                (a, b) if self.same_generic(a, b) => a,
                (a, b) => self.common_type(a, b, None),
            };
        }
        if common == Type::Null {
            Type::Object
        } else {
            common
        }
    }

    /// `groupingBy` の2番目以降に渡すコレクター。ストリームを受け取って集める関数として解析する
    pub(super) fn analyze_downstream(&mut self, collector: &Expr, elem: ElemType) -> (TypedExpr, Type) {
        let span = collector.span;
        let param = "__group".to_string();
        let lambda = Expr {
            kind: ExprKind::Lambda {
                is_class: false,
                params: vec![param.clone()],
                param_types: vec![None],
                body: LambdaBody::Expr(Box::new(Expr {
                    kind: ExprKind::MethodCall {
                        target: Some(Box::new(Expr { kind: ExprKind::Ident(param), span })),
                        name: "collect".to_string(),
                        args: vec![collector.clone()],
                    },
                    span,
                })),
            },
            span,
        };
        let stream = ElemType::from_type(Type::Stream(elem)).unwrap_or(ElemType::Object);
        let func = self.analyze_expr_with_expected(&lambda, Some(Type::Function(stream, ElemType::Object)));
        let ty = match func.ty {
            Type::Function(_, r) => r.to_type(),
            _ => Type::Error,
        };
        (func, ty)
    }

    pub(super) fn priority_queue_elem(&self, queue: &TypedExpr) -> ElemType {
        match &queue.kind {
            TypedExprKind::LocalGet(slot) => self.lookup_local_generic_arg0(*slot).and_then(ElemType::from_type),
            TypedExprKind::GetField { target, field_idx } => match target.ty {
                Type::Class(c) => {
                    let field = self.classes[c as usize].fields.iter().find(|f| f.idx == *field_idx);
                    field.and_then(|f| self.queue_fields.get(&(self.origin(c), f.name.clone())).copied())
                }
                _ => None,
            },
            _ => None,
        }
        .unwrap_or(ElemType::Object)
    }

    /// `Integer` など、null になりうる基本型の値か
    pub(super) fn is_nullable_boxed(&self, expr: &TypedExpr) -> bool {
        (expr.ty.is_numeric() || expr.ty == Type::Boolean)
            && match &expr.kind {
                TypedExprKind::CallUser { func_id, .. } => !self.primitive_funcs.contains(func_id),
                TypedExprKind::CallVirtual { receiver, method_name, .. } => match receiver.ty {
                    Type::Class(c) => self.classes[c as usize]
                        .methods
                        .values()
                        .flatten()
                        .any(|m| &m.key == method_name && m.returns_boxed),
                    _ => false,
                },
                TypedExprKind::GetField { target, field_idx } => match target.ty {
                    Type::Class(c) => {
                        self.classes[c as usize].fields.iter().any(|f| f.idx == *field_idx && f.is_boxed)
                    }
                    _ => false,
                },
                TypedExprKind::Ternary { then_expr, else_expr, .. } => [then_expr, else_expr]
                    .iter()
                    .any(|e| e.ty == Type::Null || self.is_nullable_boxed(e)),
                TypedExprKind::CallBuiltin { builtin, .. } => matches!(
                    builtin,
                    BuiltinId::MapGet | BuiltinId::MapRemove | BuiltinId::MapPut | BuiltinId::ListGet
                ),
                TypedExprKind::CallNative { name, .. } => {
                    matches!(name.as_str(), "Iterator::next" | "Iterator::previous" | "List::poll" | "List::peek" | "List::pollFirst" | "List::pollLast"
                        | "List::peekFirst" | "List::peekLast" | "PriorityQueue::poll" | "PriorityQueue::peek"
                        | "Map.Entry::getValue" | "Map::merge" | "Map::compute" | "Map::computeIfAbsent")
                }
                _ => self.is_boxed_var_expr(expr),
            }
    }
}
