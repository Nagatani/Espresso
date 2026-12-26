//! 標準の関数型インターフェースの一覧
//!
//! プリミティブ向けの派生（`IntPredicate` など）は、専用の型を増やさず
//! 総称版の型（`Predicate<Integer>` など）として扱う。

use crate::ast::{Access, ClassDecl, MethodDecl, Param, TypeAnn, TypeRef};
use crate::types::{ElemType, Type};

/// 抽象メソッドの名前と引数の数
pub fn method_of(interface: &str) -> Option<(&'static str, usize)> {
    Some(match interface {
        "Runnable" => ("run", 0),
        "Callable" => ("call", 0),
        "Supplier" => ("get", 0),
        "IntSupplier" => ("getAsInt", 0),
        "LongSupplier" => ("getAsLong", 0),
        "DoubleSupplier" => ("getAsDouble", 0),
        "BooleanSupplier" => ("getAsBoolean", 0),
        "Consumer" | "IntConsumer" | "LongConsumer" | "DoubleConsumer" => ("accept", 1),
        "BiConsumer" | "ObjIntConsumer" | "ObjLongConsumer" | "ObjDoubleConsumer" => ("accept", 2),
        "Predicate" | "IntPredicate" | "LongPredicate" | "DoublePredicate" => ("test", 1),
        "BiPredicate" => ("test", 2),
        "Function" | "UnaryOperator" | "IntFunction" | "LongFunction" | "DoubleFunction" => ("apply", 1),
        "BiFunction" | "BinaryOperator" => ("apply", 2),
        "ToIntFunction" | "IntUnaryOperator" | "DoubleToIntFunction" | "LongToIntFunction" => ("applyAsInt", 1),
        "ToLongFunction" | "LongUnaryOperator" | "IntToLongFunction" | "DoubleToLongFunction" => ("applyAsLong", 1),
        "ToDoubleFunction" | "DoubleUnaryOperator" | "IntToDoubleFunction" | "LongToDoubleFunction" => {
            ("applyAsDouble", 1)
        }
        "ToIntBiFunction" | "IntBinaryOperator" => ("applyAsInt", 2),
        "ToLongBiFunction" | "LongBinaryOperator" => ("applyAsLong", 2),
        "ToDoubleBiFunction" | "DoubleBinaryOperator" => ("applyAsDouble", 2),
        "Comparator" => ("compare", 2),
        _ => return None,
    })
}

/// 標準ライブラリの型の、型パラメータの数。分からない型は `None`
pub fn type_param_count(name: &str) -> Option<usize> {
    Some(match name {
        "Map" | "HashMap" | "LinkedHashMap" | "TreeMap" | "SortedMap" | "NavigableMap" | "ConcurrentHashMap" | "ConcurrentMap"
        | "EnumMap" | "Hashtable" | "WeakHashMap" | "IdentityHashMap" | "Map.Entry" | "Entry" | "SimpleEntry"
        | "SimpleImmutableEntry" | "BiConsumer" | "BiPredicate" | "Function" | "ToIntBiFunction" | "ToLongBiFunction"
        | "ToDoubleBiFunction" => 2,
        "BiFunction" | "Collector" => 3,
        "List" | "ArrayList" | "LinkedList" | "Vector" | "Stack" | "Set" | "HashSet" | "LinkedHashSet" | "TreeSet"
        | "SortedSet" | "NavigableSet" | "EnumSet" | "Collection" | "Iterable" | "Iterator" | "ListIterator" | "Queue" | "Deque"
        | "ArrayDeque" | "PriorityQueue" | "Optional" | "Stream" | "Comparator" | "Comparable" | "Class" | "Callable"
        | "Supplier" | "Consumer" | "Predicate" | "UnaryOperator" | "BinaryOperator" | "IntFunction" | "LongFunction"
        | "DoubleFunction" | "ToIntFunction" | "ToLongFunction" | "ToDoubleFunction" | "ObjIntConsumer" | "ObjLongConsumer"
        | "ObjDoubleConsumer" => 1,
        "String" | "StringBuilder" | "StringBuffer" | "Object" | "Integer" | "Long" | "Short" | "Byte" | "Float" | "Double"
        | "Boolean" | "Character" | "Number" | "Scanner" | "Random" | "BigDecimal" | "BigInteger" | "IntStream" | "LongStream"
        | "DoubleStream" | "OptionalInt" | "OptionalLong" | "OptionalDouble" | "LocalDate" | "LocalTime" | "LocalDateTime" => 0,
        _ if method_of(name).is_some() => 0,
        _ => return None,
    })
}

/// 名前と型引数から、対応する型を求める
pub fn resolve(interface: &str, args: &[ElemType]) -> Option<Type> {
    use ElemType::{Boolean, Double, Int, Long};
    let arg = |i: usize| args.get(i).copied().unwrap_or(ElemType::Object);
    Some(match interface {
        "Runnable" => Type::Runnable,
        "Callable" | "Supplier" => Type::Supplier(arg(0)),
        "IntSupplier" => Type::Supplier(Int),
        "LongSupplier" => Type::Supplier(Long),
        "DoubleSupplier" => Type::Supplier(Double),
        "BooleanSupplier" => Type::Supplier(Boolean),
        "Consumer" => Type::Consumer(arg(0)),
        "IntConsumer" => Type::Consumer(Int),
        "LongConsumer" => Type::Consumer(Long),
        "DoubleConsumer" => Type::Consumer(Double),
        "BiConsumer" => Type::BiConsumer(arg(0), arg(1)),
        "ObjIntConsumer" => Type::BiConsumer(arg(0), Int),
        "ObjLongConsumer" => Type::BiConsumer(arg(0), Long),
        "ObjDoubleConsumer" => Type::BiConsumer(arg(0), Double),
        "Predicate" => Type::Predicate(arg(0)),
        "IntPredicate" => Type::Predicate(Int),
        "LongPredicate" => Type::Predicate(Long),
        "DoublePredicate" => Type::Predicate(Double),
        "BiPredicate" => Type::BiFunction(arg(0), arg(1), Boolean),
        "Function" => Type::Function(arg(0), arg(1)),
        "UnaryOperator" => Type::Function(arg(0), arg(0)),
        "IntFunction" => Type::Function(Int, arg(0)),
        "LongFunction" => Type::Function(Long, arg(0)),
        "DoubleFunction" => Type::Function(Double, arg(0)),
        "ToIntFunction" => Type::Function(arg(0), Int),
        "ToLongFunction" => Type::Function(arg(0), Long),
        "ToDoubleFunction" => Type::Function(arg(0), Double),
        "IntUnaryOperator" => Type::Function(Int, Int),
        "LongUnaryOperator" => Type::Function(Long, Long),
        "DoubleUnaryOperator" => Type::Function(Double, Double),
        "IntToLongFunction" => Type::Function(Int, Long),
        "IntToDoubleFunction" => Type::Function(Int, Double),
        "LongToIntFunction" => Type::Function(Long, Int),
        "LongToDoubleFunction" => Type::Function(Long, Double),
        "DoubleToIntFunction" => Type::Function(Double, Int),
        "DoubleToLongFunction" => Type::Function(Double, Long),
        "BiFunction" => Type::BiFunction(arg(0), arg(1), arg(2)),
        "BinaryOperator" => Type::BiFunction(arg(0), arg(0), arg(0)),
        "ToIntBiFunction" => Type::BiFunction(arg(0), arg(1), Int),
        "ToLongBiFunction" => Type::BiFunction(arg(0), arg(1), Long),
        "ToDoubleBiFunction" => Type::BiFunction(arg(0), arg(1), Double),
        "IntBinaryOperator" => Type::BiFunction(Int, Int, Int),
        "LongBinaryOperator" => Type::BiFunction(Long, Long, Long),
        "DoubleBinaryOperator" => Type::BiFunction(Double, Double, Double),
        "Comparator" => Type::Comparator(arg(0)),
        _ => return None,
    })
}

/// 型引数 `i` 番目に当たる要素型（`resolve` の逆。型推論で使う）
pub fn type_argument(interface: &str, i: usize, ty: Type) -> Option<ElemType> {
    let parts: Vec<ElemType> = match (interface, ty) {
        ("IntFunction" | "LongFunction" | "DoubleFunction", Type::Function(_, r)) => vec![r],
        (_, Type::Supplier(t) | Type::Consumer(t) | Type::Predicate(t) | Type::Comparator(t)) => vec![t],
        (_, Type::BiConsumer(a, b)) => vec![a, b],
        (_, Type::Function(a, r)) => vec![a, r],
        (_, Type::BiFunction(a, b, r)) => vec![a, b, r],
        _ => return None,
    };
    parts.get(i).copied()
}

/// 関数型インターフェースの値同士として代入できるか。`Object` は型が分からない部分を表す
pub fn is_assignable(from: Type, to: Type) -> bool {
    // 例外どうしは、ラムダ式の型を推論するときにどのクラスになるか決まらないことがあるので、区別しない
    let is_exception = |e: ElemType| matches!(e.to_type(), Type::Exception(_));
    let ok = |f: ElemType, t: ElemType| f == t || t == ElemType::Object || (is_exception(f) && is_exception(t));
    match (from, to) {
        (Type::Predicate(a), Type::Predicate(b))
        | (Type::Consumer(a), Type::Consumer(b))
        | (Type::Supplier(a), Type::Supplier(b)) => ok(a, b),
        (Type::Comparator(a), Type::Comparator(b)) => ok(a, b) || a == ElemType::Object,
        (Type::BiConsumer(a, b), Type::BiConsumer(c, d)) => ok(a, c) && ok(b, d),
        (Type::Function(_, _), Type::Function(ElemType::Object, _) | Type::Function(_, ElemType::Object)) => true,
        (Type::BiFunction(a, b, r), Type::BiFunction(c, d, s)) => ok(a, c) && ok(b, d) && ok(r, s),
        _ => false,
    }
}

/// 抽象メソッドの戻り値と引数の型（ソースに書かれた形）
fn signature(interface: &str, args: &[TypeAnn]) -> Option<(TypeAnn, Vec<TypeAnn>)> {
    use TypeAnn::{Boolean, Double, Int, Long, Void};
    let (_, arity) = method_of(interface)?;
    let arg = |i: usize| args.get(i).cloned().unwrap_or(TypeAnn::Object);
    // `Int` などで始まる名前なら引数が、`ToInt` などを含む名前なら戻り値が基本型
    let primitive = |name: &str| {
        [("Int", Int), ("Long", Long), ("Double", Double), ("Boolean", Boolean)]
            .into_iter()
            .find(|(prefix, _)| name.starts_with(prefix))
            .map(|(_, ty)| ty)
    };
    let input = primitive(interface);
    let output = interface.find("To").and_then(|i| primitive(&interface[i + 2..]));
    let params = (0..arity).map(|i| input.clone().unwrap_or_else(|| arg(i)));
    let mut params: Vec<TypeAnn> = params.collect();
    let ret = match interface {
        "Runnable" => Void,
        "Comparator" => {
            params[1] = arg(0);
            Int
        }
        "BinaryOperator" => {
            params[1] = arg(0);
            arg(0)
        }
        "ObjIntConsumer" | "ObjLongConsumer" | "ObjDoubleConsumer" => {
            params[1] = primitive(&interface[3..]).unwrap_or(TypeAnn::Object);
            Void
        }
        _ if interface.ends_with("Consumer") => Void,
        _ if interface.ends_with("Predicate") => Boolean,
        _ => match (output, input) {
            (Some(ty), _) => ty,
            (None, Some(ty)) if interface.ends_with("Operator") || interface.ends_with("Supplier") => ty,
            (None, Some(_)) => arg(0),
            (None, None) if interface == "UnaryOperator" => arg(0),
            (None, None) => arg(arity),
        },
    };
    Some((ret, params))
}

/// `cls` か、その親クラスが、引数の数が同じメソッドを宣言しているか
fn declares(classes: &[ClassDecl], cls: &ClassDecl, name: &str, arity: usize) -> bool {
    let mut current = Some(cls);
    for _ in 0..64 {
        let Some(c) = current else { return false };
        if c.methods.iter().any(|m| m.name == name && m.params.len() == arity) {
            return true;
        }
        current = c.super_class.as_ref().and_then(|s| classes.iter().find(|o| &o.name == s));
    }
    false
}

/// 標準の関数型インターフェースを継承したインターフェース・抽象クラス・enum に、受け継いだ抽象メソッドを書き加える
pub fn inherit_methods(classes: &mut [ClassDecl]) {
    let names: Vec<String> = classes.iter().map(|c| c.name.clone()).collect();
    let inherits = |c: &ClassDecl| {
        c.is_interface || c.is_abstract || (c.is_enum && classes.iter().any(|o| o.super_class.as_ref() == Some(&c.name)))
    };
    let missing: Vec<Vec<bool>> = classes
        .iter()
        .map(|c| {
            let lacks = |p: &String| method_of(p).is_some_and(|(name, arity)| !declares(classes, c, name, arity));
            c.interfaces.iter().map(|p| inherits(c) && lacks(p)).collect()
        })
        .collect();
    for (cls, missing) in classes.iter_mut().zip(missing) {
        for (parent, _) in cls.interfaces.iter().zip(missing).filter(|(p, missing)| *missing && !names.contains(p)) {
            let Some((name, _)) = method_of(parent) else { continue };
            let args = cls.super_args.iter().find(|(n, _)| n == parent).map_or(&[][..], |(_, a)| a);
            let Some((ret, params)) = signature(parent, args) else { continue };
            let param = |(i, ty): (usize, TypeAnn)| Param {
                name: format!("arg{i}"),
                ty: TypeRef::scalar(ty),
                is_varargs: false,
                is_final: false,
                has_wildcard: false,
                type_name: String::new(),
                span: cls.span,
            };
            cls.methods.push(MethodDecl {
                name: name.to_string(),
                type_params: Vec::new(),
                params: params.into_iter().enumerate().map(param).collect(),
                return_type: TypeRef::scalar(ret),
                throws: if parent == "Callable" { vec!["Exception".to_string()] } else { Vec::new() },
                body: Vec::new(),
                access: Access::Public,
                is_static: false,
                is_override: false,
                is_final: false,
                is_abstract: true,
                enclosing_class: None,
                span: cls.span,
            });
        }
    }
}
