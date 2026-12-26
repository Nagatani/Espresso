//! 使う機会の少ない標準ライブラリのメソッド。ほかのメソッドに置き換えるか、VM の関数を呼ぶ。

use super::*;

fn native(name: &str, args: Vec<TypedExpr>, ty: Type, line: u32) -> TypedExpr {
    TypedExpr { kind: TypedExprKind::CallNative { name: name.to_string(), args }, ty, line }
}

/// `クラス名.メソッド(引数)`
fn static_call(class: &str, name: &str, args: Vec<Expr>, span: Span) -> Expr {
    let target = Some(Box::new(Expr { kind: ExprKind::Ident(class.to_string()), span }));
    Expr { kind: ExprKind::MethodCall { target, name: name.to_string(), args }, span }
}

/// `Thread.currentThread()`
fn is_current_thread(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::MethodCall { target: Some(t), name, args }
        if name == "currentThread" && args.is_empty() && matches!(&t.kind, ExprKind::Ident(q) if q == "Thread"))
}

impl Analyzer {
    pub(super) fn analyze_library_static(
        &mut self,
        class: &str,
        name: &str,
        args: &[Expr],
        expected: Option<Type>,
        span: Span,
    ) -> Option<TypedExpr> {
        let line = span.line;
        match (class, name, args) {
            ("Arrays", "parallelSort", _) => {
                Some(self.analyze_expr(&static_call(class, "sort", args.to_vec(), span)))
            }
            ("Arrays", "stream", [_, _, _]) => {
                let part = static_call(class, "copyOfRange", args.to_vec(), span);
                Some(self.analyze_expr(&static_call(class, name, vec![part], span)))
            }
            ("Arrays", "sort", [array, from, to, order @ ..]) if order.len() <= 1 => {
                let array = self.analyze_expr(array);
                let Type::Array(elem, 1) = array.ty else {
                    self.error("Arrays.sort の最初の引数は 1次元配列である必要があります", span);
                    return Some(error_typed_expr(line));
                };
                let mut typed = vec![array];
                for bound in [from, to] {
                    let value = self.analyze_expr(bound);
                    typed.push(self.coerce_to_primitive(value, Type::Int, bound.span, "Arrays.sort の範囲"));
                }
                for order in order {
                    typed.push(self.analyze_expr_with_expected(order, Some(Type::Comparator(elem))));
                }
                Some(native("Arrays::sortRange", typed, Type::Void, line))
            }
            ("Arrays", "deepEquals", [a, b]) => {
                let typed = vec![self.analyze_expr(a), self.analyze_expr(b)];
                Some(native("Arrays::deepEquals", typed, Type::Boolean, line))
            }
            ("Arrays", "parallelPrefix", [array, op]) => {
                let array = self.analyze_expr(array);
                let Type::Array(elem, 1) = array.ty else {
                    self.error("Arrays.parallelPrefix の最初の引数は 1次元配列である必要があります", span);
                    return Some(error_typed_expr(line));
                };
                let op = self.analyze_expr_with_expected(op, Some(Type::BiFunction(elem, elem, elem)));
                Some(native("Arrays::parallelPrefix", vec![array, op], Type::Void, line))
            }
            ("Comparator", "nullsFirst" | "nullsLast", [order]) => {
                let expected = match expected {
                    Some(Type::Comparator(e)) => Type::Comparator(e),
                    _ => Type::Comparator(ElemType::Object),
                };
                let order = self.analyze_expr_with_expected(order, Some(expected));
                let ty = if matches!(order.ty, Type::Comparator(_)) { order.ty } else { expected };
                Some(native(&format!("Comparator::{name}"), vec![order], ty, line))
            }
            ("BinaryOperator", "maxBy" | "minBy", [order]) => {
                let elem = match expected {
                    Some(Type::BiFunction(e, ..)) => e,
                    _ => ElemType::Object,
                };
                let order = self.analyze_expr_with_expected(order, Some(Type::Comparator(elem)));
                let elem = match (elem, order.ty) {
                    (ElemType::Object, Type::Comparator(e)) => e,
                    _ => elem,
                };
                let ty = expected.unwrap_or(Type::BiFunction(elem, elem, elem));
                Some(native(&format!("BinaryOperator::{name}"), vec![order], ty, line))
            }
            ("Predicate", "isEqual", [value]) => {
                let param = "__other".to_string();
                let other = Expr { kind: ExprKind::Ident(param.clone()), span };
                let body = static_call("Objects", "equals", vec![value.clone(), other], span);
                let expected = expected.unwrap_or(Type::Predicate(ElemType::Object));
                Some(self.analyze_lambda(&[param], &[], &LambdaBody::Expr(Box::new(body)), Some(expected), span))
            }
            ("String", "copyValueOf", [_] | [_, _, _]) => {
                let kind = ExprKind::NewObject { class_name: "String".to_string(), args: args.to_vec(), type_args: Vec::new() };
                Some(self.analyze_expr(&Expr { kind, span }))
            }
            ("Math", "ceilDiv" | "ceilMod", [_, _]) => {
                let mut typed: Vec<TypedExpr> = args.iter().map(|a| self.analyze_expr(a)).collect();
                // ceilMod(long, int) だけは int を返す
                let is_long = |a: &TypedExpr| a.ty == Type::Long;
                let wide = is_long(&typed[1]) || (name == "ceilDiv" && is_long(&typed[0]));
                for (value, arg) in typed.iter_mut().zip(args) {
                    let given = std::mem::replace(value, error_typed_expr(line));
                    *value = self.coerce_to_primitive(given, Type::Long, arg.span, &format!("Math.{name} の引数"));
                }
                let (suffix, ty) = if wide { ("Long", Type::Long) } else { ("", Type::Int) };
                Some(native(&format!("Math::{name}{suffix}"), typed, ty, line))
            }
            ("Thread", "sleep", [millis]) => {
                self.check_thrown_exception("InterruptedException", span);
                let value = self.analyze_expr(millis);
                let value = self.coerce_to_primitive(value, Type::Long, millis.span, "Thread.sleep の引数");
                Some(native("Thread::sleep", vec![value], Type::Void, line))
            }
            _ => self.analyze_more_static(class, name, args, span),
        }
    }

    /// 引数を1つずつ `params` の型に変えて、VM の関数を呼ぶ
    fn native_with(&mut self, name: String, mut typed: Vec<TypedExpr>, args: &[Expr], params: &[Type], ty: Type, span: Span) -> TypedExpr {
        for (arg, &param) in args.iter().zip(params) {
            let value = self.analyze_expr(arg);
            typed.push(self.coerce_to_primitive(value, param, arg.span, &format!("{} の引数", name.replace("::", "."))));
        }
        native(&name, typed, ty, span.line)
    }

    fn analyze_more_static(&mut self, class: &str, name: &str, args: &[Expr], span: Span) -> Option<TypedExpr> {
        let of = Type::Builtin;
        let full = format!("{class}::{name}");
        let (params, ty): (&[Type], Type) = match (class, name, args) {
            ("LocalDate" | "LocalTime" | "LocalDateTime", "ofInstant", [instant, zone]) => {
                let method = |target: Expr, name: &str, args: Vec<Expr>| Expr {
                    kind: ExprKind::MethodCall { target: Some(Box::new(target)), name: name.to_string(), args },
                    span,
                };
                let zoned = method(instant.clone(), "atZone", vec![zone.clone()]);
                return Some(self.analyze_expr(&method(zoned, &format!("to{class}"), Vec::new())));
            }
            ("LocalDate" | "LocalTime" | "LocalDateTime" | "DayOfWeek" | "Month" | "YearMonth", "from", [temporal]) => {
                return self.analyze_temporal_from(class, temporal, span);
            }
            ("LocalDate", "ofYearDay", [_, _]) => (&[Type::Int, Type::Int], of(BuiltinClass::LocalDate)),
            ("Duration", "parse", [_]) => (&[Type::String], of(BuiltinClass::Duration)),
            ("Period", "parse", [_]) => (&[Type::String], of(BuiltinClass::Period)),
            ("Character", "isSpaceChar" | "isIdeographic" | "isISOControl" | "isTitleCase" | "isDefined", [_]) => (&[Type::Int], Type::Boolean),
            ("Character", "getType", [_]) => (&[Type::Int], Type::Int),
            ("Math", "sinh" | "cosh" | "tanh" | "log1p" | "expm1", [_]) => {
                return Some(self.native_with(format!("Math::{name}"), Vec::new(), args, &[Type::Double], Type::Double, span));
            }
            _ => return None,
        };
        Some(self.native_with(full, Vec::new(), args, params, ty, span))
    }

    /// `LocalDate.from(dateTime)` や `YearMonth.from(date)`
    fn analyze_temporal_from(&mut self, class: &str, temporal: &Expr, span: Span) -> Option<TypedExpr> {
        let value = self.analyze_expr(temporal);
        let Type::Builtin(given) = value.ty else { return (value.ty == Type::Error).then_some(value) };
        if given.display_name() == class {
            return Some(value);
        }
        let has_time = matches!(given, BuiltinClass::LocalDateTime | BuiltinClass::ZonedDateTime);
        let has_date = has_time || given == BuiltinClass::LocalDate;
        let (method, ty) = match class {
            "LocalDate" if has_time => ("toLocalDate", BuiltinClass::LocalDate),
            "LocalTime" if has_time => ("toLocalTime", BuiltinClass::LocalTime),
            "LocalDateTime" if given == BuiltinClass::ZonedDateTime => ("toLocalDateTime", BuiltinClass::LocalDateTime),
            "DayOfWeek" if has_date => ("getDayOfWeek", BuiltinClass::DayOfWeek),
            "Month" if has_date || given == BuiltinClass::YearMonth => ("getMonth", BuiltinClass::Month),
            "YearMonth" if has_date => {
                return Some(native("YearMonth::from", vec![value], Type::Builtin(BuiltinClass::YearMonth), span.line));
            }
            _ => {
                self.error(format!("{} から {class} は取り出せません", given.display_name()), span);
                return Some(error_typed_expr(span.line));
            }
        };
        Some(native(&format!("{}::{method}", given.display_name()), vec![value], Type::Builtin(ty), span.line))
    }

    /// `get(ChronoField.YEAR)`・`with(ChronoField.YEAR, 2000)`・`isSupported(ChronoField.YEAR)`
    fn analyze_chrono_field(&mut self, receiver: &TypedExpr, name: &str, args: &[Expr], span: Span) -> Option<TypedExpr> {
        let line = span.line;
        let ty = match (name, args.len()) {
            ("get", 1) => Type::Int,
            ("getLong", 1) => Type::Long,
            ("isSupported", 1) => Type::Boolean,
            ("with", 2) => receiver.ty,
            _ => return None,
        };
        let field = self.analyze_expr(&args[0]);
        if name == "isSupported" && field.ty == Type::Builtin(BuiltinClass::ChronoUnit) {
            return Some(native("ChronoUnit::isSupported", vec![receiver.clone(), field], ty, line));
        }
        let Type::Class(cid) = field.ty else { return (field.ty == Type::Error).then_some(field) };
        if self.classes[cid as usize].name != "ChronoField" {
            return None;
        }
        let part = |method: &str| Expr {
            kind: ExprKind::MethodCall { target: Some(Box::new(args[0].clone())), name: method.to_string(), args: Vec::new() },
            span,
        };
        let constant = self.analyze_expr(&part("name"));
        let label = self.analyze_expr(&part("toString"));
        let typed = vec![receiver.clone(), constant, label];
        Some(self.native_with(format!("ChronoField::{name}"), typed, &args[1..], &[Type::Long], ty, span))
    }

    fn analyze_more_instance(&mut self, receiver: &TypedExpr, name: &str, args: &[Expr], span: Span) -> Option<TypedExpr> {
        let of = Type::Builtin;
        let line = span.line;
        let bc = match receiver.ty {
            Type::Builtin(bc) => bc,
            Type::String => {
                let (params, ty): (&[Type], Type) = match (name, args.len()) {
                    ("codePoints", 0) => (&[], Type::Stream(ElemType::Int)),
                    ("describeConstable", 0) => {
                        return Some(TypedExpr {
                            kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::OptOf, args: vec![receiver.clone()] },
                            ty: Type::Optional(ElemType::String),
                            line,
                        });
                    }
                    ("getChars", 4) => (&[Type::Int, Type::Int, Type::Array(ElemType::Char, 1), Type::Int], Type::Void),
                    _ => return None,
                };
                return Some(self.native_with(format!("String::{name}"), vec![receiver.clone()], args, params, ty, span));
            }
            Type::List(elem) => {
                return match (name, args.len()) {
                    ("trimToSize", 0) => Some(native("List::trimToSize", vec![receiver.clone()], Type::Void, line)),
                    ("ensureCapacity", 1) => {
                        let size = self.analyze_expr(&args[0]);
                        self.coerce_to_primitive(size, Type::Int, args[0].span, "ensureCapacity の引数");
                        Some(native("List::trimToSize", vec![receiver.clone()], Type::Void, line))
                    }
                    ("clone", 0) => Some(TypedExpr {
                        kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::ListCopy, args: vec![receiver.clone()] },
                        ty: Type::List(elem),
                        line,
                    }),
                    _ => None,
                };
            }
            _ => return None,
        };
        if matches!(
            bc,
            BuiltinClass::LocalDate | BuiltinClass::LocalTime | BuiltinClass::LocalDateTime | BuiltinClass::ZonedDateTime
                | BuiltinClass::YearMonth
        ) {
            // `with` を使えるのは、時差を計算し直さなくてよいものだけ
            if !(bc == BuiltinClass::ZonedDateTime && name == "with") {
                if let Some(call) = self.analyze_chrono_field(receiver, name, args, span) {
                    return Some(call);
                }
            }
        }
        let unit = of(BuiltinClass::ChronoUnit);
        let (params, ty): (&[Type], Type) = match (bc, name, args.len()) {
            (BuiltinClass::LocalDate, "datesUntil", 1 | 2) => {
                (&[of(BuiltinClass::LocalDate), of(BuiltinClass::Period)], Type::Stream(ElemType::Builtin(bc)))
            }
            (BuiltinClass::LocalDate | BuiltinClass::LocalDateTime, "withDayOfYear", 1) => (&[Type::Int], of(bc)),
            (BuiltinClass::Duration, "dividedBy", 1) => {
                let value = self.analyze_expr(&args[0]);
                if value.ty == of(BuiltinClass::Duration) {
                    return Some(native("Duration::dividedBy", vec![receiver.clone(), value], Type::Long, line));
                }
                (&[Type::Long], of(bc))
            }
            (BuiltinClass::Month, "maxLength" | "minLength", 0) => (&[], Type::Int),
            (BuiltinClass::Month, "firstMonthOfQuarter", 0) => (&[], of(bc)),
            (BuiltinClass::YearMonth, "getMonth", 0) => (&[], of(BuiltinClass::Month)),
            (BuiltinClass::YearMonth, "isLeapYear", 0) => (&[], Type::Boolean),
            (BuiltinClass::YearMonth, "lengthOfYear", 0) => (&[], Type::Int),
            (BuiltinClass::YearMonth, "isValidDay", 1) => (&[Type::Int], Type::Boolean),
            (BuiltinClass::YearMonth, "isBefore" | "isAfter", 1) => (&[of(BuiltinClass::YearMonth)], Type::Boolean),
            (BuiltinClass::YearMonth, "compareTo", 1) => (&[of(BuiltinClass::YearMonth)], Type::Int),
            (BuiltinClass::YearMonth, "withMonth" | "withYear", 1) => (&[Type::Int], of(bc)),
            (BuiltinClass::YearMonth, "plusYears" | "minusYears", 1) => (&[Type::Long], of(bc)),
            (BuiltinClass::YearMonth, "plus" | "minus", 2) => (&[Type::Long, unit], of(bc)),
            (BuiltinClass::YearMonth, "format", 1) => (&[of(BuiltinClass::DateTimeFormatter)], Type::String),
            (BuiltinClass::YearMonth, "until", 2) => {
                let end = self.analyze_expr(&args[0]);
                let end = self.coerce_for_assignment(end, of(bc), args[0].span, "YearMonth.until の引数");
                let by = self.analyze_expr(&args[1]);
                let by = self.coerce_for_assignment(by, unit, args[1].span, "YearMonth.until の引数");
                return Some(native("ChronoUnit::between", vec![by, receiver.clone(), end], Type::Long, line));
            }
            (BuiltinClass::Year, "atDay", 1) => (&[Type::Int], of(BuiltinClass::LocalDate)),
            (BuiltinClass::Year, "atMonth", 1) => {
                let month = self.analyze_expr(&args[0]);
                return Some(native("Year::atMonth", vec![receiver.clone(), month], of(BuiltinClass::YearMonth), line));
            }
            (BuiltinClass::BigInteger | BuiltinClass::BigDecimal, "intValueExact", 0) => (&[], Type::Int),
            (BuiltinClass::BigInteger | BuiltinClass::BigDecimal, "longValueExact", 0) => (&[], Type::Long),
            (BuiltinClass::BigDecimal, "divideToIntegralValue", 1) => (&[of(BuiltinClass::BigDecimal)], of(bc)),
            (BuiltinClass::BigDecimal, "sqrt", 1) => {
                let context = self.analyze_expr(&args[0]);
                return Some(native("BigDecimal::sqrt", vec![receiver.clone(), context], of(bc), line));
            }
            (BuiltinClass::Random, "nextBytes", 1) => {
                let bytes = self.analyze_expr(&args[0]);
                return Some(native("Random::nextBytes", vec![receiver.clone(), bytes], Type::Void, line));
            }
            (BuiltinClass::Scanner, "findInLine", 1) => {
                let pattern = self.analyze_expr(&args[0]);
                return Some(native("Scanner::findInLine", vec![receiver.clone(), pattern], Type::String, line));
            }
            (BuiltinClass::Scanner, "match", 0) => (&[], of(BuiltinClass::Matcher)),
            _ => return None,
        };
        Some(self.native_with(format!("{}::{name}", bc.display_name()), vec![receiver.clone()], args, params, ty, span))
    }

    /// `Thread.currentThread()` のメソッド
    pub(super) fn analyze_current_thread(&self, target: &Expr, name: &str, args: &[Expr], line: u32) -> Option<TypedExpr> {
        if !is_current_thread(target) || !args.is_empty() || self.class_name_to_id.contains_key("Thread") {
            return None;
        }
        match name {
            "getName" => Some(TypedExpr { kind: TypedExprKind::StringLit("main".to_string()), ty: Type::String, line }),
            // 割り込みを受け取る処理がないので、何もしない
            "interrupt" => {
                let zero = TypedExpr { kind: TypedExprKind::LongLit(0), ty: Type::Long, line };
                Some(native("Thread::sleep", vec![zero], Type::Void, line))
            }
            _ => None,
        }
    }

    pub(super) fn analyze_library_instance(
        &mut self,
        receiver: &TypedExpr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<TypedExpr> {
        let line = span.line;
        let as_text = |e: TypedExpr| TypedExpr { kind: TypedExprKind::ToString(Box::new(e)), ty: Type::String, line };
        match (receiver.ty, name, args) {
            (Type::List(_) | Type::Set(_) | Type::Collection(_), "parallelStream", []) => {
                self.analyze_stream_source(receiver, span)
            }
            // 順番に処理しても、結果は同じ
            (Type::Stream(_), "parallel" | "sequential" | "unordered", []) => Some(receiver.clone()),
            (Type::Optional(elem), "or", [supplier]) => {
                let supplier = self.analyze_expr_with_expected(supplier, Some(Type::Supplier(ElemType::Object)));
                Some(native("Optional::or", vec![receiver.clone(), supplier], Type::Optional(elem), line))
            }
            (Type::Class(cid), "getDeclaringClass", []) if self.classes[cid as usize].is_enum => {
                Some(self.class_object(self.classes[cid as usize].jvm_name.clone(), line))
            }
            (Type::Builtin(BuiltinClass::Class), "getSuperclass", []) => {
                let ty = Type::Builtin(BuiltinClass::Class);
                Some(native("Class::getSuperclass", vec![receiver.clone()], ty, line))
            }
            (Type::String, "subSequence", [_, _]) => {
                let typed = args.iter().map(|a| self.analyze_expr(a)).collect();
                Some(self.analyze_string_method(receiver.clone(), "substring", typed, args, span))
            }
            (Type::String, "contentEquals", [other]) => {
                let other = self.analyze_expr(other);
                Some(native("String::contentEquals", vec![receiver.clone(), if other.ty == Type::StringBuilder { as_text(other) } else { other }], Type::Boolean, line))
            }
            (Type::String, "translateEscapes", []) => {
                Some(native("String::translateEscapes", vec![receiver.clone()], Type::String, line))
            }
            (Type::String, "transform", [f]) => {
                let expected = Type::Function(ElemType::String, ElemType::Object);
                let function = self.analyze_expr_with_expected(f, Some(expected));
                self.try_analyze_functional_call(&function, "apply", &[receiver.clone()], args, span)
            }
            (Type::StringBuilder, "chars", []) => {
                Some(self.analyze_string_method(as_text(receiver.clone()), "chars", Vec::new(), args, span))
            }
            (Type::StringBuilder, "codePoints" | "getChars", _) => {
                self.analyze_more_instance(&as_text(receiver.clone()), name, args, span)
            }
            _ => self.analyze_more_instance(receiver, name, args, span),
        }
    }

    fn analyze_stream_source(&mut self, receiver: &TypedExpr, span: Span) -> Option<TypedExpr> {
        let (Type::List(elem) | Type::Set(elem) | Type::Collection(elem)) = receiver.ty else { return None };
        Some(TypedExpr {
            kind: TypedExprKind::CallBuiltin { builtin: BuiltinId::StreamFromCollection, args: vec![receiver.clone()] },
            ty: Type::Stream(elem),
            line: span.line,
        })
    }

    /// 例外の `addSuppressed`・`getSuppressed`・`initCause`
    pub(super) fn analyze_throwable_state(
        &mut self,
        receiver: &TypedExpr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<TypedExpr> {
        let is_throwable = match receiver.ty {
            Type::Exception(_) => true,
            Type::Class(cid) => {
                self.exception_root(cid).is_some() && !self.classes[cid as usize].methods.contains_key(name)
            }
            _ => false,
        };
        if !is_throwable {
            return None;
        }
        let elem = ElemType::from_type(Type::THROWABLE).unwrap_or(ElemType::Object);
        let ty = match (name, args.len()) {
            ("addSuppressed", 1) => Type::Void,
            ("getSuppressed", 0) => Type::Array(elem, 1),
            ("initCause", 1) => Type::THROWABLE,
            _ => return None,
        };
        let mut typed = vec![receiver.clone()];
        for arg in args {
            let value = self.analyze_expr(arg);
            typed.push(self.coerce_for_assignment(value, Type::THROWABLE, arg.span, &format!("{name} の引数")));
        }
        Some(native(&format!("Exception::{name}"), typed, ty, span.line))
    }
}

/// `Character.getType` が返す種類の定数
pub(super) fn character_type(name: &str) -> Option<i32> {
    const NAMES: [&str; 31] = [
        "UNASSIGNED", "UPPERCASE_LETTER", "LOWERCASE_LETTER", "TITLECASE_LETTER", "MODIFIER_LETTER", "OTHER_LETTER",
        "NON_SPACING_MARK", "ENCLOSING_MARK", "COMBINING_SPACING_MARK", "DECIMAL_DIGIT_NUMBER", "LETTER_NUMBER",
        "OTHER_NUMBER", "SPACE_SEPARATOR", "LINE_SEPARATOR", "PARAGRAPH_SEPARATOR", "CONTROL", "FORMAT", "",
        "PRIVATE_USE", "SURROGATE", "DASH_PUNCTUATION", "START_PUNCTUATION", "END_PUNCTUATION", "CONNECTOR_PUNCTUATION",
        "OTHER_PUNCTUATION", "MATH_SYMBOL", "CURRENCY_SYMBOL", "MODIFIER_SYMBOL", "OTHER_SYMBOL",
        "INITIAL_QUOTE_PUNCTUATION", "FINAL_QUOTE_PUNCTUATION",
    ];
    NAMES.iter().position(|n| *n == name).map(|i| i as i32)
}
