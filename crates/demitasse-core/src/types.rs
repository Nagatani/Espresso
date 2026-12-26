use std::cell::RefCell;
use crate::exceptions::{index_of, is_subtype, BUILTIN_EXCEPTIONS};
use std::fmt;

thread_local! {
    /// 入れ子になった型引数（`List<int[]>` の `int[]` など）の表
    static NESTED: RefCell<Vec<Type>> = const { RefCell::new(Vec::new()) };
    /// エラー文に使うクラス名
    static CLASS_NAMES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// 1つのコンパイルを始めるときに、表を空にする
pub fn reset_tables() {
    NESTED.with_borrow_mut(Vec::clear);
    CLASS_NAMES.with_borrow_mut(Vec::clear);
}

/// 次のクラス番号の表示名を登録する
pub fn push_class_name(name: String) {
    CLASS_NAMES.with_borrow_mut(|names| names.push(name));
}

/// `ElemType` にそのままでは入らない型。型を `Copy` に保つため、表の番号で持つ
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NestedType(u32);

impl NestedType {
    fn of(ty: Type) -> Self {
        NESTED.with_borrow_mut(|table| {
            let i = table.iter().position(|&t| t == ty).unwrap_or_else(|| {
                table.push(ty);
                table.len() - 1
            });
            Self(i as u32)
        })
    }

    fn get(self) -> Type {
        NESTED.with_borrow(|table| table.get(self.0 as usize).copied().unwrap_or(Type::Object))
    }
}

/// 標準ライブラリの組み込み参照型クラス
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinClass {
    Random,
    Uuid,
    StringJoiner,
    BigDecimal,
    BigInteger,
    RoundingMode,
    LocalDate,
    LocalTime,
    LocalDateTime,
    Instant,
    Duration,
    Period,
    DateTimeFormatter,
    DayOfWeek,
    Month,
    ChronoUnit,
    TextStyle,
    FormatStyle,
    Locale,
    Pattern,
    Matcher,
    Scanner,
    Base64Encoder,
    Base64Decoder,
    HexFormat,
    BitSet,
    IntSummaryStatistics,
    LongSummaryStatistics,
    DoubleSummaryStatistics,
    OptionalInt,
    OptionalLong,
    OptionalDouble,
    Class,
    StringReader,
    InputStreamReader,
    Reader,
    InputStream,
    Writer,
    OutputStream,
    BufferedWriter,
    OutputStreamWriter,
    PrintStream,
    BufferedOutputStream,
    StringWriter,
    PrintWriter,
    BufferedReader,
    ByteArrayInputStream,
    ByteArrayOutputStream,
    Charset,
    DecimalFormat,
    NumberFormat,
    Year,
    YearMonth,
    MonthDay,
    ZoneId,
    ZoneOffset,
    ZonedDateTime,
    MapEntry,
    Iterator,
    PriorityQueue,
    StringTokenizer,
}

impl BuiltinClass {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Random" => Some(Self::Random),
            "UUID" => Some(Self::Uuid),
            "StringJoiner" => Some(Self::StringJoiner),
            "BigDecimal" => Some(Self::BigDecimal),
            "BigInteger" => Some(Self::BigInteger),
            "RoundingMode" => Some(Self::RoundingMode),
            "LocalDate" => Some(Self::LocalDate),
            "LocalTime" => Some(Self::LocalTime),
            "LocalDateTime" => Some(Self::LocalDateTime),
            "Instant" => Some(Self::Instant),
            "Duration" => Some(Self::Duration),
            "Period" => Some(Self::Period),
            "DateTimeFormatter" => Some(Self::DateTimeFormatter),
            "DayOfWeek" => Some(Self::DayOfWeek),
            "Month" => Some(Self::Month),
            "ChronoUnit" => Some(Self::ChronoUnit),
            "TextStyle" => Some(Self::TextStyle),
            "FormatStyle" => Some(Self::FormatStyle),
            "Locale" => Some(Self::Locale),
            "Pattern" => Some(Self::Pattern),
            "Matcher" | "MatchResult" => Some(Self::Matcher),
            "Scanner" => Some(Self::Scanner),
            "Base64.Encoder" => Some(Self::Base64Encoder),
            "Base64.Decoder" => Some(Self::Base64Decoder),
            "HexFormat" => Some(Self::HexFormat),
            "BitSet" => Some(Self::BitSet),
            "IntSummaryStatistics" => Some(Self::IntSummaryStatistics),
            "LongSummaryStatistics" => Some(Self::LongSummaryStatistics),
            "DoubleSummaryStatistics" => Some(Self::DoubleSummaryStatistics),
            "OptionalInt" => Some(Self::OptionalInt),
            "OptionalLong" => Some(Self::OptionalLong),
            "Class" => Some(Self::Class),
            "OptionalDouble" => Some(Self::OptionalDouble),
            "StringReader" => Some(Self::StringReader),
            "InputStreamReader" => Some(Self::InputStreamReader),
            "Reader" => Some(Self::Reader),
            "InputStream" => Some(Self::InputStream),
            "Writer" => Some(Self::Writer),
            "OutputStream" => Some(Self::OutputStream),
            "BufferedWriter" => Some(Self::BufferedWriter),
            "OutputStreamWriter" => Some(Self::OutputStreamWriter),
            "PrintStream" => Some(Self::PrintStream),
            "BufferedOutputStream" => Some(Self::BufferedOutputStream),
            "StringWriter" => Some(Self::StringWriter),
            "PrintWriter" => Some(Self::PrintWriter),
            "BufferedReader" => Some(Self::BufferedReader),
            "ByteArrayInputStream" => Some(Self::ByteArrayInputStream),
            "ByteArrayOutputStream" => Some(Self::ByteArrayOutputStream),
            "Charset" => Some(Self::Charset),
            "DecimalFormat" => Some(Self::DecimalFormat),
            "NumberFormat" => Some(Self::NumberFormat),
            "Year" => Some(Self::Year),
            "YearMonth" => Some(Self::YearMonth),
            "MonthDay" => Some(Self::MonthDay),
            "ZoneId" => Some(Self::ZoneId),
            "ZoneOffset" => Some(Self::ZoneOffset),
            "ZonedDateTime" => Some(Self::ZonedDateTime),
            "Map.Entry" => Some(Self::MapEntry),
            "Iterator" | "ListIterator" => Some(Self::Iterator),
            "PriorityQueue" => Some(Self::PriorityQueue),
            "StringTokenizer" => Some(Self::StringTokenizer),
            _ => None,
        }
    }

    /// 標準ライブラリの中での親クラス。Demitasse が扱うものだけ
    pub fn parent(self) -> Option<Self> {
        Some(match self {
            Self::StringReader | Self::InputStreamReader | Self::BufferedReader => Self::Reader,
            Self::StringWriter | Self::PrintWriter | Self::BufferedWriter | Self::OutputStreamWriter => Self::Writer,
            Self::ByteArrayInputStream => Self::InputStream,
            Self::ByteArrayOutputStream | Self::PrintStream | Self::BufferedOutputStream => Self::OutputStream,
            Self::ZoneOffset => Self::ZoneId,
            Self::DecimalFormat => Self::NumberFormat,
            _ => return None,
        })
    }

    pub fn display_name(self) -> &'static str {
        match self {
            Self::Random => "Random",
            Self::Uuid => "UUID",
            Self::StringJoiner => "StringJoiner",
            Self::BigDecimal => "BigDecimal",
            Self::BigInteger => "BigInteger",
            Self::RoundingMode => "RoundingMode",
            Self::LocalDate => "LocalDate",
            Self::LocalTime => "LocalTime",
            Self::LocalDateTime => "LocalDateTime",
            Self::Instant => "Instant",
            Self::Duration => "Duration",
            Self::Period => "Period",
            Self::DateTimeFormatter => "DateTimeFormatter",
            Self::DayOfWeek => "DayOfWeek",
            Self::Month => "Month",
            Self::ChronoUnit => "ChronoUnit",
            Self::TextStyle => "TextStyle",
            Self::FormatStyle => "FormatStyle",
            Self::Locale => "Locale",
            Self::Pattern => "Pattern",
            Self::Matcher => "Matcher",
            Self::Scanner => "Scanner",
            Self::Base64Encoder => "Base64.Encoder",
            Self::Base64Decoder => "Base64.Decoder",
            Self::HexFormat => "HexFormat",
            Self::BitSet => "BitSet",
            Self::IntSummaryStatistics => "IntSummaryStatistics",
            Self::LongSummaryStatistics => "LongSummaryStatistics",
            Self::DoubleSummaryStatistics => "DoubleSummaryStatistics",
            Self::OptionalInt => "OptionalInt",
            Self::OptionalLong => "OptionalLong",
            Self::Class => "Class",
            Self::OptionalDouble => "OptionalDouble",
            Self::StringReader => "StringReader",
            Self::InputStreamReader => "InputStreamReader",
            Self::Reader => "Reader",
            Self::InputStream => "InputStream",
            Self::Writer => "Writer",
            Self::OutputStream => "OutputStream",
            Self::BufferedWriter => "BufferedWriter",
            Self::OutputStreamWriter => "OutputStreamWriter",
            Self::PrintStream => "PrintStream",
            Self::BufferedOutputStream => "BufferedOutputStream",
            Self::StringWriter => "StringWriter",
            Self::PrintWriter => "PrintWriter",
            Self::BufferedReader => "BufferedReader",
            Self::ByteArrayInputStream => "ByteArrayInputStream",
            Self::ByteArrayOutputStream => "ByteArrayOutputStream",
            Self::Charset => "Charset",
            Self::DecimalFormat => "DecimalFormat",
            Self::NumberFormat => "NumberFormat",
            Self::Year => "Year",
            Self::YearMonth => "YearMonth",
            Self::MonthDay => "MonthDay",
            Self::ZoneId => "ZoneId",
            Self::ZoneOffset => "ZoneOffset",
            Self::ZonedDateTime => "ZonedDateTime",
            Self::MapEntry => "Map.Entry",
            Self::Iterator => "Iterator",
            Self::PriorityQueue => "PriorityQueue",
            Self::StringTokenizer => "StringTokenizer",
        }
    }
}

/// 関数型インターフェースの型引数に使える基本要素型（Copy 保持用）
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SimpleElemType {
    Int,
    Long,
    Float,
    Double,
    Char,
    Boolean,
    String,
    Class(u16),
    Builtin(BuiltinClass),
    Object,
    Nested(NestedType),
}

impl SimpleElemType {
    pub fn to_elem(self) -> ElemType {
        match self {
            SimpleElemType::Int => ElemType::Int,
            SimpleElemType::Long => ElemType::Long,
            SimpleElemType::Float => ElemType::Float,
            SimpleElemType::Double => ElemType::Double,
            SimpleElemType::Char => ElemType::Char,
            SimpleElemType::Boolean => ElemType::Boolean,
            SimpleElemType::String => ElemType::String,
            SimpleElemType::Class(id) => ElemType::Class(id),
            SimpleElemType::Builtin(b) => ElemType::Builtin(b),
            SimpleElemType::Object => ElemType::Object,
            SimpleElemType::Nested(n) => ElemType::from_type(n.get()).unwrap_or(ElemType::Object),
        }
    }

    pub fn boxed_display_name(self) -> String {
        self.to_elem().boxed_display_name()
    }
}

/// 配列・リストの基本要素型
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ElemType {
    Int,
    Long,
    Float,
    Double,
    Char,
    Boolean,
    String,
    Class(u16),
    Builtin(BuiltinClass),
    Object,
    Runnable,
    Supplier(SimpleElemType),
    Predicate(SimpleElemType),
    Consumer(SimpleElemType),
    Function(SimpleElemType, SimpleElemType),
    Comparator(SimpleElemType),
    List(SimpleElemType),
    Set(SimpleElemType),
    Map(SimpleElemType, SimpleElemType),
    MapEntry(SimpleElemType, SimpleElemType),
    /// 配列や Optional など、上のどれにも当たらない型
    Nested(NestedType),
}

impl ElemType {
    /// 要素型にできない型（void など）なら None
    pub fn from_type(ty: Type) -> Option<Self> {
        Some(match ty {
            Type::Int => Self::Int,
            Type::Long => Self::Long,
            Type::Float => Self::Float,
            Type::Double => Self::Double,
            Type::Char => Self::Char,
            Type::Boolean => Self::Boolean,
            Type::String => Self::String,
            Type::Class(cid) => Self::Class(cid),
            Type::Builtin(bc) => Self::Builtin(bc),
            Type::Runnable => Self::Runnable,
            Type::Supplier(r) => Self::Supplier(r.to_simple()),
            Type::Predicate(a) => Self::Predicate(a.to_simple()),
            Type::Consumer(a) => Self::Consumer(a.to_simple()),
            Type::Function(a, r) => Self::Function(a.to_simple(), r.to_simple()),
            Type::Comparator(a) => Self::Comparator(a.to_simple()),
            Type::List(e) => Self::List(e.to_simple()),
            Type::Set(e) => Self::Set(e.to_simple()),
            Type::Map(k, v) => Self::Map(k.to_simple(), v.to_simple()),
            Type::MapEntry(k, v) => Self::MapEntry(k, v),
            Type::Object | Type::Any => Self::Object,
            Type::Array(_, _)
            | Type::Collection(_)
            | Type::Optional(_)
            | Type::Stream(_)
            | Type::StringBuilder
            | Type::BiFunction(_, _, _)
            | Type::BiConsumer(_, _)
            | Type::Exception(_) => Self::Nested(NestedType::of(ty)),
            Type::Void | Type::Null | Type::Error => return None,
        })
    }

    pub fn to_simple(self) -> SimpleElemType {
        match self {
            ElemType::Int => SimpleElemType::Int,
            ElemType::Long => SimpleElemType::Long,
            ElemType::Float => SimpleElemType::Float,
            ElemType::Double => SimpleElemType::Double,
            ElemType::Char => SimpleElemType::Char,
            ElemType::Boolean => SimpleElemType::Boolean,
            ElemType::String => SimpleElemType::String,
            ElemType::Class(id) => SimpleElemType::Class(id),
            ElemType::Builtin(b) => SimpleElemType::Builtin(b),
            ElemType::Object => SimpleElemType::Object,
            other => SimpleElemType::Nested(NestedType::of(other.to_type())),
        }
    }

    pub fn to_type(self) -> Type {
        match self {
            ElemType::Int => Type::Int,
            ElemType::Long => Type::Long,
            ElemType::Float => Type::Float,
            ElemType::Double => Type::Double,
            ElemType::Char => Type::Char,
            ElemType::Boolean => Type::Boolean,
            ElemType::String => Type::String,
            ElemType::Class(id) => Type::Class(id),
            ElemType::Builtin(b) => Type::Builtin(b),
            ElemType::Object => Type::Object,
            ElemType::Runnable => Type::Runnable,
            ElemType::Supplier(r) => Type::Supplier(r.to_elem()),
            ElemType::Predicate(a) => Type::Predicate(a.to_elem()),
            ElemType::Consumer(a) => Type::Consumer(a.to_elem()),
            ElemType::Function(a, r) => Type::Function(a.to_elem(), r.to_elem()),
            ElemType::Comparator(a) => Type::Comparator(a.to_elem()),
            ElemType::List(e) => Type::List(e.to_elem()),
            ElemType::Set(e) => Type::Set(e.to_elem()),
            ElemType::Map(k, v) => Type::Map(k.to_elem(), v.to_elem()),
            ElemType::MapEntry(k, v) => Type::MapEntry(k, v),
            ElemType::Nested(n) => n.get(),
        }
    }

    pub fn display_name(self) -> String {
        match self {
            ElemType::Int => "int".to_string(),
            ElemType::Long => "long".to_string(),
            ElemType::Float => "float".to_string(),
            ElemType::Double => "double".to_string(),
            ElemType::Char => "char".to_string(),
            ElemType::Boolean => "boolean".to_string(),
            ElemType::String => "String".to_string(),
            ElemType::Class(id) => Type::Class(id).display_name(),
            ElemType::Nested(n) => n.get().display_name(),
            ElemType::Builtin(b) => b.display_name().to_string(),
            ElemType::Object => "Object".to_string(),
            ElemType::Runnable => "Runnable".to_string(),
            ElemType::Supplier(r) => format!("Supplier<{}>", r.boxed_display_name()),
            ElemType::Predicate(a) => format!("Predicate<{}>", a.boxed_display_name()),
            ElemType::Consumer(a) => format!("Consumer<{}>", a.boxed_display_name()),
            ElemType::Function(a, r) => format!("Function<{}, {}>", a.boxed_display_name(), r.boxed_display_name()),
            ElemType::Comparator(a) => format!("Comparator<{}>", a.boxed_display_name()),
            ElemType::List(e) => format!("List<{}>", e.boxed_display_name()),
            ElemType::Set(e) => format!("Set<{}>", e.boxed_display_name()),
            ElemType::Map(k, v) => format!("Map<{}, {}>", k.boxed_display_name(), v.boxed_display_name()),
            ElemType::MapEntry(k, v) => format!("Map.Entry<{}, {}>", k.boxed_display_name(), v.boxed_display_name()),
        }
    }

    pub fn boxed_display_name(self) -> String {
        match self {
            ElemType::Int => "Integer".to_string(),
            ElemType::Long => "Long".to_string(),
            ElemType::Float => "Float".to_string(),
            ElemType::Double => "Double".to_string(),
            ElemType::Char => "Character".to_string(),
            ElemType::Boolean => "Boolean".to_string(),
            other => other.display_name(),
        }
    }
}

/// Demitasse で扱う型
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Type {
    Int,
    Long,
    Float,
    Double,
    Char,
    Boolean,
    String,
    /// 最上位参照型 Object
    Object,
    /// ジェネリック型パラメータ（型消去された任意型）
    Any,
    /// ユーザー定義クラス / record
    Class(u16),
    /// 標準ライブラリの組み込み参照型クラス（LocalDate, BigDecimal, Random 等）
    Builtin(BuiltinClass),
    /// Map.Entry<K, V>
    MapEntry(SimpleElemType, SimpleElemType),
    /// 多次元配列（dims = 1 で T[], dims = 2 で T[][]）
    Array(ElemType, u8),
    /// List<T> / ArrayList<T>
    List(ElemType),
    /// `Collection<E>`（実行時は List・Set・PriorityQueue のどれか）
    Collection(ElemType),
    /// Set<T> / HashSet<T>
    Set(ElemType),
    /// Map<K, V> / HashMap<K, V>
    Map(ElemType, ElemType),
    /// Optional<T>
    Optional(ElemType),
    /// Stream<T> / IntStream
    Stream(ElemType),
    /// StringBuilder
    StringBuilder,
    /// 標準関数型インターフェース（Predicate, Function, Consumer, Supplier, BiFunction, Comparator 等）
    Predicate(ElemType),
    Function(ElemType, ElemType),
    BiFunction(ElemType, ElemType, ElemType),
    Consumer(ElemType),
    BiConsumer(ElemType, ElemType),
    Supplier(ElemType),
    Comparator(ElemType),
    /// 汎用クロージャ（型推論前や Runnable 等）
    Runnable,
    /// 組み込み例外（`exceptions::BUILTIN_EXCEPTIONS` での位置）
    Exception(u8),
    Void,
    /// `null` リテラルの型（参照型に代入可能）
    Null,
    /// エラー回復用のプレースホルダ型
    Error,
}

impl Type {
    pub const THROWABLE: Type = Type::Exception(0);

    /// 組み込み例外 `name` の型
    pub fn exception(name: &str) -> Option<Type> {
        index_of(name).map(|i| Type::Exception(i as u8))
    }

    pub fn is_numeric(self) -> bool {
        matches!(self, Type::Int | Type::Long | Type::Float | Type::Double | Type::Char)
    }

    pub fn is_integral(self) -> bool {
        matches!(self, Type::Int | Type::Long | Type::Char)
    }

    pub fn is_array(self) -> bool {
        matches!(self, Type::Array(_, _))
    }

    pub fn is_list(self) -> bool {
        matches!(self, Type::List(_))
    }

    pub fn is_class(self) -> bool {
        matches!(self, Type::Class(_))
    }

    pub fn is_reference(self) -> bool {
        matches!(
            self,
            Type::String
                | Type::Object
                | Type::Any
                | Type::Class(_)
                | Type::Builtin(_)
                | Type::Array(_, _)
                | Type::List(_)
                | Type::Collection(_)
                | Type::Set(_)
                | Type::Map(_, _)
                | Type::MapEntry(_, _)
                | Type::Optional(_)
                | Type::Stream(_)
                | Type::StringBuilder
                | Type::Predicate(_)
                | Type::Function(_, _)
                | Type::BiFunction(_, _, _)
                | Type::Consumer(_)
                | Type::BiConsumer(_, _)
                | Type::Supplier(_)
                | Type::Comparator(_)
                | Type::Runnable
                | Type::Exception(_)
        )
    }

    pub fn array_element_type(self) -> Option<Type> {
        match self {
            Type::Array(elem, 1) => Some(elem.to_type()),
            Type::Array(elem, d) if d > 1 => Some(Type::Array(elem, d - 1)),
            _ => None,
        }
    }

    pub fn list_element_type(self) -> Option<Type> {
        match self {
            Type::List(elem) => Some(elem.to_type()),
            _ => None,
        }
    }

    pub fn is_assignable_to(self, target: Type) -> bool {
        if self == Type::Error || target == Type::Error {
            return true;
        }
        if (self == Type::Any && target != Type::Void) || (target == Type::Any && self != Type::Void) {
            return true;
        }
        if self == target || target == Type::Object && self != Type::Void {
            return true;
        }
        if let (Type::Exception(a), Type::Exception(b)) = (self, target) {
            return is_subtype(BUILTIN_EXCEPTIONS[a as usize].name, BUILTIN_EXCEPTIONS[b as usize].name);
        }
        matches!(
            (self, target),
            (Type::Int, Type::Long | Type::Float | Type::Double)
                | (Type::Long, Type::Float | Type::Double)
                | (Type::Float, Type::Double)
                | (Type::Char, Type::Int | Type::Long | Type::Float | Type::Double)
                | (Type::Null, Type::String)
                | (Type::Null, Type::Class(_) | Type::Exception(_))
                | (Type::Null, Type::Builtin(_))
                | (Type::Null, Type::Array(_, _))
                | (Type::Null, Type::List(_))
                | (Type::Null, Type::Collection(_))
                | (Type::Null, Type::Set(_))
                | (Type::Null, Type::Map(_, _))
                | (Type::Null, Type::Optional(_))
                | (Type::Null, Type::Stream(_))
                | (Type::Null, Type::StringBuilder)
                | (Type::Null, Type::Predicate(_))
                | (Type::Null, Type::Function(_, _))
                | (Type::Null, Type::BiFunction(_, _, _))
                | (Type::Null, Type::Consumer(_))
                | (Type::Null, Type::BiConsumer(_, _))
                | (Type::Null, Type::Supplier(_))
                | (Type::Null, Type::Comparator(_))
                | (Type::Null, Type::Runnable)
        ) || matches!((self, target), (Type::Builtin(a), Type::Builtin(b)) if a.parent() == Some(b))
    }

    pub fn display_name(self) -> String {
        match self {
            Type::Int => "int".to_string(),
            Type::Long => "long".to_string(),
            Type::Float => "float".to_string(),
            Type::Double => "double".to_string(),
            Type::Char => "char".to_string(),
            Type::Boolean => "boolean".to_string(),
            Type::String => "String".to_string(),
            Type::Object => "Object".to_string(),
            Type::Any => "T".to_string(),
            Type::Class(id) => CLASS_NAMES
                .with_borrow(|names| names.get(id as usize).cloned())
                .unwrap_or_else(|| format!("Class#{}", id)),
            Type::Builtin(b) => b.display_name().to_string(),
            Type::MapEntry(k, v) => format!("Map.Entry<{}, {}>", k.boxed_display_name(), v.boxed_display_name()),
            Type::Array(elem, dims) => {
                let mut s = elem.display_name();
                for _ in 0..dims {
                    s.push_str("[]");
                }
                s
            }
            Type::List(elem) => format!("List<{}>", elem.boxed_display_name()),
            Type::Collection(elem) => format!("Collection<{}>", elem.boxed_display_name()),
            Type::Set(elem) => format!("Set<{}>", elem.boxed_display_name()),
            Type::Map(k, v) => format!("Map<{}, {}>", k.boxed_display_name(), v.boxed_display_name()),
            Type::Optional(t) => format!("Optional<{}>", t.boxed_display_name()),
            Type::Stream(t) => format!("Stream<{}>", t.boxed_display_name()),
            Type::StringBuilder => "StringBuilder".to_string(),
            Type::Predicate(t) => format!("Predicate<{}>", t.display_name()),
            Type::Function(a, r) => format!("Function<{}, {}>", a.display_name(), r.display_name()),
            Type::BiFunction(a, b, r) => {
                format!("BiFunction<{}, {}, {}>", a.display_name(), b.display_name(), r.display_name())
            }
            Type::Consumer(t) => format!("Consumer<{}>", t.display_name()),
            Type::BiConsumer(a, b) => format!("BiConsumer<{}, {}>", a.display_name(), b.display_name()),
            Type::Supplier(t) => format!("Supplier<{}>", t.display_name()),
            Type::Comparator(t) => format!("Comparator<{}>", t.display_name()),
            Type::Runnable => "Runnable".to_string(),
            Type::Exception(i) => BUILTIN_EXCEPTIONS[i as usize].name.to_string(),
            Type::Void => "void".to_string(),
            Type::Null => "null".to_string(),
            Type::Error => "<unknown>".to_string(),
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.display_name())
    }
}

/// `TextStyle` の定数（宣言順）
pub const TEXT_STYLES: [&str; 6] = ["FULL", "FULL_STANDALONE", "SHORT", "SHORT_STANDALONE", "NARROW", "NARROW_STANDALONE"];

/// `FormatStyle` の定数（宣言順）
pub const FORMAT_STYLES: [&str; 4] = ["FULL", "LONG", "MEDIUM", "SHORT"];

/// `Locale` の定数の、`toString()` の値
pub fn locale_constant(name: &str) -> Option<&'static str> {
    Some(match name {
        "ROOT" => "",
        "ENGLISH" => "en",
        "FRENCH" => "fr",
        "GERMAN" => "de",
        "ITALIAN" => "it",
        "JAPANESE" => "ja",
        "KOREAN" => "ko",
        "CHINESE" => "zh",
        "SIMPLIFIED_CHINESE" | "CHINA" | "PRC" => "zh_CN",
        "TRADITIONAL_CHINESE" | "TAIWAN" => "zh_TW",
        "FRANCE" => "fr_FR",
        "GERMANY" => "de_DE",
        "ITALY" => "it_IT",
        "JAPAN" => "ja_JP",
        "KOREA" => "ko_KR",
        "UK" => "en_GB",
        "US" => "en_US",
        "CANADA" => "en_CA",
        "CANADA_FRENCH" => "fr_CA",
        _ => return None,
    })
}

/// 標準ライブラリの型の、パッケージ名を付けた名前
pub fn qualified_name(simple: &str) -> String {
    let package = match simple {
        "BigDecimal" | "BigInteger" | "RoundingMode" => "java.math",
        "LocalDate" | "LocalTime" | "LocalDateTime" | "Instant" | "Duration" | "Period" | "DayOfWeek" | "Month" | "Year"
        | "YearMonth" | "MonthDay" | "ZoneId" | "ZoneOffset" | "ZonedDateTime" => {
            "java.time"
        }
        "Pattern" | "Matcher" => "java.util.regex",
        "TextStyle" | "FormatStyle" | "DateTimeFormatter" => "java.time.format",
        "ChronoUnit" => "java.time.temporal",
        "ConcurrentHashMap" => "java.util.concurrent",
        "Object" | "String" | "Integer" | "Long" | "Short" | "Byte" | "Float" | "Double" | "Boolean" | "Character"
        | "Number" | "StringBuilder" | "Class" | "Runnable" | "Comparable" | "Iterable" | "CharSequence" => "java.lang",
        "Function" | "BiFunction" | "Predicate" | "BiPredicate" | "Consumer" | "BiConsumer" | "Supplier"
        | "UnaryOperator" | "BinaryOperator" => "java.util.function",
        "StringReader" | "StringWriter" | "PrintWriter" | "BufferedReader" | "InputStreamReader" | "Reader" | "InputStream" | "Writer" | "OutputStream" | "BufferedWriter" | "OutputStreamWriter" | "PrintStream" | "BufferedOutputStream"
        | "ByteArrayInputStream" | "ByteArrayOutputStream" => "java.io",
        _ => match crate::exceptions::index_of(simple) {
            Some(i) => crate::exceptions::BUILTIN_EXCEPTIONS[i].package,
            None => "java.util",
        },
    };
    format!("{package}.{simple}")
}
