# サポート言語仕様・標準ライブラリ一覧

Demitasse は、Java 25 の入門〜中級で使う構文と標準 API に対応しています。このページは**最新版（v0.4.9）の仕様**です。以前のバージョンの仕様は、そのバージョンのタグで見られます。

| 知りたいこと | 場所 |
| --- | --- |
| 使える構文 | [1. 言語仕様](#1-言語仕様) |
| 使えるクラス | [2. 標準ライブラリ](#2-標準ライブラリ) |
| 使えないもの | [3. 非対応（スコープ外）](#3-非対応スコープ外) |
| 動くが、JDK と結果が違うもの | [4. JDK との違い](#4-jdk-との違い) |
| 実行の上限 | [5. 実行の上限](#5-実行の上限) |

どこまで対応するかの基準と、JDK 25 と比べた結果は、[対応範囲の決め方](support-policy.md)に書いてあります。

---

## 1. 言語仕様

### 基本構文・型・演算子
- **エントリポイント**: Java 25 Compact Source Files（クラス宣言なしの `void main()`）および従来の `public class Main { public static void main(String[] args) }`、インスタンスメソッドの `void main()` を持つクラス。`main` を持つクラスが複数あれば `Main` という名前のクラスから始め、ほかのクラスの `main` は `App.main(args)` のように呼べます
- **複数ファイル**: 複数 `.java` ファイル間のクラス・インターフェース・enum・record 参照
- **プリミティブ型・参照型**: `int`, `long`, `short`, `byte`, `double`, `float`, `char`, `boolean`, `String`, `Object`, `var`（ローカル型推論）, `final`
- **リテラル**: 10進 / 16進（`0x`） / 2進（`0b`）、小数（`.5`・`1e3`・16進の `0x1.8p3` も可）、アンダースコア区切り、テキストブロック（`"""..."""`）、Unicode エスケープ（`\uXXXX`）
- **演算子**: 算術、代入・複合代入、前後置 `++`/`--`（変数・フィールド・配列要素）、比較、短絡論理（`&&`/`||`/`!`）、ビット・シフト（`&`, `|`, `^`, `~`, `<<`, `>>`, `>>>`）、三項演算子、キャスト、`instanceof`
- **制御構文**: `if / else if / else`, `for`, 拡張 `for`, `while`, `do-while`, `break`, `continue`（ラベル付きも可。`break` はブロックや `if` のラベルにも使える）, `return`, `assert`（JDK の既定と同じく、条件を調べない）, `switch` 文・`switch` 式（従来 `case:` / アロー `->` / `yield` / `-> throw`）

### オブジェクト指向・モダン Java 機能
- **クラス・継承**: `class`, `abstract class`, `extends`, `super` / `this` コンストラクタチェーン、`super.フィールド`、`Outer.this`、`@Override`、ポリモーフィズム、メソッド/コンストラクタのオーバーロード、可変長引数（`...`）、`static` フィールド/メソッド
- **アノテーション**: `@Override` と `@FunctionalInterface` は検査に使用。`@SuppressWarnings`・`@Deprecated` などの標準アノテーションと `@interface` の宣言は読み飛ばす
- **インターフェース**: `interface`, `implements`, `default` メソッド、`static` メソッド、`InterfaceName.super.method()`、匿名クラス（外側のローカル変数の捕捉、親コンストラクタへの引数、囲むクラスやメソッドの型パラメータに対応）。コレクションの匿名クラスは、`new ArrayList<>() {{ add(1); }}` と、`LinkedHashMap` の `removeEldestEntry` の上書きだけに対応
- **内部・ローカル型**: `static` ネストクラス、非 `static` メンバー内部クラス（`outer.new Inner()`）、ローカル `class` / `record` / `enum` / `interface`（`class` は外側の実質的 final な変数を捕捉できる）
- **`record`**: コンパクトコンストラクタ、補助コンストラクタ、`static` フィールド、ネスト型、`implements`、値ベースの `equals` / `toString`
- **`enum`**: フィールド・コンストラクタ・メソッド・`abstract` メソッド、定数ごとのクラス本体、`implements`、`values()` / `valueOf()` / `name()` / `ordinal()` / `compareTo()`。`IntBinaryOperator` などの標準の関数型インターフェースも実装できる
- **`sealed` 型**: `sealed class` / `sealed interface`、`permits`、`non-sealed`
- **パターンマッチング**: `instanceof Type v`、`switch` 型パターン、`when` ガード、`case null`、`record` 分解パターン（`Point(int x, int y)`、ネスト、`var`、無名変数 `_`）
- **ジェネリクス**: ユーザー定義ジェネリッククラス/record/インターフェース/メソッド、上限付きの型パラメータ（`<T extends A>`、`<T extends A & B>`）、上限/下限ワイルドカード（`? extends T`, `? super T`）、ダイヤモンド演算子（`<>`）、`Class<T>` の引数（`String.class` を渡すと `T` が決まる。`isInstance` / `cast` も可）
- **ラムダ・メソッド参照**: ラムダ式（クロージャ捕捉対応）、メソッド参照（`Class::staticMethod`, `obj::method`, `Type::instanceMethod`, `Type::new`, `T[]::new`）、関数型インターフェース（`Predicate`, `Function`, `BiFunction`, `UnaryOperator`, `BinaryOperator`, `Consumer`, `Supplier`, `Comparator`, `Runnable`, `Callable` と、`IntPredicate`・`ToIntFunction`・`IntBinaryOperator`・`ObjIntConsumer` などの基本型用のもの。`List<IntPredicate>` のように型引数にも書ける）。自作のインターフェースで `extends Comparator<T>` のように継承することもできます
- **例外処理**: `try-catch-finally`、マルチキャッチ（`catch (A | B e)`、`catch (java.io.IOException e)` も可）、`try`-with-resources（`AutoCloseable`、`try (r)`、`close()` の例外は `getSuppressed()` で取得できる）、`throw` / `throws`、カスタム例外クラス、`Exception` / `Throwable` 型
- **配列・コレクション継承**: 1次元・多次元配列（ジャグ配列 `new T[n][]` 含む）、`arr.clone()`、組み込みコレクション継承（`extends ArrayList<E>` / `HashSet<E>` / `HashMap<K, V>` 等。`List` などの型の変数に代入でき、オーバーライドしたメソッドが呼ばれる）

---

## 2. 標準ライブラリ

| パッケージ | 主な対応クラス・API |
| --- | --- |
| `java.lang` | `IO` (`println`, `print`, `readln`), `System.out` / `System.err`, `System` (`currentTimeMillis`, `nanoTime`, `lineSeparator`, `exit`, `arraycopy`, `in`, `getProperty`（`line.separator` など一部だけ）, `getenv`（常に `null`）), `AutoCloseable`, `Thread.sleep`（実際には待たず、`currentTimeMillis` などの時計だけを進める）, `String`, `CharSequence`（`String` として扱う）, `StringBuilder` / `StringBuffer`, `Math`（`StrictMath` も同じものとして使える）, `Integer`, `Long`, `Double`, `Float`, `Short`, `Byte`, `Boolean`, `Character`, `Number`, `Iterable`（自作クラスでの実装と拡張 for 文に対応）, `Object` (`equals`, `hashCode`, `toString`, `getClass`), 標準例外クラス群 |
| `java.util` | `Collection`, `List` / `ArrayList` / `LinkedList`, `Set` / `HashSet` / `LinkedHashSet` / `TreeSet` / `SortedSet` / `NavigableSet` / `EnumSet`, `Map` / `HashMap` / `LinkedHashMap`（アクセス順と `removeEldestEntry` に対応） / `TreeMap` / `SortedMap` / `NavigableMap` / `EnumMap` / `Map.Entry` / `AbstractMap.SimpleEntry`, `Queue` / `Deque` / `ArrayDeque` / `Stack` / `Vector`, `Hashtable`, `Iterator`, `Optional` / `OptionalInt`, `OptionalLong` / `OptionalDouble`, `Arrays`, `Collections`, `Objects`, `Comparator`, `Random`, `UUID`, `StringJoiner`, `Scanner`, `Base64`, `HexFormat`, `BitSet`（範囲指定も可）, `IntSummaryStatistics` / `LongSummaryStatistics` / `DoubleSummaryStatistics`, `TimeZone`（`getDefault`・`getTimeZone`・`getID`・`toZoneId`・`getRawOffset`・`getOffset` だけ）, `Locale`（定数、`Locale.of`、`getDefault`・`setDefault`、`getLanguage`・`getCountry`・`toLanguageTag`、`getDisplayLanguage`・`getDisplayCountry`・`getDisplayName`（主な言語と国だけ）） |
| `java.util.stream` | `Stream`, `IntStream`, `LongStream`, `DoubleStream`, `Collectors` (`toList`, `toSet`, `toMap`, `joining`, `groupingBy`, `partitioningBy`, `counting`, `summing*`, `averaging*`, `summarizing*`, `toCollection`, `collectingAndThen`, `teeing`, `reducing`) |
| `java.util.concurrent` | `ConcurrentHashMap`（`HashMap` と同じ並び順。たどっている途中で変更しても例外にならない）, `AtomicInteger` / `AtomicLong` / `AtomicBoolean` |
| `java.util.logging` | `Logger`, `Level`, `Handler`, `ConsoleHandler`, `LogRecord`（標準エラー出力には、日時を付けず `WARNING: メッセージ` の形で表示。既定のロケールが日本語なら `警告: メッセージ`） |
| `java.util.regex` | `Pattern`, `Matcher`, `MatchResult`, `String.matches` / `replaceAll` / `replaceFirst`。`\p{Punct}` / `\p{L}` / `\p{IsHiragana}` などの文字の種類、`[a-z&&[^aeiou]]`、`\G`、`\Q…\E` も使える。`Pattern.COMMENTS`・`LITERAL`・`UNICODE_CHARACTER_CLASS` などのフラグと、`(?x)` のような書き方にも対応 |
| `java.math` | `BigDecimal`, `BigInteger`（ビット演算・`sqrt`・`modPow`・`modInverse`・`isProbablePrime`・基数指定の `toString` も可）, `RoundingMode`, `MathContext` |
| `java.time` | `LocalDate`, `LocalTime`, `LocalDateTime`, `Instant`, `Duration` / `Period`（計算・比較・`toMinutesPart` などの取り出し。`LocalDateTime.plus(Duration)` のように日時にも足せる）, `withHour`・`truncatedTo`・`datesUntil` など, `DateTimeFormatter`, `ResolverStyle`, `TextStyle`, `DayOfWeek` / `Month`（`getDisplayName` は日本語と英語だけ）, `ChronoUnit`, `ChronoField`（`date.get(ChronoField.YEAR)` など）, `TemporalAdjusters`（`LocalDate.with` で使う）, `Year`, `YearMonth`, `MonthDay`, `ZoneId`（主な地域と、`+09:00` のような時差だけ）, `ZoneOffset`, `ZonedDateTime`（`of`・`now`・`format`・`getOffset`・`withZoneSameInstant`・`plusDays`・`isBefore`・`toInstant` など。`parse` と `withHour` などはできません） |
| `java.text` | `DecimalFormat`, `NumberFormat`（通貨は日本・米国・英国など、円・ドル・ポンドの地域だけ。小数の桁数・桁区切り・丸め方の設定に対応。`parse` は非対応） |
| `java.io` / `java.nio.charset` | 標準入出力とメモリーの読み書き。入力は `BufferedReader`, `InputStreamReader`（文字コードの指定も可）, `StringReader`, `ByteArrayInputStream`、出力は `PrintWriter`, `BufferedWriter`, `OutputStreamWriter`, `StringWriter`, `PrintStream`, `BufferedOutputStream`, `ByteArrayOutputStream`。親の `Reader`・`Writer`・`InputStream`・`OutputStream` 型の変数にも入れられ、`System.setOut`・`System.setIn` も使える。`flush` や `close` を忘れると表示されない点も JDK と同じ, `StandardCharsets`, `Charset` |

---

## 3. 非対応（スコープ外）

使うと、コンパイルエラーになります。

- **スレッド・並行処理**: `Thread`（`Thread.sleep` を除く）, `ExecutorService`, `CompletableFuture`, `CopyOnWriteArrayList` など。`synchronized`・`volatile`・`transient` は書けますが、スレッドがないので何もしません（`strictfp` も、JDK 17 以降と同じく何もしません）
- **ファイル・ネットワーク**: `File`, `Files`, `Path`, `FileReader`, `FileWriter`, `FileInputStream`, `BufferedInputStream`, `StreamTokenizer`, ソケット, HTTP 通信など
- **GUI**: Swing, AWT, JavaFX
- **リフレクション**: `java.lang.reflect.*`, `Class.forName`, アノテーションの実行時取得
- **古いクラス**: `Date`, `Calendar`, `SimpleDateFormat`（`java.time` を使います）, `Enumeration`（`Iterator` を使います）
- **一部の Stream API**: `gather` / `Gatherers`, `mapMulti`
- **スタックトレースの取得**: `getStackTrace`
- **抽象コレクションの継承**: `AbstractList` など
- **`Writer`・`OutputStream` などを継承したクラスの自作**
- **日本語の古い文字コード**: `Shift_JIS`, `MS932`, `EUC-JP`, `ISO-2022-JP` など。指定すると `UnsupportedEncodingException` などの例外になります（使えるのは `UTF-8`, `US-ASCII`, `ISO-8859-1`, `UTF-16`, `UTF-16BE`, `UTF-16LE`）
- **`Object`・`CharSequence` 型の変数に入れた `StringBuilder` の扱い**: `instanceof StringBuilder`、`(StringBuilder) obj`、`CharSequence cs = new StringBuilder()`
- **使う機会の少ない標準ライブラリ**: `Spliterator` / `StreamSupport`, `Runtime`, `Character.getName` など。`Runnable` などの標準の関数型インターフェースの変数に対する `getClass` と、`instanceof Runnable` のような検査

---

## 4. JDK との違い

ほとんどは、学習用途では影響が小さいため、JDK と違うままにしているものです。

### 結果が違うもの

エラーにならずに JDK と違う結果になるので、注意してください。

| 内容 | Demitasse の動作 |
| --- | --- |
| `ArrayStoreException`（`Object[] o = new String[1]; o[0] = 1;`） | 例外にならず、代入できます（すべての配列への代入が遅くなるため、調べていません） |
| `(T) value` のキャストの結果を、違う型の変数に入れたとき | `ClassCastException` にならず、そのまま入ります |
| `HashMap` の `loadFactor` | 無視します。0.75 以外を指定すると、表示の順序が違うことがあります |
| `StringBuffer` | `StringBuilder` と同じものとして扱います。`getClass()` では `StringBuilder` と表示します |
| `Short`・`Byte` の `getClass()` と `%x`・`%o` | リストの要素や `Object` 型の変数に入れた値では、`Integer` として扱います（`String.format("%x", b)` のように、`byte`・`short` の変数を直接渡したときは JDK と同じです） |
| 標準ライブラリの内部のクラスの `getClass()` | `Map.of(1, 2)` の `Map1` や `Collections.emptyList()` の `EmptyList` などは JDK と同じ名前です。イテレーター、`Map.entry`・`Map` の要素、`headMap` や `reversed` の結果、`Collections.synchronizedList` などは、`Iterator`・`Entry`・`TreeMap`・`ArrayList` のように、元の型の名前になります |
| `NullPointerException` の `getMessage()` | `Cannot invoke "String.length()" because "<local1>" is null` のように、JDK と同じ文になります。ただし、`finally` の中の変数の番号や、使う機会の少ないクラスのメソッドでは、番号が違ったり、`because` より後ろがなかったりすることがあります |
| `printStackTrace()` | 例外の名前とメッセージだけを表示します |
| `LinkedList` を `Iterator` でたどっている途中で、要素を減らしたとき | `hasNext()` が `true` になり、続く `next()` で `ConcurrentModificationException` になることがあります（`ArrayList` と同じ動作） |
| `parallelStream` / `parallel` | 順番に処理します |

### 既定のロケール

`Locale.getDefault()`、ロケールを指定しない日付の書式、`NumberFormat` などで使う既定のロケールは、`ja_JP` です。JDK では実行環境によって変わります。

- Wasm では [`set_locale`](wasm-api.md#sessionset_localelocale--boolean) で変更できます
- CLI では `--locale en-US` で変更できます。指定がなければ、環境変数 `LC_ALL`・`LC_MESSAGES`・`LANG` に従います（`C` のように言語が分からないときは `ja_JP`）

対応しているロケールは、書式によって違います。対応していないロケールでは、JDK と違う結果にはせず、`UnsupportedOperationException` にします。

| 書式 | 対応しているロケール |
| --- | --- |
| 数（`String.format`・`printf` の `%d`・`%f` など、`NumberFormat`、`DecimalFormat`） | 日本語・英語・中国語・韓国語・ドイツ語・フランス語・イタリア語・スペイン語・ポルトガル語・ロシア語など21言語と、主な28の国 |
| 月・曜日・午前と午後の名前（`E`・`MMM`・`%tA` など）、`ofLocalizedDate` など | 日本語と英語 |
| タイムゾーンの名前（`z`） | 日本語と、国の指定のない英語・米国・英国 |

`set_locale`・`--locale`・`Locale.setDefault` で、数の表記に対応していないロケールを指定したときは、エラーにせず `1,234.5` の形で表示します。

### タイムゾーン

- `ZoneId.of` で使えるのは、`Asia/Tokyo`・`America/New_York`・`Europe/London` など主な35の地域と、`UTC`・`GMT`・`Z`、`+09:00` や `UTC+9` のような時差です。ほかの名前は、JDK にあるものでも `ZoneRulesException` になります
- 夏時間に対応しています。夏時間などの決まりが今と違う古い年（ニューヨークは2006年以前など）では、`UnsupportedOperationException` になります
- `ZoneId.systemDefault()` は、いつも `Asia/Tokyo` です。`LocalDate.now()`・`LocalDateTime.now()` は UTC の日時を返すので、日本時間が必要なら `ZonedDateTime.now().toLocalDateTime()` を使ってください

### `javac` ではエラーになるが、Demitasse では通るもの

- 同じ型パラメータに、合わない型の値を渡すこと（`<T> void f(T a, List<T> b)` に、`String` と `List<Integer>` の変数を渡すなど）
- `java`・`javax` で始まらない、存在しないパッケージの `import`（`import jave.util.List;`）。一緒に渡すほかのファイルのパッケージと、区別できないためです
- `StringBuilder` 型の変数への `StringBuffer` の代入

### 入力待ち

- Stream や `forEach` に渡したラムダ式の中では、`Scanner` などで入力を待てません。先に変数へ読み込んでください

---

## 5. 実行の上限

無限ループなどでブラウザが止まらないように、上限を設けています。[`set_limits`](wasm-api.md#sessionset_limitsmax_steps-max_call_depth-max_array_length-max_output_bytes--void) で変更できます。

| 対象 | 既定値 | 超えたとき |
| --- | --- | --- |
| 実行ステップ数 | 1,000,000 | 停止（`StepLimitExceeded`）。正しいプログラムでも、100万回を超えるような繰り返しでは上限に達します |
| メソッド呼び出しの深さ | 8,192 | `StackOverflowError` |
| `forEach`・`sort`・`computeIfAbsent`・`Stream` などに渡した関数や、標準ライブラリから呼ばれる `equals`・`toString` などの中から、さらに同じように呼び出す深さ | 10,000（ラムダ式も1回と数えるので、先に「メソッド呼び出しの深さ」の上限に達することがあります） | `StackOverflowError` |
| `record` やコレクションの入れ子の深さ（`equals`・`hashCode`・`toString`） | 10,000 | `StackOverflowError` |
| 上のうち `Iterator.forEachRemaining`・`toCollection`・`Set.addAll`・`Map.putAll` など、途中でコレクションや Iterator を変えていくものの深さ | Wasm は 400、CLI は 1,000 | `StackOverflowError` |
| 配列の要素数 | 10,000,000 | `OutOfMemoryError` |
| 出力の大きさ | 16 MiB | 停止（`OutputLimitExceeded`） |
