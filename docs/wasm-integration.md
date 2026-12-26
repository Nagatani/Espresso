# Wasm 組み込みガイド

このドキュメントでは、Demitasse を WebAssembly（Wasm）としてビルドし、別の Web アプリケーション（学習サイト、オンラインジャッジ、教材ビューア等）から利用するための手順と設計パターンを説明します。

---

## 1. Wasm パッケージの取得・ビルド

### 方法 A: GitHub Releases からビルド済みパッケージを取得する（推奨）

Rust 環境がない場合でも、[GitHub Releases](https://github.com/Nagatani/Demitasse/releases) から各ターゲット向けのビルド済みアセットをそのまま利用できます。

| アセット | 用途 |
| --- | --- |
| `demitasse-wasm-web-vX.Y.Z.tar.gz` / `.zip` | ブラウザ ES Modules・Vite・React・Vue・静的サイト向け（最も汎用） |
| `demitasse-wasm-bundler-vX.Y.Z.tar.gz` / `.zip` | Webpack 等の `.wasm` 直接 import バンドラー向け |
| `demitasse-wasm-nodejs-vX.Y.Z.tar.gz` / `.zip` | Node.js（自動採点サーバーや CLI テスト等）向け |
| `SHA256SUMS.txt` | 各アーカイブの SHA-256 チェックサム |

`.tar.gz` は npm パッケージ形式（`package/` ルート）になっているため、Node.js / Vite プロジェクトから直接インストールできます。

```bash
npm install https://github.com/Nagatani/Demitasse/releases/download/v0.4.8/demitasse-wasm-web-v0.4.8.tar.gz
```

静的サイトに配置する場合は `.zip` を展開し、`demitasse_wasm.js` と `demitasse_wasm_bg.wasm` を公開ディレクトリへコピーしてください。

### 方法 B: ソースから自分でビルドする

前提として Rust と [`wasm-pack`](https://rustwasm.github.io/wasm-pack/) が必要です。

利用するアプリの環境に合わせて `--target` を選んでビルドします。

### ブラウザ向け ES Modules（推奨・Vite / 静的サイト共通）

```bash
wasm-pack build crates/demitasse-wasm --target web --out-dir ../../dist/demitasse-wasm
```

### バンドラー向け（Webpack 等で `.wasm` を直接 import する場合）

```bash
wasm-pack build crates/demitasse-wasm --target bundler --out-dir ../../dist/demitasse-wasm
```

### Node.js 向け（自動採点サーバーやテストランナー等）

```bash
wasm-pack build crates/demitasse-wasm --target nodejs --out-dir ../../dist/demitasse-wasm
```

ビルドすると出力ディレクトリに以下のファイルが生成されます。

| ファイル | 役割 |
| --- | --- |
| `demitasse_wasm_bg.wasm` | Wasm バイナリ本体（約 2.0 MB、gzip 圧縮時 約 760 KB） |
| `demitasse_wasm.js` | JavaScript グルーコード |
| `demitasse_wasm.d.ts` | TypeScript 型定義 |
| `package.json` | npm パッケージメタデータ（ローカル依存として参照可能） |

[GitHub Releases](https://github.com/Nagatani/Demitasse/releases) のパッケージには、`LICENSE` と `THIRD-PARTY-LICENSES.txt` も入っています。Wasm を自分のアプリと一緒に配布するときは、この2つも添えてください。

---

## 2. アプリケーションへの導入

### パターン A: 素の ES Modules（静的サイト）

生成ディレクトリを配信ディレクトリ（例: `public/demitasse/`）に配置し、そのまま import します。

```js
import init, { DemitasseSession } from "/demitasse/demitasse_wasm.js";

await init(); // 同じディレクトリの demitasse_wasm_bg.wasm を自動取得

const session = new DemitasseSession('void main() { IO.println("Hi!"); }', 1_000_000, null);
try {
  const res = JSON.parse(session.run());
  console.log(res.output);
} finally {
  session.free();
}
```

### パターン B: Vite / React / Vue / Next.js（TypeScript）

`--target web` でビルドした成果物を `public/` または `src/vendor/demitasse-wasm/` に配置します。バンドラーが `.wasm` のパス解決に失敗する場合は、`init()` に明示的な URL を渡してください。

```ts
import init, { DemitasseSession } from "./vendor/demitasse-wasm/demitasse_wasm.js";
import wasmUrl from "./vendor/demitasse-wasm/demitasse_wasm_bg.wasm?url";

let initialized: Promise<unknown> | null = null;

export function ensureDemitasseReady() {
  if (!initialized) {
    initialized = init({ module_or_path: wasmUrl });
  }
  return initialized;
}
```

> **ポイント**: `init()` はアプリケーション全体で **1 回だけ** 呼び出せば十分です（Promise をキャッシュしておくと安全です）。

---

## 3. 対話入力（`IO.readln()`）のハンドリング

Demitasse VM は `IO.readln()` / `IO.readln(prompt)` に到達すると、`status: "waiting_input"` を返して一時停止します（ブラウザのメインスレッドをブロックしません）。

ホストアプリ側では、ユーザーからの入力を受け取ったタイミングで `session.provide_input(line)` を呼び出して実行を再開します。

```ts
let session: DemitasseSession | null = null;

function startExecution(code: string) {
  session?.free();
  session = new DemitasseSession(code, 1_000_000, null);
  handleResult(JSON.parse(session.run()));
}

function onUserSubmitInput(inputLine: string) {
  if (!session) return;
  handleResult(JSON.parse(session.provide_input(inputLine)));
}

function handleResult(res: DemitasseResult) {
  if (res.status !== "compile_error") {
    appendConsole(res.output); // 前回からの差分だけが入っている
    appendConsoleError(res.stderr); // System.err や printStackTrace() の出力
  }

  switch (res.status) {
    case "waiting_input":
      showInputPrompt(res.prompt ?? "");
      break;
    case "finished":
      hideInputPrompt();
      session?.free();
      session = null;
      break;
    case "compile_error":
      showCompileErrors(res.errors);
      session?.free();
      session = null;
      break;
    case "runtime_error":
      showRuntimeError(res.error);
      session?.free();
      session = null;
      break;
  }
}
```

入力が終わったこと（端末の Ctrl+D にあたる操作）は、`session.provide_eof()` で伝えます。`while (scanner.hasNext())` のように、入力の終わりまで読むプログラムを終わらせるために必要です。

### 自動採点・バッチ実行（標準入力をまとめて渡す例）

入力が前もって決まっているときは、`run_with_stdin` を使います。入力待ちにはならず、入力を読み終えると、入力の終わりとして扱います。

```ts
export function runWithStdin(source: string, stdin: string, maxSteps = 1_000_000, rngSeed: number | null = 42): DemitasseResult {
  const session = new DemitasseSession(source, maxSteps, rngSeed);
  try {
    return JSON.parse(session.run_with_stdin(stdin));
  } finally {
    session.free();
  }
}

const result = runWithStdin(source, "3\n10 20 30\n");
const isCorrect = result.status === "finished" && result.output === "60\n";
```

---

## 4. 複数ファイルプロジェクトの実行

クラスごとにファイルを分けたい場合は、`DemitasseSession.from_files(names, sources, maxSteps, rngSeed)` を使用します。

```ts
const names = ["Main.java", "Student.java"];
const sources = [
  `public class Main {
      public static void main(String[] args) {
          Student s = new Student("Alice");
          IO.println(s.greet());
      }
  }`,
  `public class Student {
      private final String name;
      public Student(String name) { this.name = name; }
      public String greet() { return "Hello, " + name; }
  }`,
];

const session = DemitasseSession.from_files(names, sources, 1_000_000, null);
try {
  const res = JSON.parse(session.run());
  console.log(res.output);
} finally {
  session.free();
}
```

コンパイルエラーでも実行時エラーでも、`file` フィールドに該当ファイル名（例: `"Student.java"`）が、`line` にそのファイルの中での行番号が入ります。エディタのタブや行番号ハイライトに、そのまま紐付けられます。`main` がないときのように、どのファイルのエラーとも言えないものでは `null` になります。

---

## 5. Web Worker での実行（推奨）

`session.run()` は同期関数です。`max_steps` を大きく設定する場合や、ユーザーの入力中に UI の滑らかさを保ちたい場合は、Web Worker 内で Demitasse を動かす構成を推奨します。

```ts
// demitasse.worker.ts
import init, { DemitasseSession } from "./vendor/demitasse-wasm/demitasse_wasm.js";

let ready = init();
let session: DemitasseSession | null = null;

self.onmessage = async (e: MessageEvent) => {
  await ready;
  const msg = e.data;

  if (msg.type === "run") {
    session?.free();
    session = msg.files
      ? DemitasseSession.from_files(msg.files.names, msg.files.sources, msg.maxSteps ?? 1_000_000, msg.rngSeed ?? null)
      : new DemitasseSession(msg.source, msg.maxSteps ?? 1_000_000, msg.rngSeed ?? null);
    self.postMessage(JSON.parse(session.run()));
  } else if (msg.type === "input" && session) {
    self.postMessage(JSON.parse(session.provide_input(msg.line)));
  } else if (msg.type === "eof" && session) {
    self.postMessage(JSON.parse(session.provide_eof()));
  } else if (msg.type === "dispose") {
    session?.free();
    session = null;
  }
};
```

---

## 6. メモリ管理と安全設定

- **必ず `session.free()` を呼ぶ**: `DemitasseSession` は Wasm 線形メモリ上に VM 状態を保持します。実行完了時・エラー時・再実行時に `free()` を呼んでください（ES2025 `using` 構文の `Symbol.dispose` にも対応しています）。
- **`max_steps` の目安**: `0` を渡すとデフォルト `1,000,000` ステップになります。入門課題であれば `500_000` 〜 `2_000_000` 程度にしておくと、無限ループ発生時も数十ミリ秒で安全に停止します。
- **`rng_seed` の活用**: `Math.random()` や `new Random()` の結果を再現可能にしたい場合（テスト・自動採点など）は、0 以外の整数シード（例: `42`）を渡してください。`null` または `0` を渡すとデフォルトシードが使用されます。

---

## 7. トラブルシューティング

| 症状 | 原因と対処 |
| --- | --- |
| `Incorrect response MIME type. Expected 'application/wasm'` | 配信サーバーが `.wasm` に `application/wasm` を返していません。サーバー設定または CDN の MIME 設定を確認してください。 |
| Vite 開発/ビルド時に `.wasm` が 404 になる | `import wasmUrl from ".../demitasse_wasm_bg.wasm?url"` を使い、`init({ module_or_path: wasmUrl })` で明示指定してください。 |
| `recursive use of an object detected` エラー | 同じ `DemitasseSession` インスタンスに対して同時に `run()` / `provide_input()` を呼ばないでください。 |
| ページを長時間使うとメモリが増える | 再実行前に前の `session.free()` を呼び忘れている可能性があります。`try ... finally` で確実に解放してください。 |

---

## 8. Espresso（v0.3.7 以前）からの移行

v0.4.0 で、プロジェクト名を Espresso から Demitasse に変えました。動作と、返す JSON の形は変わっていません。

| 対象 | v0.3.7 以前 | v0.4.0 以降 |
| --- | --- | --- |
| パッケージ名 | `espresso-wasm` | `demitasse-wasm` |
| 配布ファイル | `espresso-wasm-web-vX.Y.Z.tar.gz` など | `demitasse-wasm-web-vX.Y.Z.tar.gz` など |
| JavaScript・型定義 | `espresso_wasm.js`・`espresso_wasm.d.ts` | `demitasse_wasm.js`・`demitasse_wasm.d.ts` |
| Wasm | `espresso_wasm_bg.wasm` | `demitasse_wasm_bg.wasm` |
| クラス | `EspressoSession` | `DemitasseSession` |

パッケージを入れ直し、`import` するファイル名を書き換えてください。クラス名は、旧名の `EspressoSession` も当面そのまま使えますが、将来のバージョンで取り除きます。
