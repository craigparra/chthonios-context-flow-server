import Emit.Words
/-! JavaScript text: names in its cases, the words it keeps for itself, and literals. -/
namespace Emit.Js

/-- Words JavaScript won't take as a name, in a module, which is strict. -/
def jsKeywords : List String :=
  ["arguments", "as", "async", "await", "break", "case", "catch", "class", "const", "continue", "debugger", "default",
   "delete", "do", "else", "enum", "eval", "export", "extends", "false", "finally", "for", "from", "function", "get",
   "if", "implements", "import", "in", "instanceof", "interface", "let", "new", "null", "of", "package", "private",
   "protected", "public", "return", "set", "static", "super", "switch", "this", "throw", "true", "try", "typeof",
   "undefined", "var", "void", "while", "with", "yield", "NaN", "Infinity"]

/-- The modules of Node's own. A package named as one would be hidden by it. -/
def nodeModules : List String :=
  ["assert", "async_hooks", "buffer", "child_process", "cluster", "console", "constants", "crypto", "dgram",
   "diagnostics_channel", "dns", "domain", "events", "fs", "http", "http2", "https", "inspector", "module", "net",
   "os", "path", "perf_hooks", "process", "punycode", "querystring", "readline", "repl", "sea", "sqlite", "stream",
   "string_decoder", "sys", "test", "timers", "tls", "trace_events", "tty", "url", "util", "v8", "vm", "wasi",
   "worker_threads", "zlib", "node_modules", "favicon.ico"]

/-- `split_text` as `split-text`: a file's name, and a package's. A name that starts with a digit gets `n` before it. -/
def kebab (name : String) : String :=
  let s := "-".intercalate ((nameWords name).map String.toLower)
  if (s.toList.head?.map Char.isDigit).getD true then "n" ++ s else s

/-- `split-text` as `splitText`: a function's name, a field's and a local's. -/
def lowerCamel (name : String) : String :=
  match nameWords name with
  | [] => "n"
  | w :: rest =>
    let s := w.toLower ++ String.join (rest.map String.capitalize)
    if (s.toList.head?.map Char.isDigit).getD true then "n" ++ s else s

end Emit.Js
