/-! Python text: literals, names Python keeps for itself, and indentation. -/
namespace Emit

/-- Words Python won't take as a name. -/
def pyKeywords : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del",
   "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal",
   "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "match", "case", "type", "_"]

/-- Names the generated code uses for itself, which a name from a flow may not take over. -/
def pyBuiltins : List String :=
  ["len", "list", "str", "int", "bool", "all", "any", "sum", "sorted", "range", "isinstance", "dict", "set", "tuple",
   "abs", "min", "max", "zip", "enumerate", "chr", "ord", "frozenset",
   "reversed", "input", "output", "out", "edges", "rest", "self", "dataclass", "annotations", "Any", "bytes", "float",
   "Callable", "typing"]

/-- Every function `_runtime.py` may hold, so that no name from a flow takes one's place. -/
def runtimeNames : List String :=
  ["default", "default_some", "split", "replace", "sliced", "index_of_text", "index_of", "upper", "lower",
   "parse_int", "get", "get_some", "first", "first_some", "last", "last_some", "distinct", "div", "mod", "lookup",
   "lookup_some", "put", "removed", "values", "json_get", "json_at", "as_text", "as_int", "as_bool", "as_list",
   "json_of", "add_days", "year_of", "month_of", "day_of", "weekday_of", "hour_of", "minute_of", "second_of",
   "nanosecond_of", "date_of", "time_of", "instant_of", "add_duration", "seconds", "nanoseconds", "parse_date",
   "parse_time", "parse_instant", "parse_duration", "parse_uuid", "parse_uri", "from_hex", "to_base64",
   "from_base64", "round_decimal", "divide", "to_decimal", "parse_decimal", "to_int8", "to_int16", "to_int32",
   "to_int64", "to_uint8", "to_uint16", "to_uint32", "to_uint64"]

/-- Names a module of the package has at its top, which a node's function may not take. -/
def moduleNames : List String :=
  pyKeywords ++ pyBuiltins ++ runtimeNames ++ ["run", "codec", "types", "json", "sys", "re", "unittest",
    "state", "step", "next_input", "output", "edges", "rest", "supplied", "provided", "bodies", "results", "it"]

/-- The modules of Python 3.12's standard library. A package named as one would hide it, or be hidden by it. -/
def stdlibModules : List String :=
  ["abc", "aifc", "antigravity", "argparse", "array", "ast", "asyncio", "atexit", "audioop", "base64", "bdb",
   "binascii", "bisect", "builtins", "bz2", "cProfile", "calendar", "cgi", "cgitb", "chunk", "cmath", "cmd",
   "code", "codecs", "codeop", "collections", "colorsys", "compileall", "concurrent", "configparser",
   "contextlib", "contextvars", "copy", "copyreg", "crypt", "csv", "ctypes", "curses", "dataclasses",
   "datetime", "dbm", "decimal", "difflib", "dis", "doctest", "email", "encodings", "ensurepip", "enum",
   "errno", "faulthandler", "fcntl", "filecmp", "fileinput", "fnmatch", "fractions", "ftplib", "functools",
   "gc", "genericpath", "getopt", "getpass", "gettext", "glob", "graphlib", "grp", "gzip", "hashlib", "heapq",
   "hmac", "html", "http", "idlelib", "imaplib", "imghdr", "importlib", "inspect", "io", "ipaddress",
   "itertools", "json", "keyword", "lib2to3", "linecache", "locale", "logging", "lzma", "mailbox", "mailcap",
   "marshal", "math", "mimetypes", "mmap", "modulefinder", "msilib", "msvcrt", "multiprocessing", "netrc",
   "nis", "nntplib", "nt", "ntpath", "nturl2path", "numbers", "opcode", "operator", "optparse", "os",
   "ossaudiodev", "pathlib", "pdb", "pickle", "pickletools", "pipes", "pkgutil", "platform", "plistlib",
   "poplib", "posix", "posixpath", "pprint", "profile", "pstats", "pty", "pwd", "py_compile", "pyclbr",
   "pydoc", "pydoc_data", "pyexpat", "queue", "quopri", "random", "re", "readline", "reprlib", "resource",
   "rlcompleter", "runpy", "sched", "secrets", "select", "selectors", "shelve", "shlex", "shutil", "signal",
   "site", "smtplib", "sndhdr", "socket", "socketserver", "spwd", "sqlite3", "sre_compile", "sre_constants",
   "sre_parse", "ssl", "stat", "statistics", "string", "stringprep", "struct", "subprocess", "sunau",
   "symtable", "sys", "sysconfig", "syslog", "tabnanny", "tarfile", "telnetlib", "tempfile", "termios",
   "textwrap", "this", "threading", "time", "timeit", "tkinter", "token", "tokenize", "tomllib", "trace",
   "traceback", "tracemalloc", "tty", "turtle", "turtledemo", "types", "typing", "unicodedata", "unittest",
   "urllib", "uu", "uuid", "venv", "warnings", "wave", "weakref", "webbrowser", "winreg", "winsound",
   "wsgiref", "xdrlib", "xml", "xmlrpc", "zipapp", "zipfile", "zipimport", "zlib", "zoneinfo"]

private def hexDigits : List Char := "0123456789abcdef".toList

private def hexOf (n width : Nat) : String :=
  String.ofList ((List.range width).map (fun i => hexDigits.getD ((n >>> (4 * (width - 1 - i))) % 16) '0'))

/-- A Python string literal that holds exactly `s`. Everything outside printable ASCII is escaped, so the file is
the same bytes whatever reads it. -/
def pyString (s : String) : String :=
  let one (c : Char) : String :=
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if c.toNat ≥ 32 && c.toNat < 127 then String.ofList [c]
    else if c.toNat < 0x10000 then "\\u" ++ hexOf c.toNat 4
    else "\\U" ++ hexOf c.toNat 8
  "\"" ++ String.join (s.toList.map one) ++ "\""

/-- Each line moved in by one level. An empty line stays empty. -/
def indent (lines : List String) : List String := lines.map (fun l => if l.isEmpty then l else "    " ++ l)

/-- The words of a name: split where it isn't a letter or digit, and before a capital that follows a small letter. -/
def nameWords (name : String) : List String :=
  let step (acc : List (List Char)) (c : Char) : List (List Char) :=
    if !(c.isAlphanum) then [] :: acc
    else match acc with
      | [] => [[c]]
      | w :: rest =>
        if c.isUpper && (w.head?.map Char.isLower).getD false then [c] :: w :: rest
        else (c :: w) :: rest
  ((name.toList.foldl step []).map (fun w => String.ofList w.reverse)).reverse.filter (!·.isEmpty)

/-- `split-text` as `split_text`. A name that starts with a digit gets `n` before it. -/
def snake (name : String) : String :=
  let s := "_".intercalate ((nameWords name).map String.toLower)
  if (s.toList.head?.map Char.isDigit).getD true then "n" ++ s else s

/-- `split-text` as `SplitText`. -/
def camel (name : String) : String :=
  let s := String.join ((nameWords name).map String.capitalize)
  if (s.toList.head?.map Char.isDigit).getD true then "N" ++ s else s

/-- The name with `_` after it when Python keeps the word for itself. -/
def safe (name : String) : String := if pyKeywords.contains name then name ++ "_" else name

/-- Each wanted name, or that with a number after it where an earlier one took it. -/
def distinct (wanted : List String) (taken : List String := []) : List String :=
  (wanted.foldl (fun (acc : List String × List String) w =>
    let pick := (([w] ++ (List.range 1000).map (fun i => s!"{w}_{i + 2}")).find? (fun c => !acc.2.contains c)).getD w
    (acc.1 ++ [pick], pick :: acc.2)) ([], taken)).1

/-- A text as it can stand inside a docstring. -/
def docText (s : String) : String :=
  " ".intercalate ((((s.replace "\\" "/").replace "\"" "'").replace "\n" " ").splitOn " " |>.filter (· != ""))

/-- Prose as it can stand inside a docstring and be read back by Python: on one line, with each backslash and quote
escaped, and anything that isn't printable written as an escape. -/
def docProse (s : String) : String :=
  let one (c : Char) : String :=
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c.toNat < 32 || c.toNat == 127 then "\\x" ++ hexOf c.toNat 2
    else c.toString
  -- Words, parted wherever there is white space of any kind.
  let words := (s.toList.foldl (fun (acc : List (List Char)) c =>
    if c.isWhitespace then [] :: acc else match acc with
      | w :: rest => (c :: w) :: rest
      | [] => [[c]]) [[]]).reverse.map List.reverse |>.filter (!·.isEmpty)
  " ".intercalate (words.map (fun w => String.join (w.map one)))

end Emit
