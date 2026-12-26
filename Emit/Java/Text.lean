import Emit.Words
/-! Java text: literals, the words Java keeps for itself, names in Java's cases, and indentation. -/
namespace Emit.Java

/-- Words Java won't take as a name, or takes only in some places: its keywords, its literals, `_`, and the words it
keeps where a type or a statement starts. -/
def javaKeywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default",
   "do", "double", "else", "enum", "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import",
   "instanceof", "int", "interface", "long", "native", "new", "package", "private", "protected", "public", "return",
   "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient", "try",
   "void", "volatile", "while", "true", "false", "null", "_", "var", "yield", "record", "sealed", "permits", "when"]

/-- Every type of `java.lang` in Java 21. Java reads each without an import, so a class of the package with one of
these names would take its place in every file of the package. -/
def javaLang : List String :=
  ["AbstractMethodError", "Appendable", "ArithmeticException", "ArrayIndexOutOfBoundsException", "ArrayStoreException",
   "AssertionError", "AutoCloseable", "Boolean", "BootstrapMethodError", "Byte", "CharSequence", "Character", "Class",
   "ClassCastException", "ClassCircularityError", "ClassFormatError", "ClassLoader", "ClassNotFoundException", "ClassValue",
   "CloneNotSupportedException", "Cloneable", "Comparable", "Deprecated", "Double", "Enum",
   "EnumConstantNotPresentException", "Error", "Exception", "ExceptionInInitializerError", "Float", "FunctionalInterface",
   "IllegalAccessError", "IllegalAccessException", "IllegalArgumentException", "IllegalCallerException",
   "IllegalMonitorStateException", "IllegalStateException", "IllegalThreadStateException", "IncompatibleClassChangeError",
   "IndexOutOfBoundsException", "InheritableThreadLocal", "InstantiationError", "InstantiationException", "Integer",
   "InternalError", "InterruptedException", "Iterable", "LayerInstantiationException", "LinkageError", "Long",
   "MatchException", "Math", "Module", "ModuleLayer", "NegativeArraySizeException", "NoClassDefFoundError",
   "NoSuchFieldError", "NoSuchFieldException", "NoSuchMethodError", "NoSuchMethodException", "NullPointerException",
   "Number", "NumberFormatException", "Object", "OutOfMemoryError", "Override", "Package", "Process", "ProcessBuilder",
   "ProcessHandle", "Readable", "Record", "ReflectiveOperationException", "Runnable", "Runtime", "RuntimeException",
   "RuntimePermission", "SafeVarargs", "ScopedValue", "SecurityException", "SecurityManager", "Short",
   "StackOverflowError", "StackTraceElement", "StackWalker", "StrictMath", "String", "StringBuffer", "StringBuilder",
   "StringIndexOutOfBoundsException", "StringTemplate", "SuppressWarnings", "System", "Thread", "ThreadDeath",
   "ThreadGroup", "ThreadLocal", "Throwable", "TypeNotPresentException", "UnknownError", "UnsatisfiedLinkError",
   "UnsupportedClassVersionError", "UnsupportedOperationException", "VerifyError", "VirtualMachineError", "Void",
   "WrongThreadException"]

/-- Names of `java.lang`, of what the generated code imports, and of the classes every package holds. A type from a
flow may not take one over. -/
def javaTypes : List String :=
  javaLang ++ [
   "BigDecimal", "BigInteger", "Instant", "LocalDate", "LocalTime", "ArrayList", "HashMap", "LinkedHashMap", "List",
   "Map", "Objects", "Optional", "Set", "UUID",
   "Bytes", "Case", "ContractBroken", "Duration", "Json", "NoAnswer", "Ops", "Order", "Rest", "Scalars", "Step", "Uri",
   "Wire", "Codec", "Provided", "Standard", "Contracts", "Exports", "Supplied", "State", "Fixtures", "Given",
   "Test", "TestFactory", "DynamicTest", "Stream", "Assertions", "ReadsTest", "ScalarsTest", "ProvidedTest", "BodiesTest", "RuntimeTest",
   "ExportsTest"]

/-- What a generated class imports, when its text names one: the package's runtime, then Java's own library. -/
def runtimeTypes : List String :=
  ["Bytes", "Case", "ContractBroken", "Duration", "Json", "NoAnswer", "Ops", "Order", "Rest", "Scalars", "Step", "Uri", "Wire"]

def libraryTypes : List (String × String) :=
  [("BigDecimal", "java.math"), ("BigInteger", "java.math"), ("Instant", "java.time"), ("LocalDate", "java.time"),
   ("LocalTime", "java.time"), ("ArrayList", "java.util"), ("HashMap", "java.util"), ("LinkedHashMap", "java.util"),
   ("List", "java.util"), ("Map", "java.util"), ("Objects", "java.util"), ("Optional", "java.util"), ("Set", "java.util"),
   ("UUID", "java.util")]

private def hexDigits : List Char := "0123456789abcdef".toList

private def hexOf (n width : Nat) : String :=
  String.ofList ((List.range width).map (fun i => hexDigits.getD ((n >>> (4 * (width - 1 - i))) % 16) '0'))

private def octalOf (n : Nat) : String := String.ofList ((List.range 3).map (fun i => hexDigits.getD ((n >>> (3 * (2 - i))) % 8) '0'))

/-- A Java string literal that holds exactly `s`. Everything outside printable ASCII is escaped, so the file is the
same bytes whatever reads it. A character beyond U+FFFF is its two halves, as Java holds it. A control character is
written in octal: Java reads `\u000a` as a line's end before it reads the literal. -/
def javaString (s : String) : String :=
  let one (c : Char) : String :=
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if c.toNat ≥ 32 && c.toNat < 127 then String.ofList [c]
    else if c.toNat < 256 then "\\" ++ octalOf c.toNat
    else if c.toNat < 0x10000 then "\\u" ++ hexOf c.toNat 4
    else
      let v := c.toNat - 0x10000
      "\\u" ++ hexOf (0xD800 + v / 0x400) 4 ++ "\\u" ++ hexOf (0xDC00 + v % 0x400) 4
  "\"" ++ String.join (s.toList.map one) ++ "\""

/-- Each line moved in by one level. An empty line stays empty. -/
def indent (lines : List String) : List String := lines.map (fun l => if l.isEmpty then l else "    " ++ l)

/-- The name with `_` after it when Java keeps the word for itself. -/
def safe (name : String) : String := if javaKeywords.contains name then name ++ "_" else name

/-- The words of a name, of ASCII letters and digits alone: Java takes other letters in a name, and a reader's
keyboard may not. A letter outside ASCII parts words, as a hyphen does. -/
def asciiWords (name : String) : List String :=
  nameWords (String.ofList (name.toList.map (fun c => if c.toNat < 128 then c else '-')))

/-- `split-text` as `SplitText`: a class. A name with no letter or digit is `X`, and one that starts with a digit
gets `N` before it. -/
def classCase (name : String) : String :=
  let s := String.join ((asciiWords name).map String.capitalize)
  if s.isEmpty then "X" else if (s.toList.head?.map Char.isDigit).getD false then "N" ++ s else s

/-- `split-text` as `splitText`: a method, a field or a variable. A word all in capitals is put in small letters, so
`ID` is `id`. -/
def memberCase (name : String) : String :=
  let small := fun (w : String) => if w.toList.all (fun c => !c.isLower) then w.toLower else w.decapitalize
  let s := match asciiWords name with
    | [] => "x"
    | w :: rest => small w ++ String.join (rest.map String.capitalize)
  if (s.toList.head?.map Char.isDigit).getD false then "n" ++ s else s

/-- `SplitText` as `SPLIT_TEXT`: a constant. -/
def constantCase (name : String) : String :=
  let s := "_".intercalate ((asciiWords name).map String.toUpper)
  if s.isEmpty then "X" else if (s.toList.head?.map Char.isDigit).getD false then "N" ++ s else s

/-- A package's segment for a name: its small letters and digits. -/
def segmentCase (name : String) : String :=
  let s := String.join ((asciiWords name).map String.toLower)
  let s := if s.isEmpty then "x" else if (s.toList.head?.map Char.isDigit).getD false then "n" ++ s else s
  if javaKeywords.contains s then s ++ "flow" else s

/-- Each wanted name, or that with a number after it where an earlier one took it, or `taken` has it. -/
def apart (wanted : List String) (taken : List String := []) : List String :=
  (wanted.foldl (fun (acc : List String × List String) w =>
    let pick := (([w] ++ (List.range 1000).map (fun i => s!"{w}{i + 2}")).find? (fun c => !acc.2.contains c)).getD w
    (acc.1 ++ [pick], pick :: acc.2)) ([], taken)).1

/-- A text as it can stand inside a comment, on one line: nothing in it ends the comment, starts an escape Java
would read, or is a character a reader can't see. -/
def docText (s : String) : String :=
  let one (c : Char) : String :=
    if c == '\\' then "/" else if c == '*' then "x" else if c == '@' then "(at)" else if c == '<' then "(" else if c == '>' then ")"
    else if c == '&' then "+" else if c.toNat < 32 || c.toNat == 127 then " " else c.toString
  let words := (s.toList.foldl (fun (acc : List (List Char)) c =>
    if c.isWhitespace then [] :: acc else match acc with
      | w :: rest => (c :: w) :: rest
      | [] => [[c]]) [[]]).reverse.map List.reverse |>.filter (!·.isEmpty)
  " ".intercalate (words.map (fun w => String.join (w.map one)))

/-- A direction's prose as it can stand inside a comment, on one line. It is kept as it was written, but for what
would end the comment, or start an escape that Java reads even there: `*/` and a backslash before `u` are each parted
by a space, and a character a reader can't see is a space. -/
def docProse (s : String) : String :=
  let seen := String.ofList (s.toList.map (fun c => if c.toNat < 32 || c.toNat == 127 then ' ' else c))
  let words := (seen.splitOn " ").filter (!·.isEmpty)
  ((" ".intercalate words).replace "*/" "* /").replace "\\u" "\\ u"

/-- The words of a text: each run of letters, digits and `_`. -/
def wordsIn (text : String) : List String :=
  let step (acc : List (List Char)) (c : Char) : List (List Char) :=
    if c.isAlphanum || c == '_' then
      match acc with
      | w :: rest => (c :: w) :: rest
      | [] => [[c]]
    else [] :: acc
  ((text.toList.foldl step [[]]).filter (!·.isEmpty)).map (fun w => String.ofList w.reverse)

def sortedNames (names : List String) : List String := (names.toArray.qsort (· < ·)).toList.eraseDups

/-- A path's folders for a package: `flows.fadingecho` is `flows/fadingecho`. -/
def packagePath (package : String) : String := package.replace "." "/"

/-- The `import` lines a class's text needs: each class of the package's runtime, and of Java's library, that the
text names. `more` are whole names to import beside. -/
def importsFor (package : String) (body : String) (more : List String := []) : List String :=
  let words := wordsIn body
  sortedNames ((runtimeTypes.filter words.contains).map (fun n => s!"import {package}.runtime.{n};")
    ++ (libraryTypes.filter (fun (n, _) => words.contains n)).map (fun (n, p) => s!"import {p}.{n};")
    ++ more.map (fun n => s!"import {n};"))

end Emit.Java
