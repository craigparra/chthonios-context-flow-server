import Emit.Words
/-! Java text: the words Java keeps for itself. -/
namespace Emit.Java

/-- Words Java won't take as a name, or takes only in some places: its keywords, its literals, `_`, and the words it
keeps where a type or a statement starts. -/
def javaKeywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default",
   "do", "double", "else", "enum", "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import",
   "instanceof", "int", "interface", "long", "native", "new", "package", "private", "protected", "public", "return",
   "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient", "try",
   "void", "volatile", "while", "true", "false", "null", "_", "var", "yield", "record", "sealed", "permits", "when"]

end Emit.Java
