/-! A file of a package, as every language's generator gives it. -/
namespace Emit

structure File where
  path : String
  content : String
  /-- Whether the file is made once and then left alone: a body, which is the reader's to write. Its language says. -/
  once : Bool := false
  deriving Repr, BEq

end Emit
