import Emit.Java.Text
/-!
The provided interfaces in Java: the name of each one's method.
-/
namespace Emit.Java

/-- The method of `Provided` for an interface: `hash.sha256` is `hashSha256`. -/
def providedFn (name : String) : String := safe (memberCase name)

end Emit.Java
