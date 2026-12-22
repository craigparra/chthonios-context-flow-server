import Lean
/-!
What a stored proof may not hold. A proof is parsed as one term, `by` and its tactics, so it can't hold a command.
This list refuses the few things inside a term that run code, read a file or lift a limit. It guards the machine
the proof is checked on. It doesn't guard the result: the kernel does that, whatever the proof's text does.
-/
namespace Prove
open Lean

/-- Keywords that run code while a proof is elaborated, read a file into it, or change an option. -/
def refusedWords : List String :=
  ["run_tac", "run_cmd", "run_elab", "run_meta", "by_elab", "eval_expr", "native_decide", "bv_decide", "include_str",
   "include_bytes", "set_option", "unsafe", "implemented_by", "extern", "#eval", "#exit"]

/-- Names a proof has no use for: Lean's own machinery, and anything that reaches outside the program. -/
def refusedRoots : List Name := [`Lean, `IO, `System, `EIO, `BaseIO, `Task, `ST]

partial def lint (stx : Syntax) : Except String Unit :=
  match stx with
  | .atom _ word =>
    if refusedWords.contains word.trimAscii.toString then .error s!"a proof may not use {word.trimAscii}" else .ok ()
  | .ident _ _ name _ =>
    if refusedRoots.contains name.getRoot then .error s!"a proof may not name {name}"
    else if name == `native then .error "a proof may not use native evaluation"
    else .ok ()
  | .node _ _ args => args.forM lint
  | .missing => .ok ()

end Prove
