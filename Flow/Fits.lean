import Flow.Typing
import Flow.World
/-!
What a world must keep for the first theorem to hold: it answers every call, with a value of the result type.
-/
namespace Flow

/-- The arguments have the parameters' types, in order. -/
inductive ParamsHave : List Value → Fields → Prop where
  | nil : ParamsHave [] .nil
  | cons : HasType v t → ParamsHave vs ps → ParamsHave (v :: vs) (.cons n t ps)

/-- The world answers within every signature: for arguments of the parameters' types it gives a value of the
result type, whenever that type has a value at all. Nothing is said of which value.

It is a class so that a theorem about every such world needn't pass the fact along by hand. -/
class World.Fits (w : World) : Prop where
  answers : ∀ (name : String) (params : Fields) (res : Ty) (args : List Value),
    ParamsHave args params → res.inhabited = true → ∃ v, w name params res args = some v ∧ HasType v res

end Flow
