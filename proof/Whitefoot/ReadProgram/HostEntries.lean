module

public import Whitefoot.Rows
public import Whitefoot.RelMeaning
public import Whitefoot.StateSetting

@[expose] public section

namespace Kernel.MemberEntry

/-- Evaluate just one operand, retaining the check of its passing mode. -/
def readHostAtom (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (store : Store)
    (p : String × PassMode) (atom : Tree) : Option Held :=
  let row : Row SourcePt := withAtom prm src act scope fuel atom fun v =>
    withPassed [p] [v] fun args => .finish (.call pt args [] pt)
  match execRow {} row store [] with
  | .ok _ _ (.call _ ((_, v) :: _) _ _) => some v
  | _ => none

variable {σ : StateSetting}

/-- Keep the signature order, omitting only failed individual readings. -/
def readHostEntries (sig : EntrySig σ) (t : CallTarget) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (scope : List (String × String)) (fuel : Nat) (store : Store)
    (args : List (Option String × Tree)) : List (RootEntry σ.toRelSetting) :=
  ((sig.params.zip t.params).zip args).filterMap fun (((x, ty, _), p), _, atom) =>
    (readHostAtom prm src pt act scope fuel store p atom).map fun v => ⟨x, .binding act x, v, ty⟩

end Kernel.MemberEntry
