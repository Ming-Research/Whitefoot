module

public import Whitefoot.ReadProgram.Parallel.Defs

@[expose] public section


namespace Kernel.ReadProgram
variable {σ : StateSetting}

/-- The symbolic reader names offsets under the argument being evaluated.
The call reader names the capture at the index atom's source site. -/
structure IndexName where
  action : String
  capture : String
  site : Modules.Site

/-- Every nested subscript contributes an incoming action, even for a literal.
The referent step is removed before stepsActs starts numbering. -/
def offsetNames (value : Modules.AtomW → Option String) (acts : List (Act σ)) :
    Nat → String → Modules.AtomW → Option (List IndexName)
  | _, _, .lit .. => some []
  | 0, _, _ => none
  | n+1, name, a => do
    let steps := match a with
      | .read p | .move p | .borrow p => p.steps
      | .lit .. => []
    let steps := match steps with
      | .referent :: rest => rest
      | _ => steps
    let mut names := []
    for (step,j) in steps.zipIdx do
      if let .index atom := step then
        let key := s!"{name} offset {j}"
        guard (acts.any fun
          | .lit x .. | .read x .. => x == key
          | _ => false)
        let capture ← value atom
        let inner ← offsetNames value acts n key atom
        names := names ++ inner ++ [IndexName.mk key capture atom.site]
    return names

def Parallel.indexNames (r : Parallel) (body : FunctionReading) (j : Nat) (pt : SourcePt)
    (acts : List (Act σ)) (info : CallInfo σ) : Option (List IndexName) := do
  let f ← r.built.source.fn? pt.fn
  let recBody ← recordBody r.built f
  let (_,stmt) ← recBody.statement pt.pos
  let site ← body.sites.lookup j
  let call ← stmt.calls.find? (·.site == site)
  let (_,node,_) ← r.calls.points.callOccurrence pt
  guard (node == j)
  match r.calls.points.callUse recBody r.outer pt with
  | none => none
  | some use => do
    let groups ← info.values.mapM fun (formal,name) => do
      let atom ← call.args.lookup formal
      offsetNames use.places.value acts (acts.length + 1) name atom
    return groups.flatten

def translateIndex (names : List IndexName) : SStep → Option SStep
  | .index x => do
    let [a] := names.filter (·.action == x) | none
    return .index a.capture
  | s => some s

def translateAccess (names : List IndexName) (a : ValueAccess) : Option ValueAccess := do
  return { a with path := ← a.path.mapM (translateIndex names) }

theorem indexCorrespondence {names : List IndexName} {key : String} {step : SStep}
    (found : translateIndex names (.index key) = some step) :
    ∃ a, names.filter (·.action == key) = [a] ∧ step = .index a.capture := by
  rw [translateIndex] at found
  split at found
  · cases found
    exact ⟨_, by assumption, rfl⟩
  · cases found

end Kernel.ReadProgram
