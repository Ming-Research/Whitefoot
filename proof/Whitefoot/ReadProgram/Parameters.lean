module

public import Whitefoot.CallProof.KeyAnswers
public import Whitefoot.ReadProgram.Diagnostics
public import Whitefoot.ReadProgram.Targets
public import Whitefoot.SafetyPremises.Rows

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance parameterEq : DecidableEq Ty := Ty.decEq

theorem parameterLookup {α : Type} {xs : List (String × α)} {x : String} {v : α}
    (sep : xs.Pairwise fun p q => p.1 ≠ q.1) (mem : (x,v) ∈ xs) :
    xs.lookup x = some v := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨all, tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp mem with eq | rest
    · subst p; simp
    · have ne : x ≠ p.1 := (all _ rest).symm
      rw [List.lookup_cons]
      rw [show (x == p.1) = false by simp [ne]]
      exact ih tail rest

/-- A parameter overrides the local run table even when its declaration
says it is an ordinary reference. A missing signature leaves the original
table in place for a supplied definition. -/
def parameterTable (r : Parallel) (original : Nat → String → Option Bool)
    (i : Nat) (x : String) : Option Bool :=
  let name := r.mapping.name i
  let sig := (r.built.callable? name).bind (signatureOf r.built r.outer r.input.chapterSetting some)
  match sig with
  | none => original i x
  | some s =>
    match s.params.lookup x with
    | some (ty,true) =>
      if (s.ranges.lookup x).isSome then
        (r.input.chapterSetting.referent ty).map fun t => (r.input.chapterSetting.entryElement t).isSome
      else none
    | _ => original i x

theorem parameter_at (r : Parallel) (original : Nat → String → Option Bool)
    (i : Nat) (x : String) (sig : EntrySig r.input.chapterSetting) (ty rty : MT)
    (entry : (r.built.callable? (r.mapping.name i)).bind
      (signatureOf r.built r.outer r.input.chapterSetting some) = some sig)
    (found : sig.params.lookup x = some (ty,true))
    (referent : r.input.chapterSetting.referent ty = some rty) :
    parameterTable r original i x =
      if (sig.ranges.lookup x).isSome then some (r.input.chapterSetting.entryElement rty).isSome else none := by
  unfold parameterTable
  dsimp only
  rw [entry]
  dsimp only
  rw [found]
  simp only [referent]
  rfl

/-- Install the static maps, retaining the activation, object and launch
readings of the execution witness. -/
def staticMaps {g : Given} {std : Modules.DirId} (p : SourceProgram) (w : Witness (reader g std)) :
    Witness (reader g std) :=
  let r := project g p
  let bs := r.calls.points.bodies
  { w with
    views := r.mapping
    memberEnd := r.memberEnd
    inMember := r.inMember
    nodeOf := { w.nodeOf with node := r.code.nodeOf bs, memberEnd := r.code.memberEndNode bs }
    types := { w.types with runs := parameterTable r w.types.runs } }

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem member_maps (w : Witness (reader g std)) (pt : SourcePt) :
    let a := staticMaps p w
    let c := (reader g std).code p
    let bs := (project g p).calls.points.bodies
    a.memberEnd pt = c.memberEnd pt ∧ a.inMember pt = c.inMember bs pt ∧
    a.nodeOf pt = c.nodeOf bs pt ∧ a.nodeOf.memberEnd pt = c.memberEndNode bs pt :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- A member end of the reader's witness is one of the code, whatever marks the
execution witness brought. -/
theorem ends_are_code_ends (p : SourceProgram) (w : Witness (reader g std)) (env : Env)
    (start : EntryStart) (formed : start.Formed) :
    let c := (reader g std).started p start formed
    ∀ m s st f name, RunningFrame c env m s st f →
      ((staticMaps p w).realization p).memberEnd f.point = some name →
      c.code.memberEnd f.point = some name := by
  intro c m s st f name _ marked
  have same : ((staticMaps p w).realization p).memberEnd f.point = c.code.memberEnd f.point :=
    (member_maps w f.point).1
  rw [← same]
  exact marked

/-- Only the names in StateReading.keys and StateReading.entry are needed.
In particular this use is independent of the release table. -/
theorem parameterRuns (w : Witness (reader g std))
    (keys : ∀ f ∈ ((reader g std).source p).fns, (bindingRoots f).Nodup)
    (names : ∀ f ∈ ((reader g std).source p).fns, ∀ sig,
      ((reader g std).stateParams p).entry f = some sig → sig.params.map Prod.fst = f.params) :
    ParameterRunsRead (staticMaps p w) p := by
  intro f mem i b sig _ named _ entry k x t ty rty _ param referent
  have nd : (sig.params.map Prod.fst).Nodup := by
    rw [names f mem sig entry]
    exact (List.nodup_append.mp (keys f mem)).1
  have found := parameterLookup (List.pairwise_map.mp nd) (List.mem_of_getElem? param)
  let r := project g p
  change f.name = r.mapping.name i at named
  change (r.built.callable? f.name).bind (signatureOf r.built r.outer r.input.chapterSetting some) = some sig at entry
  rw [named] at entry
  have table : parameterTable r w.types.runs i x =
      if (sig.ranges.lookup x).isSome then some (((reader g std).setting p).entryElement rty).isSome else none := by
    exact parameter_at r w.types.runs i x sig ty rty entry found referent
  change parameterRunMatches _ _ _ (parameterTable r w.types.runs i x) = true
  rw [table]
  simp [parameterRunMatches]

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project

theorem alike {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (w : Witness (reader g std)) (ok : (reader g std).Accepts p) :
    let R := reader g std
    letI := R.bodyTypes p
    let a := staticMaps p w
    NodesAlike (R.cells p) (R.answers p) (R.functions p) (a.realization p) a.views a.nodeOf w.callVal := by
  letI := (reader g std).bodyTypes p
  refine ⟨fun _ _ _ h => site_node ok h, placed g std p, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro k j
    exact cells ok ((project g p).mapping.name k) j
  · intro pt k j f q _ fn
    exact answers (project g p) k j f fn q
  · intro k j
    exact raw ok ((project g p).mapping.name k) j

end Kernel.ReadProgram
