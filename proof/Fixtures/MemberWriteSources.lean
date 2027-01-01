import Fixtures.WriteJoint
import Whitefoot.CallProof.MemberWriteTypes

/-! # The general writer proof and the source premise on recorded runs [PAR-1, PAR-4]

The writer theorem is applied to the runs of `afterLoop` and of `twice`.
Its frame and layer inputs stay hypotheses, and it refuses a covering write
of a strand beside the member. A member that sets a struct whole before it
sets a field meets the premise about the start of the type walk. -/

namespace MemberProbe.CopyCases

open Kernel Kernel.CallProof DerivedSites

def startOf (program : Program) : Started SiteCode := ⟨program.code, {}, EntryStart.formed_empty⟩

section
variable {Q T : Type} [DecidableEq T] {r : Realization T SourcePt} {J : Judges Q}
  {view : LaunchReading SourcePt Q T} {steps : List Turn} {pick : Nat → Nat → Nat}

theorem recorded_writers (program : Program) (record : traceOf (startOf program) pick fuel
      (Machine.start (startOf program)) = some steps)
    (I : MemberInputs (startOf program) taking.unordered r J view
      (machines (Machine.start (startOf program)) steps) steps.length)
    {before : Array Event} {last : StrandId}
    (cut : TraceCut (machines (Machine.start (startOf program)) steps steps.length) before last)
    (end_ : MemberRows (startOf program) taking.unordered J view
      (machines (Machine.start (startOf program)) steps steps.length))
    {j t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {members : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt} {y s : StrandId} {k : MemberKey} {x : ActId} {a : Access}
    (L : MemberLaunch (startOf program) taking.unordered (machines (Machine.start (startOf program)) steps)
      steps.length j st g members cells next y k)
    (far : OutsideWrite (startOf program) taking.unordered (machines (Machine.start (startOf program)) steps)
      steps.length j t n s y x a)
    (layers : ∀ u, u ≤ t → ∀ h z w d, MadeAt (machines (Machine.start (startOf program)) steps) u h z w d →
      d.writes = true → ¬ OwnRelease (machines (Machine.start (startOf program)) steps u) z d →
      Layers (startOf program) taking.unordered view (machines (Machine.start (startOf program)) steps)
        steps.length u h z w d) :
    CoverWriters (machines (Machine.start (startOf program)) steps) j t n y a :=
  I.cover_writers (recordedRun record) cut end_ L far.after far.before far.made far.write far.program
    far.below far.far (far.root.imp_left fun ⟨act, name, root, _⟩ => ⟨act, name, root⟩) layers

/-- No covering write of another strand lies between the launch and the write. -/
theorem beside_refused {ms : Nat → Machine SourcePt} {j t n u h : Nat} {y z : StrandId} {w : ActId} {a d : Access}
    (writers : CoverWriters ms j t n y a) (after : j < u) (prior : Precedes u h t n) (made : MadeAt ms u h z w d)
    (write : d.writes = true) (beside : ¬ y <+: z) : d.place.covers a.place ≠ true :=
  fun cover => beside (writers u h z w d after prior made write cover).2

example := @recorded_writers (program := afterLoop)
example := @recorded_writers (program := twice)

end

/-- Every strict part of the place above it holds a value, and the place has
a parent with room for it: the store part of `PositionBasis`. -/
def standsAt (m : Machine SourcePt) (q : Place) : Bool :=
  (List.range q.path.length).all (fun i => m.store.holds ⟨q.root, q.path.take i⟩) && lastPart m.store q

theorem standsAt_sound {m : Machine SourcePt} {q : Place} (ok : standsAt m q = true) :
    (∀ i, i < q.path.length → m.store.holds ⟨q.root, q.path.take i⟩ = true) ∧ lastPart m.store q = true := by
  obtain ⟨parents, final⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun i lt => List.all_eq_true.mp parents i (List.mem_range.mpr lt), final⟩

/-- The second member takes the struct out, sets it whole and then sets its
field. With `early` the struct is gone before the site. -/
def revived (early : Bool) : Program :=
  let taken := fun name => s!"let {name} = pass(old: move a);"
  { name := "a struct set whole before its field in one member"
    source := programOf (["nocopy struct Index {", "  value: u64;", "}", "",
      "fn pass(old: Index) -> made: Index pure {", "  return move old;", "}", "",
      "fn main() -> result: u64 pure {", "  let a = Index(value: 1_u64);", "  let k = 0_u64;", "  let x = 0_u64;"] ++
      (if early then ["  " ++ taken "b"] else ["  set k = 0_u64;"]) ++ ["  set x = 5_u64;", "  if k == 0_u64 {"] ++
      (if early then ["    let c = 7_u64;"] else ["    " ++ taken "c"]) ++
      ["    set a = Index(value: 2_u64);", "    set a.value = 3_u64;", "  }", "  return x;", "}"])
    watch := []
    sites := some [{ fn := "main", first := [4], count := 2 }] }

/-- Its code, where the struct has its one field and the whole assignment
finds it moved out. The parameters of these programs otherwise select no
field and take every target to hold a value. -/
def revivedCode (early : Bool) : SiteCode :=
  let code := (revived early).code
  { code with base := { code.base with params := { code.base.params with
      step := fun _ _ => some 0
      displaced := fun src pt act =>
        if pt.pos == [5, 0, 1] then some .vacant else code.base.params.displaced src pt act } } }

-- The field write has the whole assignment above it. That one is the
-- shortest and stands at the launch, also where the field has no parent
-- there, so a premise for every covering write could not hold.
#eval show IO Unit from do
  for early in [false, true] do
    let L ← IO.ofExcept (launchedOf (revivedCode early) [4] 1)
    let start := L.ms L.j
    let found := L.writes (binderName "a" [0])
    let what := s!"early {early}"
    let some (t, n, _, a) := found.getLast? | throw <| IO.userError s!"{what}: no field write"
    expect s!"{what}: the statements" (found.map fun e =>
        (e.2.2.2.place.path, L.madeBy [5, 0, 0] .consumed e, L.madeBy [5, 0, 1] .own e,
          L.madeBy [5, 0, 2] .own e))
      ((if early then [] else [([], true, false, false)]) ++
        [([], false, true, false), ([0], false, false, true)])
    let covers := found.filter fun (u, m, _, b) => (u < t || (u == t && m ≤ n)) && b.place.covers a.place
    let least := (covers.map fun (_, _, _, b) => b.place.path.length).min?.getD 0
    let shortest := covers.filter fun (_, _, _, b) => b.place.path.length == least
    expect s!"{what}: the covering writes" (covers.length, shortest.length, least)
      (if early then (2, 1, 0) else (3, 2, 0))
    expect s!"{what}: the shortest at the launch" (shortest.all fun (_, _, _, b) => standsAt start b.place) true
    expect s!"{what}: the field at the launch" (standsAt start a.place) (!early)

#print axioms recorded_writers
#print axioms beside_refused
#print axioms standsAt_sound

end MemberProbe.CopyCases
