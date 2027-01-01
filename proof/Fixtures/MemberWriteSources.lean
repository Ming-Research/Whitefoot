import Fixtures.WriteJoint
import Whitefoot.CallProof.MemberWriteTypes

/-! # The general writer proof and the source premise on recorded runs [PAR-1, PAR-4]

`recorded_writers` applies the writer theorem to a recorded run. The frame,
layer and launch facts are its hypotheses. Its conclusion is computed apart
from it on the runs of `afterLoop` and of `twice`, for the member that wrote
and for the sibling.

A member that sets a struct whole before it sets a field meets the source
premise. The run, the operand, the selected place and the turn of the launch
are computed. The declared type of the struct and the type of its root are
hypotheses of `source_at_launch`. -/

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

end

/-- A covering write of `y` after the launch refuses every strand that `y`
is not below. -/
theorem other_writer_refused {ms : Nat → Machine SourcePt} {j i h t n : Nat} {y z : StrandId} {x : ActId}
    {a b : Access} (after : j < i) (prior : Precedes i h t n) (first : indexedWrite ms i h y x b = true)
    (covers : b.place.covers a.place = true) (beside : z.isPrefixOf y = false) :
    ¬ CoverWriters ms j t n z a := by
  intro writers
  obtain ⟨made, write⟩ := indexedWrite_sound first
  have below := (writers i h y x b after prior made write covers).2
  rw [List.isPrefixOf_iff_prefix.mpr below] at beside
  cases beside

/-- The launch at `[4]` in a recorded run, its call, the assignment beside
it, and each write of the call to `dst`. -/
structure RecordedCall where
  ms : Nat → Machine SourcePt
  j : Nat
  y : StrandId
  sibling : StrandId
  hits : List (Nat × Nat × ActId × Access)

def recordedCall (program : Program) : Option RecordedCall := do
  let c := startOf program
  let steps ← traceOf c (fun _ k => k - 1) fuel (Machine.start c)
  let ms := machines (Machine.start c) steps
  let last ← steps.getLast?
  let (key, point) ← last.post.launches.find? fun (_, pt) => pt.pos == [4]
  let group := last.post.members.filter fun (_, k) => (k.origin, k.site) == key
  let (y, k) ← group.find? fun (_, k) => k.index == 0
  let (sibling, _) ← group.find? fun (_, k) => k.index == 1
  let (_, j) ← steps.zipIdx.find? fun (e, _) =>
    e.post.members.contains (y, k) && !e.pre.members.contains (y, k)
  let g ← rowFrame? (ms j) (.strand k.origin)
  guard (g.point == point && k.taken)
  let hits := (List.range steps.length).flatMap fun t =>
    (stepAccesses (ms t) (ms (t + 1))).zipIdx.filterMap fun ((z, a), n) => do
      guard (j < t && a.kind == .write && z == y && a.place == Place.binding ([], 0) (binderName "dst" [1]))
      let x ← ((ms t).strand? z).bind (·.actor)
      return (t, n, x, a)
  return { ms, j, y, sibling, hits }

-- Every write to `dst` has only writers of the call before it. The second
-- write of `twice` has an earlier write above it, and with the sibling in
-- place of the call `checkWriters` alone fails there. Before a first write
-- there is none, so the attribution says nothing about the sibling.
#eval show IO Unit from do
  for (program, count) in [(afterLoop, 1), (twice, 2)] do
    let some R := recordedCall program | throw <| IO.userError s!"{program.name}: no recorded launch"
    expect s!"{program.name}: the writes" (R.hits.map fun (t, n, x, a) => indexedWrite R.ms t n R.y x a)
      (List.replicate count true)
    expect s!"{program.name}: the call" (R.hits.map fun (t, n, _, a) => checkWriters R.ms R.j t n R.y a)
      (List.replicate count true)
    expect s!"{program.name}: the sibling" (R.hits.map fun (t, n, _, a) => checkWriters R.ms R.j t n R.sibling a)
      ([true, false].take count)
    -- The premises of `other_writer_refused` for the two writes.
    if let [(i, _, _, b), (t, _, _, a)] := R.hits then
      expect s!"{program.name}: the refusal"
        (decide (R.j < i), decide (i < t), b.place.covers a.place, R.sibling.isPrefixOf R.y)
        (true, true, true, false)

/-- Every strict part of the place above it holds a value, and the place has
a parent with room for it: the store part of `PositionBasis`. -/
def standsAt (m : Machine SourcePt) (q : Place) : Bool :=
  (List.range q.path.length).all (fun i => m.store.holds ⟨q.root, q.path.take i⟩) && lastPart m.store q

/-- A place that does not stand has no basis, whatever the types are. -/
theorem no_basis {T : Type} {rootTy : Machine SourcePt → Root → Option T} {typeOf : SitePlace → Option T}
    {corresponds : Machine SourcePt → SitePlace → Place → Prop} {m : Machine SourcePt} {key : SitePlace}
    {q : Place} (bad : standsAt m q = false) : ¬ PositionBasis rootTy typeOf corresponds m key q := by
  rintro ⟨parents, final, _⟩
  have ok : standsAt m q = true := Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun i mem => parents i (List.mem_range.mp mem), final⟩
  rw [bad] at ok
  cases ok

/-- The operand that the assignment at a position writes. -/
def assignedAt (ctx : MemberCtx) (pos : SPos) : Option (Option ResolvedPlace) :=
  match ctx.stmt? pos with
  | some (.node prod (s :: target :: rest)) =>
    if prod = "set_stmt" ∧ ownKinds .function (.node prod (s :: target :: rest)) = some [.write] then
      (ctx.placesAt pos target (!callsOut ctx.prm ctx.src (.node prod (s :: target :: rest))))[0]?
    else none
  | _ => none

theorem assignedAt_sound {ctx : MemberCtx} {pos : SPos} {q : Option ResolvedPlace}
    (found : assignedAt ctx pos = some q) :
    ∃ stmt, ctx.stmt? pos = some stmt ∧ WriteSyntax ctx pos stmt .own q := by
  unfold assignedAt at found
  split at found
  · rename_i prod s target rest stmt
    split at found
    · rename_i ok
      obtain ⟨rfl, kind⟩ := ok
      exact ⟨_, stmt, .assignment kind found⟩
    · cases found
  · cases found

/-- The operand of a whole move, and nothing for another expression. -/
def wholeMove (ctx : MemberCtx) (pos : SPos) (bound : Nat) (x : Nat × Tree) : Option (Option ResolvedPlace) :=
  match x.2 with
  | .node prod [.leaf m, t] =>
    if prod = "atom" ∧ ownKinds .function (.node prod [.leaf m, t]) = some [.write] ∧ t.kids.length = 1 ∧
        x.1 < bound then
      (ctx.placesAt pos t true)[0]?
    else none
  | _ => none

/-- The first binding moved whole below the statement at a position. -/
def movedAt (ctx : MemberCtx) (pos : SPos) : Option (Option ResolvedPlace) :=
  match ctx.stmt? pos with
  | some stmt =>
    (WriteOperands.evaluatedBelow ctx pos 40 stmt).findSome? (wholeMove ctx pos ((stmt.tokens.length + 1) * 128))
  | none => none

theorem movedAt_sound {ctx : MemberCtx} {pos : SPos} {q : Option ResolvedPlace}
    (found : movedAt ctx pos = some q) :
    ∃ stmt, ctx.stmt? pos = some stmt ∧ WriteSyntax ctx pos stmt .consumed q := by
  unfold movedAt at found
  split at found
  · rename_i stmt lookup
    obtain ⟨x, mem, here⟩ := List.exists_of_findSome?_eq_some found
    have path := WriteOperands.evaluatedBelow_sound _ _ _ mem
    unfold wholeMove at here
    split at here
    · rename_i prod m t leaf
      split at here
      · rename_i ok
        obtain ⟨rfl, kind, whole, bound⟩ := ok
        rw [leaf] at path
        exact ⟨stmt, lookup, .nested path bound (.moved kind whole here)⟩
      · cases here
    · cases here
  · cases found

/-- Everything `source_at_launch` reads of one write of a whole binding: the
statement that made it is of the member, and its operand has no offset and
selects the binding at the launch. -/
def sourceAt (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (j u m : Nat)
    (g : Frame SourcePt) (y z : StrandId) (k : MemberKey) (b : Access) (ctx : MemberCtx) (pos : SPos)
    (how : WriteManner) (q : ResolvedPlace) (owner : ActId) (name : String) (fuel : Nat) : Bool :=
  let key := ctx.name pos q
  (decide (b.place = Place.binding owner name) && !name.startsWith copyPrefix) &&
  (decide ((c.code.launchView g.point).member k.index = ctx.view) &&
    decide (pos ∈ ctx.member.positions ctx.f) && decide (q.place.root = .binding name) &&
    !ctx.inner.contains name && (ctx.cellOf q).isNone) &&
  (key.offsets.isEmpty && selectsPlace c (ms j) g key b.place &&
    (visitUntil c env y key fuel (ms (j + 1)) (seenAt y key.fn key.offsets (ms (j + 1)) [])).isSome) &&
  performedBy c ms g ctx.f.name pos u m z b how

/-- The premise of `write_at_launch` for that write, from the launch. The
types of the operand and of the root are given. -/
theorem source_at_launch {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p j u m : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {members : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt} {y z : StrandId} {k : MemberKey} {b : Access}
    {rootTy : Machine SourcePt → Root → Option String} {typeOf : SitePlace → Option String}
    {corresponds : Machine SourcePt → SitePlace → Place → Prop} {ty : String} {ctx : MemberCtx} {pos : SPos}
    {how : WriteManner} {q : ResolvedPlace} {owner : ActId} {name : String} {fuel : Nat}
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (written : ∃ stmt, ctx.stmt? pos = some stmt ∧ WriteSyntax ctx pos stmt how (some q))
    (ok : sourceAt c env ms j u m g y z k b ctx pos how q owner name fuel = true)
    (typed : typeOf (ctx.name pos q) = some ty) (read : rootTy (ms j) b.place.root = some ty) :
    OrdinaryRun c (siteReading c env) typeOf rootTy corresponds ms j j u m z st cells g k b := by
  simp only [sourceAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨place, plainName⟩, ⟨⟨⟨view, listed⟩, root⟩, external⟩, cell⟩,
    ⟨noOffsets, selects⟩, visit⟩, ran⟩ := ok
  obtain ⟨stmt, lookup, syntax_⟩ := written
  obtain ⟨before, after, positions⟩ := List.append_of_mem listed
  obtain ⟨sel, base, stands, selected, reached, chosen⟩ := selectsPlace_sound (env := env) selects
  have value := visited_value run L noOffsets visit
  have plain : ¬ CopyRoot b.place.root := by
    rintro ⟨owner', i, eq⟩
    rw [place] at eq
    exact Segments.notCopy (a' := owner') plainName i eq
  have path : b.place.path = [] := by rw [place]; rfl
  have original : (siteReading c env).place g.point g.act base = b.place := chosen
  have basis : PositionBasis rootTy typeOf corresponds (ms j) (ctx.name pos q) b.place := by
    refine ⟨?_, ?_, ty, read, .inl ⟨path, typed⟩⟩
    · intro l less
      rw [path] at less
      exact absurd less (Nat.not_lt_zero _)
    · simp [lastPart, path]
  refine ⟨ctx, pos, before, after, stmt, how, some q, view, positions, lookup, syntax_,
    .inl (performedBy_sound ran), ?_, ?_⟩
  · intro r x' some_ named
    cases some_
    rw [root] at named
    cases named
    exact external
  · intro key at_
    have keyEq : key = ctx.name pos q := by
      simpa [regionAccess, MemberCtx.access, cell] using at_.symm
    subst keyEq
    refine ⟨_, fun _ => 0, sel, base, [], rfl, value, stands, selected, reached, ?_⟩
    refine ⟨.inl ⟨?_, plain⟩, fun _ => ?_⟩
    · rw [original, place]
      rfl
    · rw [ite_eq_left (show j = j from rfl), original]
      exact basis

/-- The member has not completed in a turn between the two. -/
def openUntil (c : Started SiteCode) (ms : Nat → Machine SourcePt) (w : MemberAt) (y : StrandId)
    (j t : Nat) : Bool :=
  (List.range t).all fun i => if j < i then !completesAt c ms w y i else true

/-- The type walk then starts at the launch. -/
theorem openUntil_sound {c : Started SiteCode} {ms : Nat → Machine SourcePt} {w : MemberAt} {y : StrandId}
    {j t d : Nat} {r : Root} {first : SourcePt} (ok : openUntil c ms w y j t = true)
    (inside : first.inside = some w)
    (last : LastCompleted (RootInstallation ms y r fun i _ _ _ _ => MemberCompletes c ms first y i) j t d) :
    d = j := by
  rcases last.source with eq | ⟨_, _, _, _, _, _, _, _, _, w', at_, _, completes⟩
  · exact eq
  cases Option.some.inj (inside.symm.trans at_)
  obtain ⟨⟨x, before, open_⟩, X, after, done⟩ := completes
  rcases Nat.eq_or_lt_of_le last.start with eq | less
  · exact eq.symm
  have here := List.all_eq_true.mp ok d (List.mem_range.mpr last.before)
  rw [ite_eq_left less] at here
  have closed : completedNow c w x = false := by
    cases now : completedNow c w x with
    | false => rfl
    | true => exact absurd (completedNow_iff.mp now) open_
  simp [completesAt, before, after, closed, completedNow_iff.mpr done] at here

/-- The second member takes the struct out, sets it whole and then sets its
field. With `early` the struct is gone before the site. A call makes the
struct, since the site's reading types a binding by a call's result and not
by a construction, and without a type the site has no views. -/
def revived (early : Bool) : Program :=
  let taken := fun name => s!"let {name} = pass(old: move a);"
  { name := "a struct set whole before its field in one member"
    source := programOf (["nocopy struct Index {", "  value: u64;", "}", "",
      "fn make(v: u64) -> made: Index pure {", "  return Index(value: v);", "}", "",
      "fn pass(old: Index) -> made: Index pure {", "  return move old;", "}", "",
      "fn main() -> result: u64 pure {", "  let a = make(v: 1_u64);", "  let k = 0_u64;", "  let x = 0_u64;"] ++
      (if early then ["  " ++ taken "b"] else ["  set k = 0_u64;"]) ++ ["  set x = 5_u64;", "  if k == 0_u64 {"] ++
      (if early then ["    let c = 7_u64;"] else ["    " ++ taken "c"]) ++
      ["    set a = Index(value: 2_u64);", "    set a.value = 3_u64;", "  }", "  return x;", "}"])
    watch := []
    sites := some [{ fn := "main", first := [4], count := 2 }] }

/-- Its code, where the struct has its one field and the whole assignment
finds it moved out. Both are parameters of this example and not readings of
the source. The parameters of the other programs select no field and take
every target to hold a value. -/
def revivedCode (early : Bool) : SiteCode :=
  let code := (revived early).code
  { code with base := { code.base with params := { code.base.params with
      step := fun _ _ => some 0
      displaced := fun src pt act =>
        if pt.pos == [5, 0, 1] then some .vacant else code.base.params.displaced src pt act } } }

-- The field write has the whole assignment above it, and where the struct
-- is taken inside the member the move too. These are the shortest, and each
-- meets `sourceAt` by its own statement. Another statement, the operand of
-- the field assignment and another binding are refused. With `early` the
-- field has no basis at the launch (`no_basis`), so a premise for every
-- covering write could not hold.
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
    expect s!"{what}: no completion before" (openUntil L.c L.ms L.w L.y L.j t) true
    let some (_, k) := (L.ms (L.j + 1)).members.find? fun e => e.1 == L.y
      | throw <| IO.userError s!"{what}: no member"
    let source := fun (name : String) (pos : SPos) (how : WriteManner)
        (operand : Option (Option ResolvedPlace)) (e : Nat × Nat × StrandId × Access) =>
      match operand with
      | some (some q) => sourceAt L.c taking.unordered L.ms L.j e.1 e.2.1 L.g L.y e.2.2.1 k e.2.2.2 L.ctx pos how q
          L.g.act name 60
      | _ => false
    let (a', x') := (binderName "a" [0], binderName "x" [2])
    let (moved, assigned) := (movedAt L.ctx [5, 0, 0], assignedAt L.ctx [5, 0, 1])
    expect s!"{what}: the operands" (moved.isSome, assigned.isSome, (assignedAt L.ctx [5, 0, 2]).isSome)
      (!early, true, true)
    expect s!"{what}: the sources" (shortest.map fun e =>
        (source a' [5, 0, 0] .consumed moved e, source a' [5, 0, 1] .own assigned e))
      ((if early then [] else [(true, false)]) ++ [(false, true)])
    expect s!"{what}: other sources" (shortest.map fun e =>
        (source a' [5, 0, 1] .own (assignedAt L.ctx [5, 0, 2]) e, source x' [5, 0, 1] .own assigned e,
          source a' [5, 0, 1] .own (assignedAt L.ctx [4]) e))
      (shortest.map fun _ => (false, false, false))
    expect s!"{what}: the field at the launch" (standsAt start a.place) (!early)

-- PROBE
#eval show IO Unit from do
  let mut out : List String := []
  for early in [false, true] do
    let L ← IO.ofExcept (launchedOf (revivedCode early) [4] 1)
    let some (_, k) := (L.ms (L.j + 1)).members.find? fun e => e.1 == L.y
      | throw <| IO.userError s!"no member"
    for (pos, operand) in [([5, 0, 0], movedAt L.ctx [5, 0, 0]), ([5, 0, 1], assignedAt L.ctx [5, 0, 1]),
        ([5, 0, 2], assignedAt L.ctx [5, 0, 2]), ([4], assignedAt L.ctx [4])] do
      let some (some q) := operand | out := out ++ [s!"{early} {pos}: none {operand.isSome}"]; continue
      let key := L.ctx.name pos q
      let dest := Place.binding L.g.act (binderName "a" [0])
      let v := (L.c.code.launchView L.g.point).member k.index
      let first := seenAt L.y key.fn key.offsets (L.ms (L.j + 1)) []
      let visit := fun n => (visitUntil L.c taking.unordered L.y key n (L.ms (L.j + 1)) first).isSome
      let birth := (rowFrame? (L.ms (L.j + 1)) (.strand L.y)).map fun f => (f.point.pos, f.point.phase)
      out := out ++ [s!"{early} {pos}: view {decide (v = L.ctx.view)} sizes {v.accesses.length} {L.ctx.view.accesses.length} waits {v.mayWait} {L.ctx.view.mayWait} calls {v.calls.length} {L.ctx.view.calls.length} positions {L.ctx.member.positions L.ctx.f} root {decide (q.place.root = .binding (binderName "a" [0]))} inner {L.ctx.inner} cell {(L.ctx.cellOf q).isNone} offsets {key.offsets.length} selects {selectsPlace L.c (L.ms L.j) L.g key dest} atomic {inAtomicBody L.c.code.base.source L.g.point} visit {(List.range 60).find? visit} birth {birth} k {k.index}"]
  unless out.all fun l => (l.splitOn "view false").length == 1 do throw <| IO.userError ("\n".intercalate out)
-- END PROBE

#print axioms recorded_writers
#print axioms other_writer_refused
#print axioms no_basis
#print axioms assignedAt_sound
#print axioms movedAt_sound
#print axioms source_at_launch
#print axioms openUntil_sound

end MemberProbe.CopyCases
