import Fixtures.MemberCopies
import Whitefoot.CallProof.WriteCalls
import Whitefoot.CallProof.WriteTransport

/-! # Ordered edges and covering writes of the member schedules [PAR-1] -/

namespace MemberProbe.CopyCases

open Kernel Kernel.CallProof

/-- The index counts transitions, with the initial machine at zero. -/
def machines (start : Machine SourcePt) : List Turn → Nat → Machine SourcePt
  | [], _ => start
  | _ :: _, 0 => start
  | edge :: rest, i + 1 => machines edge.post rest i

theorem recordedEdge {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} {remaining : Nat} {start : Machine SourcePt}
    (record : traceOf c pick remaining start = some steps) (i : Nat) (lt : i < steps.length) :
    ∃ z, stepBy c taking.unordered (machines start steps i) z =
      some (machines start steps (i+1)) := by
  induction remaining generalizing start steps i with
  | zero => simp [traceOf, traceWith] at record
  | succ n ih =>
    cases chosen : (strandSteps c taking.unordered start)[pick n (strandSteps c taking.unordered start).length]? with
    | none =>
      simp [traceOf, traceWith, chosen] at record
      subst steps
      simp at lt
    | some pair =>
      obtain ⟨z, u⟩ := pair
      cases tail : traceWith c taking pick n u with
      | none => simp [traceOf, traceWith, chosen, tail] at record
      | some rest =>
        simp [traceOf, traceWith, chosen, tail] at record
        subst steps
        cases i with
        | zero =>
          have member := List.mem_of_getElem? chosen
          unfold strandSteps at member
          obtain ⟨st, _, lookup⟩ := List.mem_filterMap.mp member
          obtain ⟨v, step, eq⟩ := Option.map_eq_some_iff.mp lookup
          have same : v = u := congrArg Prod.snd eq
          subst v
          exact ⟨st.id, by cases rest <;> exact step⟩
        | succ i => exact ih tail i (Nat.lt_of_succ_lt_succ lt)

theorem recordedRun {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} {remaining : Nat}
    (record : traceOf c pick remaining (Machine.start c) = some steps) :
    RunTo c taking.unordered (machines (Machine.start c) steps) steps.length := by
  refine ⟨by cases steps <;> rfl, ?_⟩
  intro i lt
  obtain ⟨z, step⟩ := recordedEdge record i lt
  exact ⟨.strand z, step⟩

private def bindingRoot : Root → Bool
  | .binding _ _ => true
  | _ => false

/-- This fixture accepts only non-consuming writes or consumptions of
bindings as earlier covers. Object cleanup needs the general proof. -/
def checkWriters (ms : Nat → Machine SourcePt) (j t n : Nat) (y : StrandId) (a : Access) : Bool :=
  (List.range (t + 1)).all fun i =>
    if j < i then
      let events := stepAccesses (ms i) (ms (i+1))
      (if i = t then events.take n else events).all fun (z, e) =>
        if e.writes && e.place.covers a.place then
          y.isPrefixOf z && (decide (e.kind ≠ .consume) || bindingRoot e.place.root)
        else true
    else true

theorem checkWriters_sound {ms : Nat → Machine SourcePt} {j t n : Nat} {y : StrandId} {a : Access}
    (checked : checkWriters ms j t n y a = true) : CoverWriters ms j t n y a := by
  intro i h z x e after prior made write cover
  have le : i ≤ t := by unfold Precedes at prior; omega
  have ok := List.all_eq_true.mp checked i (List.mem_range.mpr (Nat.lt_succ_of_le le))
  rw [ite_eq_left after] at ok
  let events := stepAccesses (ms i) (ms (i+1))
  have mem : (z, e) ∈ (if i = t then events.take n else events) := by
    split
    · apply List.mem_of_getElem? (i := h)
      rw [List.getElem?_take_of_lt (by unfold Precedes at prior; omega)]
      exact made.listed
    · exact List.mem_of_getElem? made.listed
  have pass := List.all_eq_true.mp ok (z, e) mem
  simp only [write, cover, Bool.and_self, ite_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.isPrefixOf_iff_prefix] at pass
  refine ⟨?_, pass.1⟩
  rintro ⟨consume, ⟨kind, id, whole, _⟩, _⟩
  rcases pass.2 with other | binding
  · exact other consume
  · rw [whole] at binding
    cases kind <;> contradiction

#print axioms recordedRun
#print axioms checkWriters_sound

example {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} (record : traceOf c pick fuel (Machine.start c) = some steps) :
    RunTo c taking.unordered (machines (Machine.start c) steps) steps.length :=
  recordedRun record

example {ms : Nat → Machine SourcePt} {j t n : Nat} {y : StrandId} {a : Access}
    (checked : checkWriters ms j t n y a = true) : CoverWriters ms j t n y a :=
  checkWriters_sound checked

def indexedWrite (ms : Nat → Machine SourcePt) (t n : Nat) (y : StrandId) (x : ActId)
    (a : Access) : Bool :=
  decide ((stepAccesses (ms t) (ms (t+1)))[n]? = some (y, a)) &&
    decide (((ms t).strand? y).bind (·.actor) = some x) && a.writes

theorem indexedWrite_sound {ms : Nat → Machine SourcePt} {t n : Nat} {y : StrandId}
    {x : ActId} {a : Access} (ok : indexedWrite ms t n y x a = true) :
    MadeAt ms t n y x a ∧ a.writes = true := by
  simp only [indexedWrite, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨⟨ok.1.1, ?_⟩, ok.2⟩
  have actor := ok.1.2
  generalize lookup : (ms t).strand? y = result at actor
  cases result with
  | none => cases actor
  | some st =>
    exact ⟨st, rfl, actor⟩

theorem repeatedCover {ms : Nat → Machine SourcePt} {j i h t n : Nat} {y : StrandId}
    {x : ActId} {a b : Access} (after : j < i) (before : i < t)
    (checked : checkWriters ms j t n y a = true)
    (first : indexedWrite ms i h y x b = true)
    (second : indexedWrite ms t n y x a = true)
    (covers : b.place.covers a.place = true) :
    MadeAt ms t n y x a ∧ CoveringWrite ms j t n y a i h y x b ∧ ¬ FreshIn ms j t n y a := by
  have writers := checkWriters_sound checked
  obtain ⟨made, write⟩ := indexedWrite_sound first
  obtain ⟨program, below⟩ := writers i h y x b after (.inl before) made write covers
  exact ⟨(indexedWrite_sound second).1, ⟨after, .inl before, made, write, program, below, covers⟩,
    fun fresh => writers.exclude fresh after (.inl before) made write covers⟩

#print axioms repeatedCover

example {ms : Nat → Machine SourcePt} {j i h t n : Nat} {y : StrandId}
    {x : ActId} {a b : Access} (after : j < i) (before : i < t)
    (checked : checkWriters ms j t n y a = true)
    (first : indexedWrite ms i h y x b = true)
    (second : indexedWrite ms t n y x a = true)
    (covers : b.place.covers a.place = true) :
    MadeAt ms t n y x a ∧ CoveringWrite ms j t n y a i h y x b ∧ ¬ FreshIn ms j t n y a :=
  repeatedCover after before checked first second covers

open DerivedSites

def twice : Program :=
  { afterLoop with
    name := "two writes in one actual call after a loop"
    source := programOf (["fn put(s: &u64, v: u64) -> result: unit writes(s) {",
      "  set s^ = v;", "  set s^ = v;", "  return unit;", "}",
      "fn main() -> result: u64 pure {", "  let s = 10_u64;", "  let dst = 0_u64;",
      "  let y = 0_u64;"] ++ times 4 ["    set s = s +wrap i;"] ++
      ["  put(s: &dst, v: s);", "  set y = s;", "  return dst;", "}"]) }

private def observed (program : Program) (repeatWrite : Bool) : Option Bool := do
  let c : Started SiteCode := ⟨program.code, {}, EntryStart.formed_empty⟩
  let steps ← traceOf c (fun _ k => k - 1) fuel (Machine.start c)
  let ms := machines (Machine.start c) steps
  let last ← steps.getLast?
  let (key, point) ← last.post.launches.find? fun (_, pt) => pt.pos == [4]
  let group := last.post.members.filter fun (_, k) => (k.origin, k.site) == key
  let (y, k) ← group.find? fun (_, k) => k.index == 0
  let (sibling, _) ← group.find? fun (_, k) => k.index == 1
  let (_, j) ← steps.zipIdx.find? fun (e, _) =>
    e.post.members.contains (y, k) && !e.pre.members.contains (y, k)
  let dst := binderName "dst" [1]
  let q := Place.binding ([], 0) dst
  let other := Place.binding ([], 0) (binderName "y" [2])
  -- Recover the source actual and its declaration at this launch,
  -- before inspecting either the wrapper or the saved formal.
  let site ← c.code.siteAt point
  let main ← c.code.base.source.fn? site.fn
  let member ← site.solo[k.index]?
  let ctx := site.ctx c.code.base.params c.code.base.source main member
  guard (ctx.member.positions main == [[4]])
  let some (.node "expr_stmt" [.node "call" kids, .leaf _]) := ctx.stmt? [4] | none
  let .function fn := resolveCall ctx.prm ctx.src (.node "call" kids) | none
  guard (fn == "put")
  let callee ← ctx.src.fn? fn
  let decl ← ctx.src.fnDecl? fn
  let entry ← (rowEntries decl)[0]?
  guard (entry.writes && !entry.below && entry.param == "s")
  let formal ← callee.params[0]?
  let (label, actual) ← (callArgs kids)[0]?
  guard (label.getD formal == entry.param && formal == "s")
  let [some target] := ctx.referredPlaces [4] true actual | none
  guard (target.place == ⟨.binding dst, []⟩)
  let index := functionIndex ctx [4] [] kids fn callee decl 0 0
  let u ← ((c.code.launchView point).member k.index).accesses[index]?
  let sourceKey ← u.place
  guard (sourceKey.place == target.place && sourceKey.here == [4] &&
    !u.own && !u.defines && u.use.writes)
  let starter ← rowFrame? (ms j) (.strand k.origin)
  let selection ← sourceKey.loc.duringCall.select siteCells (fun _ => 0)
    (launchStore (ms j) starter) starter.act (fun _ => none)
  guard (selection.reach == [q] && !selection.reach.contains other)
  let wrapper := (y, 0)
  let initial := (ms (j+1)).store
  guard (initial.root? (.binding wrapper ("%arg." ++ dst)) == some (Held.ref q))
  guard (initial.root? (.binding wrapper ("%arg." ++ dst)) != some (Held.ref other) &&
    (initial.root? (.binding wrapper (entryName formal))).isNone)
  guard (initial.roots.all fun (r, _) => match r with
    | .binding owner name => owner != wrapper || !name.startsWith "$in"
    | _ => true)
  let hits := (List.range steps.length).flatMap fun t =>
    (stepAccesses (ms t) (ms (t+1))).zipIdx.filterMap fun ((z, a), n) => do
      guard (j < t && a.kind == .write && ((z == y && a.place == q) ||
        (z == sibling && a.place == other)))
      let st ← (ms t).strand? z
      let act ← st.actor
      return (t, n, z, act, a)
  let (u, _, z, _, b) :: writes := hits | none
  guard (z == sibling && !b.place.covers q && writes.length == (if repeatWrite then 2 else 1))
  let (i, h, _, firstAct, first) ← writes.head?
  let (t, n, _, act, a) ← writes.getLast?
  guard (u < i && firstAct == act && act != wrapper && a.place == q && first.place == q)
  guard (!repeatWrite || (i < t && first.place.covers a.place && !checkWriters ms j t n sibling a))
  for (turn, index, who, actor, access) in writes do
    guard (who == y && actor == act && indexedWrite ms turn index y act access &&
      checkWriters ms j turn index y access)
    let st ← (ms turn).strand? who
    let f ← st.frames.head?
    guard (f.act == act && f.point.fn == fn)
    let before ← rowStoreBefore c (ms turn) st f index
    let .ok _ evs _ := execRow st.reach (Code.rowAt c f.point f.act) (ms turn).store [] | none
    guard ((RowEvent.accesses evs)[index]? == some access &&
      before.root? (.binding act (entryName formal)) == some (Held.ref q) &&
      before.get? q == some (u64V (if turn == i then 0 else 16)) &&
      (ms (turn+1)).store.get? q == some (u64V 16))
  return checkWriters ms j i h y first

#guard observed afterLoop false == some true
#guard observed twice true == some true

end MemberProbe.CopyCases
