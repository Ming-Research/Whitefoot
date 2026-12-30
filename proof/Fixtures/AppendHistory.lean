import Fixtures.CallEntry
import Fixtures.LinkedRegions
import Whitefoot.CallProof.LinkedEntry

/-! # The linked append at the fifth statement of main -/

namespace CallEntry.History

open Kernel Kernel.Prelude Kernel.CallProof Kernel.CallProof.Incoming
open SuppliedCallStates SuppliedCallConditions CallForms

local instance : DecidableEq Ty := Ty.decEq
attribute [local instance] PointReading.own

private def a := binderName "a" [0]
private def b := binderName "b" [1]
private def path (x : String) : CodePath := ⟨.binding x, []⟩
private def site : CallSite := { callee := "join", args := [.ref [path a], .ref [path b]] }
private def caller : BodyView Ty :=
  { nodes := [.other, .other, .other, .other, .call site 1], statements := [0,1,2,3,4],
    entry := 0, normalExit := 5, returnSink := 6, vertices := 7,
    succ := fun i => if i < 5 then [i+1] else [], contributes := fun _ => [] }

private def source (p : SuppliedCallStates.Prog) (l : Linked) : Realization Ty SourcePt where
  site q := if q == l.code.start then some ("main", 0)
    else if q.fn == "main" && q.pos == [4] && q.phase == 0 then some ("main", 4) else none
  entry n := (l.src.fn? n).map entryOf
  states _ _ := LinkedRegions.view p.input
  val _ _ _ := 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1

private def view (p : SuppliedCallStates.Prog) (l : Linked) :=
  l.code.realization (source p l) (fun _ _ _ => 0)

private def expected : List (BoundaryParam Ty) :=
  [⟨"destination", .ref, slots2⟩, ⟨"source", .ref, slots1⟩]

private def choose (x : String) := if x == "destination" then path a else path b

private def onlyCopies (n : Machine Incoming.Point) (id : ActId) : Bool :=
  n.store.roots.all fun pair => match pair.1 with
    | .binding act name => act != id || !name.startsWith "$in" ||
        name == entryName "destination" || name == entryName "source"
    | _ => true

private theorem exhaustive {n : Machine Incoming.Point} {id : ActId} (all : onlyCopies n id = true)
    {x : String} {u : Sel} (root : rootSel n.store id (.refParam x) = some u) :
    x = "destination" ∨ x = "source" := by
  cases got : n.store.root? (.binding id (entryName x)) with
  | none => simp [rootSel, got] at root
  | some v =>
    obtain ⟨⟨key, h⟩, found, _⟩ := Option.map_eq_some_iff.mp got
    have hit := List.find?_some found
    have eq : key = .binding id (entryName x) := by simpa using hit
    have test := List.all_eq_true.mp all _ (List.mem_of_find?_eq_some found)
    subst key
    have pre : (entryName x).startsWith "$in" = true := by
      show ("$in" ++ x).startsWith "$in" = true
      rw [String.startsWith_string_iff, String.toList_append]
      exact ⟨_, rfl⟩
    simp [pre] at test
    exact test.imp (String.append_right_inj "$in").mp (String.append_right_inj "$in").mp

private theorem paths (p : SuppliedCallStates.Prog) (l : Linked) (m n : Machine Incoming.Point) (g : Frame Incoming.Point)
    (id : ActId) (actual : Boundary Ty RelClause) (params : actual.params = expected)
    (left : n.store.root? (.binding id (entryName "destination")) = some (.ref (.binding g.act a)))
    (right : n.store.root? (.binding id (entryName "source")) = some (.ref (.binding g.act b)))
    (all : onlyCopies n id = true) :
    PassedPathsStand (view p l) m g "main" 4 actual site.args n id := by
  have which : ∀ x ps, actual.argument site.args x = some (.ref ps) →
      (x = "destination" ∧ ps = [path a]) ∨ (x = "source" ∧ ps = [path b]) := by
    intro x ps arg
    unfold Boundary.argument at arg
    rw [params] at arg
    by_cases d : "destination" = x
    · subst x
      have eq : some (CallArg.ref [path a]) = some (.ref ps) := arg
      cases eq
      exact .inl ⟨rfl, rfl⟩
    by_cases s : "source" = x
    · subst x
      have eq : some (CallArg.ref [path b]) = some (.ref ps) := arg
      cases eq
      exact .inr ⟨rfl, rfl⟩
    have miss : expected.findIdx? (·.name == x) = none := by
      apply List.findIdx?_eq_none_iff.mpr
      simp [expected, d, s]
    simp [miss] at arg
  refine ⟨⟨choose, ?_, ?_⟩, ?_⟩
  · intro x ps arg
    rcases which x ps arg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.head _, .one (.binding g.act a), .one (.binding g.act a), rfl,
        by simp [rootSel, left], .refl _⟩
    · exact ⟨.head _, .one (.binding g.act b), .one (.binding g.act b), rfl,
        by simp [rootSel, right], .refl _⟩
  · intro x ps arg
    rcases which x ps arg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.one (.binding g.act a), by simp [rootSel, left], fun _ =>
        ⟨.path ⟨.binding a, []⟩, .one (.binding g.act a), rfl, rfl, rfl, rfl, .refl _⟩⟩
    · exact ⟨.one (.binding g.act b), by simp [rootSel, right], fun _ =>
        ⟨.path ⟨.binding b, []⟩, .one (.binding g.act b), rfl, rfl, rfl, rfl, .refl _⟩⟩
  · intro x u root
    unfold Boundary.argument
    rw [params]
    rcases exhaustive all root with rfl | rfl
    · exact ⟨[path a], rfl⟩
    · exact ⟨[path b], rfl⟩


private def mainFn (actual : Boundary Ty RelClause) : Fn Ty RelClause :=
  { name := "main", body := some caller, boundary :=
    { actual with params := [], row := [], supplied := false, requires := [], ensures := [], results := [] } }

private def programOf (actual : Boundary Ty RelClause) : Kernel.Prog Ty RelClause :=
  [mainFn actual, { name := "append#4", body := none, boundary := actual }]

private def target (_ : Incoming.Point) (s : CallSite) : String :=
  if s.callee == "join" then "append#4" else s.callee

private structure Trace (p : SuppliedCallStates.Prog) (l : Linked) where
  ms : Nat → Machine Incoming.Point
  i : Nat
  run : RunTo l.code p.env ms i

private def Trace.add {p : SuppliedCallStates.Prog} {l : Linked} (t : Trace p l)
    (n : Machine Incoming.Point) (step : stepBy l.code p.env (t.ms t.i) [] = some n) : Trace p l :=
  ⟨fun j => if j ≤ t.i then t.ms j else n, t.i+1, by
    constructor
    · simp [t.run.1]
    · intro j lt
      by_cases h : j = t.i
      · subst j
        exact ⟨.strand [], by simpa [stepAt] using step⟩
      obtain ⟨s, hs⟩ := t.run.2 j (by omega)
      exact ⟨s, by simpa [show j ≤ t.i by omega, show j+1 ≤ t.i by omega] using hs⟩⟩

private def certified (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (t : Trace p l) (n : Machine Incoming.Point) (step : stepBy l.code p.env (t.ms t.i) [] = some n)
    (st : Strand Incoming.Point) (g : Frame Incoming.Point) (id : ActId)
    (begins : BeginsAt l.code p.env (t.ms t.i) [] st g n id) :
    Option (PLift (∃ ms, RunTo l.code p.env ms (t.i+1) ∧
      BeganWith target (programOf actual) (view p l) l.code p.env ms (t.i+1) id "append#4" ∧
      (view p l).entry "append#4" = some (.enter 4) ∧
      At (programOf actual) (view p l) (.enter 4) "append#4" ∧
      PassedPathsStand (view p l) (t.ms t.i) g "main" 4 actual site.args n id)) :=
  if he : (view p l).site (Code.entry l.code) = some ("main", 0) then
  if hg : (view p l).site g.point = some ("main", 4) then
  if ha : g.act = (startFrame (P := Incoming.Point) l.code).act then
  if marked : (view p l).supplied (.enter 4) = some "append#4" then
  if entry : (view p l).entry "append#4" = some (.enter 4) then
  if shape : actual.params = expected then
  if left : n.store.root? (.binding id (entryName "destination")) = some (.ref (.binding g.act a)) then
  if right : n.store.root? (.binding id (entryName "source")) = some (.ref (.binding g.act b)) then
  if all : onlyCopies n id then
    some ⟨by
      let next := t.add n step
      have before : BeganWith target (programOf actual) (view p l) l.code p.env next.ms t.i g.act "main" := by
        rw [ha]
        exact .start (f := mainFn actual) (b := caller) ⟨he, rfl, rfl⟩
      have edge : BeginsAt l.code p.env (next.ms t.i) [] st g (next.ms (t.i+1)) id := by
        simpa [next, Trace.add] using begins
      have node : AtNode (programOf actual) (view p l) g.point "main" 4 (mainFn actual) caller :=
        ⟨hg, rfl, rfl⟩
      have reached : 4 ∈ reachableVertices caller := by decide
      refine ⟨next.ms, next.run, .call (site := site) before edge node reached rfl (Nat.lt_succ_self _),
        entry, .supplied (f := { name := "append#4", body := none, boundary := actual }) rfl rfl rfl marked,
        paths p l _ _ _ _ actual shape left right all⟩⟩
  else none else none else none else none else none else none else none else none else none


private def check (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (t : Trace p l) (n : Machine Incoming.Point) (step : stepBy l.code p.env (t.ms t.i) [] = some n)
    (selected : Option CallTarget) : Bool :=
  let m := t.ms t.i
  match ended : m.ended, get : m.strand? [] with
  | none, some st =>
    match pending : st.pending, mode : st.mode, frames : st.frames with
    | [], .run, g :: rest =>
      match ran : execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] with
      | .ok _ _ (.call (.enter 4) args _ _) =>
        let id := (g.origin, (m.counts g.origin).acts)
        if fresh : (m.strands.all fun y => y.frames.all fun f => f.act != id) then
          have running : RunningFrame l.code p.env m [] st g :=
            ⟨t.run.started (Nat.le_refl _), ended, get, pending, mode, rest, frames⟩
          have begins : BeginsAt l.code p.env m [] st g n id := by
            refine ⟨running, step, ?_, ?_⟩
            · intro y hy f hf
              exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp fresh y hy) f hf)
            · obtain ⟨_, _, stack⟩ := (push running ran step).2
              exact ⟨_, List.mem_of_find?_eq_some stack, _, .head _, rfl⟩
          let values := [Held.ref (.binding g.act a), Held.ref (.binding g.act b)]
          let accepts := fun (choice : Option CallTarget) (bindings : List (String × Held)) =>
            choice.any fun x => x.name == "append#4" && x.bindsValues values bindings &&
              match x.kind with
              | .supplied pt => pt == suppliedPt 4
              | _ => false
          (certified p l actual t n step st g id begins).isSome &&
            accepts selected args && !accepts none args && !accepts selected args.tail
        else false
      | _ => false
    | _, _, _ => false
  | _, _ => false

private def walk (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (selected : Option CallTarget) : Nat → Trace p l → Bool
  | 0, _ => false
  | k+1, t =>
    match step : stepBy l.code p.env (t.ms t.i) [] with
    | none => false
    | some n => check p l actual t n step selected || walk p l actual selected k (t.add n step)

private def joined : Option Bool := do
  let p := program false false
  let l ← p.linked
  let main ← l.src.fn? "main"
  let tok ← (Tree.tokensList main.body).find? (·.text == "join")
  let actual ← p.spec? "append#4"
  return walk p l actual.fn.boundary (l.prm.target main.name tok.start) 200
    ⟨fun _ => Machine.start l.code, 0, rfl, fun i lt => False.elim (Nat.not_lt_zero i lt)⟩

#guard joined == some true
#print axioms certified

end CallEntry.History
