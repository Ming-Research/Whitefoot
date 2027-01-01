import Fixtures.CallEntry
import Fixtures.LinkedRegions
import Whitefoot.CallProof.LinkedEntry

/-! # The linked append at the fifth statement of main -/

namespace CallEntry.History

open Kernel Kernel.Prelude Kernel.CallProof Kernel.CallProof.Incoming
open SuppliedCallStates SuppliedCallConditions CallForms
open Kernel.DescribeProof.EntryCalls

local instance : DecidableEq Ty := Ty.decEq
local instance : TypeSys Ty := L3.typeSys (Inventory.of []) (fun _ _ _ => [])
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

private def formal (actual : Boundary Ty RelClause) : Boundary Ty RelClause :=
  let len := fun x => Term.measure (.deref (.name x)) "len"
  let old := fun x => Term.measure (.deref (.entry (.name x))) "len"
  { actual with
    params := [⟨"to", .ref, slots2⟩, ⟨"from", .ref, slots1⟩]
    row := [⟨.writes, "to", [], false⟩, ⟨.writes, "from", [], false⟩]
    requires := [{ requirement := true, stated := .rel (.cmp .le (len "from")
      (.sub (.measure (.deref (.name "to")) "cap") (len "to"))) }]
    ensures := [{ requirement := false, stated := .rel (.cmp .eq (len "to") (.add (old "to") (old "from"))) }] }

private def programOf (actual : Boundary Ty RelClause) : Kernel.Prog Ty RelClause :=
  [mainFn actual, { name := "join", body := none, boundary := formal actual },
    { name := "append#4", body := none, boundary := actual }]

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
        exact ⟨.strand [], by simpa [stepAt, show ¬ t.i+1 ≤ t.i by omega] using step⟩
      obtain ⟨s, hs⟩ := t.run.2 j (by omega)
      exact ⟨s, by simpa [show j ≤ t.i by omega, show j+1 ≤ t.i by omega] using hs⟩⟩

private def scopeChecks (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (e : Edge Ty RelClause Incoming.Point) (selected : Option CallTarget) (values : List Held)
    (args : List (String × Held)) : Prop :=
  let onEdge := Edge.On l.code p.env (programOf actual) (view p l)
  let claim := fun choice xs => EntryPaths (programOf actual) (view p l) choice values xs 4
  let arrives := fun f => f = e ∧ f.next = e.next
  Edge.Eligible l.code p.env (programOf actual) (view p l) e ∧
    onEdge (fun f => f = e ∧ Reaches l.code p.env f.next e.next) (claim selected args) ∧
    onEdge arrives (claim selected args) ∧
    ¬onEdge arrives (claim none args) ∧ ¬onEdge arrives (claim selected args.tail)

private theorem scopeChecks_of (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (e : Edge Ty RelClause Incoming.Point) (selected : CallTarget) (values : List Held)
    (args : List (String × Held))
    (eligible : Edge.Eligible l.code p.env (programOf actual) (view p l) e)
    (good : EntryPaths (programOf actual) (view p l) (some selected) values args 4 e)
    (missing : selected.bindsValues values args.tail = false) :
    scopeChecks p l actual e (some selected) values args := by
  have one := (Edge.single (claim := EntryPaths (programOf actual) (view p l) (some selected) values args 4)
    eligible).mpr good
  refine ⟨eligible, Edge.restrict one (fun _ h => h.1), Edge.restrict one (fun _ h => h.1), ?_, ?_⟩
  · intro all
    obtain ⟨_, _, no, _⟩ := all e eligible ⟨rfl, rfl⟩
    cases no
  · intro all
    obtain ⟨_, _, eq, _, _, _, binds, _⟩ := all e eligible ⟨rfl, rfl⟩
    cases eq
    simp [missing] at binds

private def certified (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (t : Trace p l) (n : Machine Incoming.Point) (step : stepBy l.code p.env (t.ms t.i) [] = some n)
    (st : Strand Incoming.Point) (g : Frame Incoming.Point) (id : ActId)
    (selected : CallTarget) (values : List Held) (args : List (String × Held))
    (token : ∃ k, AtToken l.prm l.src (pointOf g.point) k ["join"] ∧
      l.prm.target (pointOf g.point).fn k = some selected)
    (named : selected.name = "append#4") (kind : selected.kind = .supplied (suppliedPt 4))
    (ok : selected.bindsValues values args = true) (missing : selected.bindsValues values args.tail = false)
    (begins : BeginsAt l.code p.env (t.ms t.i) [] st g n id) :
    Option (PLift (∃ ms, RunTo l.code p.env ms (t.i+1) ∧
      Selected l.prm l.src (pointOf g.point) (suppliedPt 4) selected ∧
      BeganWith target (programOf actual) (view p l) l.code p.env ms (t.i+1) id "append#4" ∧
      (view p l).entry "append#4" = some (.enter 4) ∧
      At (programOf actual) (view p l) (.enter 4) "append#4" ∧
      scopeChecks p l actual ⟨t.ms t.i, [], st, g, n, id, "main", 4, mainFn actual, caller, site⟩
        (some selected) values args)) :=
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
        exact .start (f := mainFn actual) (b := caller) ⟨he, rfl, rfl⟩ (by decide)
      have edge : BeginsAt l.code p.env (next.ms t.i) [] st g (next.ms (t.i+1)) id := by
        simpa [next, Trace.add, show ¬ t.i+1 ≤ t.i by omega] using begins
      have node : AtNode (programOf actual) (view p l) g.point "main" 4 (mainFn actual) caller :=
        ⟨hg, rfl, rfl⟩
      have reached : 4 ∈ reachableVertices caller := by decide
      obtain ⟨k, atToken, found⟩ := token
      refine ⟨next.ms, next.run, ⟨k, ["join"], atToken, found, kind⟩,
        .call (site := site) before edge node reached rfl (Nat.lt_succ_self _),
        entry, .supplied (f := { name := "append#4", body := none, boundary := actual }) rfl rfl rfl marked,
        scopeChecks_of p l actual _ selected values args ⟨begins, node, rfl⟩ ?_ missing⟩
      refine ⟨selected, { name := "append#4", body := none, boundary := actual }, rfl, kind, ?_, ?_, ok,
        paths p l _ _ _ _ actual shape left right all⟩
      · rw [named]
        exact entry
      · rw [named]
        rfl⟩
  else none else none else none else none else none else none else none else none else none

/-- Resolve only the token at the running expression statement. -/
private def lookup (l : Linked) (q : SourcePt) :
    Option { x : CallTarget // ∃ k, AtToken l.prm l.src q k ["join"] ∧ l.prm.target q.fn k = some x } :=
  match hf : l.src.fn? q.fn with
  | none => none
  | some f =>
    match hs : stmtAt f.body q.pos with
    | none => none
    | some s =>
      if h : q.phase = 0 ∧ s.stmt.prod = "expr_stmt" then
        match move : partMove? (scopeAt f q.pos) s.stmt, kids : s.stmt.kids with
        | none, .node "call" ck :: _rest =>
          match callee : ck.find? (·.prod == "callee") with
          | none => none
          | some c =>
            match head : c.tokens.head? with
            | none => none
            | some tok =>
              match found : l.prm.target q.fn tok.start with
              | none => none
              | some x =>
                if written : calleePath (c.tokens.length * 4 + 8) c = ["join"] then
                  some ⟨x, tok.start, ⟨f, s, .node "expr" [.node "call" ck], ck, c, tok, hf, hs,
                    .inl ⟨s.stmt, .inl ⟨h.1, move, rfl⟩, .alone h.2 kids⟩,
                    rfl, callee, head, rfl, written⟩, found⟩
                else none
        | _, _ => none
      else none

private def check (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    (t : Trace p l) (n : Machine Incoming.Point) (step : stepBy l.code p.env (t.ms t.i) [] = some n) : Bool :=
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
          match lookup l (pointOf g.point) with
          | none => false
          | some ⟨x, token⟩ =>
            match kind : x.kind with
            | .supplied pt =>
              if h : x.name = "append#4" ∧ pt = suppliedPt 4 ∧ x.bindsValues values args = true ∧
                  x.bindsValues values args.tail = false then
                (certified p l actual t n step st g id x values args token h.1
                  (by rw [kind, h.2.1]) h.2.2.1 h.2.2.2 begins).isSome
              else false
            | _ => false
        else false
      | _ => false
    | _, _, _ => false
  | _, _ => false

private def walk (p : SuppliedCallStates.Prog) (l : Linked) (actual : Boundary Ty RelClause)
    : Nat → Trace p l → Bool
  | 0, _ => false
  | k+1, t =>
    match step : stepBy l.code p.env (t.ms t.i) [] with
    | none => false
    | some n => check p l actual t n step || walk p l actual k (t.add n step)

private def joined : Option Bool := do
  let p := program false false
  let l ← p.linked
  let actual ← l.code.definitions[4]?
  let selected ← actual.selected
  let decl ← l.src.linked.lookup actual.fn.name
  guard (actual.entry == .enter 4 && actual.fn.name == "append#4" && selected.fn.name == "append" &&
    decl.operation == some selected.fn.name &&
    decl.params == actual.fn.boundary.params.map (fun x => (x.name, x.mode, x.type)))
  guard (StateProof.SuppliedComparison.agrees actual.fn.boundary (formal actual.fn.boundary) site.args)
  return walk p l actual.fn.boundary 200
    ⟨fun _ => Machine.start l.code, 0, rfl, fun i lt => False.elim (Nat.not_lt_zero i lt)⟩

#guard joined == some true
#print axioms certified

end CallEntry.History
