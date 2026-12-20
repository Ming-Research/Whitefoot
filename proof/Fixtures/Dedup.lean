import Whitefoot.CallStatements
import Fixtures.Calls

/-!
# Probes of EFF-3's licence to deduplicate an equal call

EFF-3's sentence on deduplicating a licensed call with an equal one; no
conformance case runs a deduplicated program. Each of three programs runs by
the machine as code `c` and as the code `c'` that deduplicates one of its
calls, and the `#guard`s check `PureLicenceSound`'s conclusion on the pair:
under inputs that differ from `c`'s only where a count the deduplication
shifts keys them, `c'` ends as `c` does, with the same history once the
events of the host functions the callee reaches (`hostReach`) are left out
of both and each context's remaining host calls renumbered. The `example`s
make each pair a case of the statement: both codes realize their program's
calls (`RealizesCalls`), `c'` the program whose deduplicated node copies the
results, follow their bodies' structural graphs (`ControlCellsStructural`)
and run no supplied definition (`SuppliedCodeConfined`); `c'` is `c`
deduplicated (`DedupedAt`); the two calls receive equal arguments
(`ArgsUnchangedBetween`), and the first call's results are kept until the
second (`ResultsKeptBetween`), which a run of the machine shows, every
machine an execution reaches being one of the root context's run; no row of
a function the callee may run creates an object or makes a shared effect
(`LicensedCreatesNone`, `LicensedSharesNone`); and the two inputs differ
only where the statement lets them (`OnlyCountedInputsDiffer`).

- (a) `h(); h(); exit_now`, `h` a host function with an empty row that does
  not wait;
- (b) `f(); f(); g(); exit_now`, `f` holding `h(); h()`, so the deduplicated
  node runs twice;
- (c) `g(); g(); k(); exit_now`, `g` a function with a definition whose body
  is `return h()`, under inputs that exhaust the context after `k`'s call.
-/

namespace Probe.Dedup

open Kernel Probe.Calls

/-! ## Code given by its rows -/

/-- Code given by its row at each point; function `k`'s rows are at the
points `(k, _)`, and function 0 is the entry. -/
structure Rows where
  rowAt : Pt → ActId → Row Pt

instance : Code Rows Pt where
  entry _ := (0, 0)
  rowAt c := c.rowAt

/-- Code of functions given as lists of rows, as a script's are. -/
def Rows.ofFns (fns : List (List (ActId → Row Pt))) : Rows := ⟨(⟨fns⟩ : Script).rowOf⟩

/-- Code `c` with the row at point `pt` replaced by `row`. -/
def Rows.put (c : Rows) (pt : Pt) (row : ActId → Row Pt) : Rows :=
  ⟨fun p act => if p = pt then row act else c.rowAt p act⟩

theorem Rows.put_same (c : Rows) (pt : Pt) (row : ActId → Row Pt) (act : ActId) :
    Code.rowAt (c.put pt row) pt act = row act := by
  show (if pt = pt then row act else c.rowAt pt act) = row act
  rw [ite_eq_left rfl]

theorem Rows.put_other (c : Rows) (pt : Pt) (row : ActId → Row Pt) (p : Pt) (act : ActId)
    (h : p ≠ pt) : Code.rowAt (c.put pt row) p act = Code.rowAt c p act := by
  show (if p = pt then row act else c.rowAt p act) = c.rowAt p act
  rw [ite_eq_right h]

/-- The argument of `exit_now` a held value gives. -/
def exitArgs : Held → List Owned
  | .owned o => [o]
  | .ref _ _ | .range _ _ _ => []

/-- The status that carries a held value, as `status` carries a code. -/
def exitStatus : Held → Held
  | .owned o => .owned (.agg false 0 (.full o .nil))
  | h => h

/-- `exit_now` with the value a place holds. -/
def exitWith (p : Place) : Row Pt :=
  .read p fun x => .finish (.endExecution "exit_now" (exitArgs x) (exitStatus x))

/-! ## The programs the codes realize -/

/-- A host function with an empty row and no parameter. -/
def hostFn (n : String) (waits : Bool := false) (results : List FTy := [.u8]) : Fn FTy Clause :=
  { name := n, boundary := bnd [] [] (waits := waits) (results := results), body := none,
    host := true }

/-- `exit_now`, which waits and ends the execution. -/
def exitFn : Fn FTy Clause := hostFn "exit_now" true []

/-- A function with a definition, an empty row, no parameter and one `u8`
result. -/
def srcFn (n : String) (b : BodyView FTy) : Fn FTy Clause :=
  { name := n, boundary := bnd [] [] (results := [.u8]), body := some b }

/-- A body of the given nodes, its return sink and normal exit numbered after
them, each node's edge going to the next, the last node's to the return sink;
the probes read no contribution of it. -/
def bodyOf (nodes : List (NodeView FTy)) : BodyView FTy :=
  { nodes, statements := List.range nodes.length, entry := 0, normalExit := nodes.length + 1,
    returnSink := nodes.length, vertices := nodes.length + 2,
    succ := fun k => if k < nodes.length then [k + 1] else [], contributes := fun _ => [] }

/-- A call of `callee` with no argument and one result. -/
def callOf (callee : String) : NodeView FTy := .call { callee, args := [] } 1

/-- A return of one `u8`. -/
def retU8 : NodeView FTy := .ret [(.owned, .u8)]

/-! ## Where each point is -/

/-- The function and node of each point a layout lists. -/
def siteIn {P : Type} [DecidableEq P] : List (P × String × Nat) → P → Option (String × Nat)
  | [], _ => none
  | (p, x) :: l, pt => if p = pt then some x else siteIn l pt

theorem siteIn_mem {P : Type} [DecidableEq P] (l : List (P × String × Nat)) (pt : P) (x : String × Nat)
    (h : siteIn l pt = some x) : (pt, x) ∈ l := by
  induction l with
  | nil => simp [siteIn] at h
  | cons e l ih =>
    obtain ⟨p, y⟩ := e
    unfold siteIn at h
    by_cases hp : p = pt
    · rw [ite_eq_left hp] at h
      cases h
      cases hp
      exact List.Mem.head _
    · rw [ite_eq_right hp] at h
      exact List.Mem.tail _ (ih h)

/-- Every entry of a layout meets `Q`: a conjunction, one conjunct for each
entry. -/
def EachSite {P : Type} (Q : P → String → Nat → Prop) : List (P × String × Nat) → Prop
  | [] => True
  | (pt, fn, i) :: l => Q pt fn i ∧ EachSite Q l

theorem eachSite_mem {P : Type} (Q : P → String → Nat → Prop) (pt : P) (fn : String) (i : Nat)
    (l : List (P × String × Nat)) (h : EachSite Q l) (hm : (pt, fn, i) ∈ l) : Q pt fn i := by
  induction l with
  | nil => cases hm
  | cons e l ih =>
    obtain ⟨p, g, j⟩ := e
    cases hm with
    | head => exact h.1
    | tail _ hm => exact ih h.2 hm

/-- A realization whose points are a layout's and whose entries are
`entries`'s; its paths resolve as the call probes' do (`overlapAt`), and no
probe reads a position, a variant or a tag. -/
def realOf (layout : List (Pt × String × Nat)) (entries : String → Option Pt) :
    Realization FTy Pt :=
  { site := siteIn layout, entry := entries, states := fun _ _ => overlapAt [], val := fun _ _ _ => 0,
    variantOf := fun _ _ => none, okTag := 0, errTag := 1 }

/-- Code realizes a program's calls when the node at each point its layout
lists is realized and its calls name their nodes' places. -/
theorem realizesCalls_of {T K C : Type} [DecidableEq T] [Code C Pt] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T Pt) (l : List (Pt × String × Nat)) (hsite : ∀ pt, r.site pt = siteIn l pt)
    (h : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn T K) (b : BodyView T),
      prog.fn? fn = some f → f.body = some b → NodeRealized c prog r f b pt act i) l)
    (hd : DestinationsRealized c env prog r) :
    RealizesCalls c env prog r := by
  refine ⟨?_, hd⟩
  intro pt act fn i f b hs hf hb
  rw [hsite] at hs
  exact eachSite_mem _ pt fn i l h (siteIn_mem l pt (fn, i) hs) act f b hf hb

/-! ## The places a probe's calls name

No probe body contributes a write of its own and no call passes an argument,
so each call's results go to bindings of its activation and a host function,
whose row is empty, writes nothing (`CallControlRealized`). -/

/-- At a node that contributes nothing, destinations that are bindings of
the activation are where the results go. -/
theorem resultsTo_nil {places : CodePath → List Place} {act : ActId} {dests : List Place}
    (h : ∀ d ∈ dests, ∃ x, d = Place.binding act x) : ResultsTo places act [] dests := by
  first
    | exact h
    | (unfold ResultsTo; simp only [List.filter_nil, ↓reduceIte]; exact h)
    | simpa [ResultsTo] using h

/-- A call with no argument passes none. -/
theorem refArgs_nil {prog : Prog FTy Clause} {places : CodePath → List Place} {site : CallSite}
    (ha : site.args = []) : RefArgsRealized prog places site [] := by
  refine ⟨by rw [ha]; exact Nat.le_refl _, ?_⟩
  intro k paths h hk _
  rw [ha] at hk
  simp at hk

/-- A host function with an empty row writes nothing. -/
theorem hostWrites_nil {places : CodePath → List Place} {g : Fn FTy Clause} {args : List CallArg}
    (h : g.boundary.row = []) :
    ([] : List Place) = hostWritePlaces places ((g.boundary.substRow args).map (·.access)) := by
  first
    | (unfold Boundary.substRow; rw [h]; rfl)
    | simp [hostWritePlaces, Boundary.substRow, h]

/-- Every function of a program whose rows are all empty has an empty row. -/
theorem rows_empty {prog : Prog FTy Clause} (hp : prog.all (fun g => g.boundary.row.isEmpty) = true) :
    ∀ n g, prog.fn? n = some g → g.boundary.row = [] := by
  intro n g hg
  have he : g.boundary.row.isEmpty = true := List.all_eq_true.mp hp g (List.mem_of_find?_eq_some hg)
  cases hr : g.boundary.row with
  | nil => rfl
  | cons e es => rw [hr] at he; cases he

/-- A host call of a host function with an empty row, at a call node that
contributes nothing, its outcome to a binding. -/
theorem dest_host {prog : Prog FTy Clause} {places : CodePath → List Place} {act : ActId} {site : CallSite}
    {d : Nat} {fn : String} {args : List Owned} {w : Bool} {x : String} {next : Pt}
    (hrow : ∀ n g, prog.fn? n = some g → g.boundary.row = []) :
    CallControlRealized prog places act (.call site d) [] (.host fn args w (Place.binding act x) [] next) := by
  show ResultsTo places act [] [Place.binding act x] ∧ ∀ g, prog.fn? site.callee = some g →
    [] = hostWritePlaces places ((g.boundary.substRow site.args).map (·.access))
  exact ⟨resultsTo_nil fun _ hd => ⟨x, List.eq_of_mem_singleton hd⟩, fun g hg => hostWrites_nil (hrow _ g hg)⟩

/-- A call with no argument, at a call node that contributes nothing, its
result to a binding. -/
theorem dest_call {prog : Prog FTy Clause} {places : CodePath → List Place} {act : ActId} {site : CallSite}
    {d : Nat} {e : Pt} {x : String} {resume : Pt} (ha : site.args = []) :
    CallControlRealized prog places act (.call site d) [] (.call e [] [Place.binding act x] resume) := by
  show ResultsTo places act [] [Place.binding act x] ∧
    RefArgsRealized prog places site ([] : List (String × Held))
  exact ⟨resultsTo_nil fun _ hd => ⟨x, List.eq_of_mem_singleton hd⟩, refArgs_nil ha⟩

/-- A point of function `fn` names its node's places when its rows do, in
the body the program gives for `fn`. -/
theorem dest_at {prog : Prog FTy Clause} {c : Rows} {pt : Pt} {fn : String} {i : Nat}
    {f₀ : Fn FTy Clause} {b₀ : BodyView FTy} (hf₀ : prog.fn? fn = some f₀) (hb₀ : f₀.body = some b₀)
    (h : ∀ (act : ActId) (places : CodePath → List Place),
      RowEnds (CallControlRealized prog places act (b₀.node i) (b₀.contributes i)) (fun _ => True)
        (Code.rowAt c pt act)) :
    ∀ (act : ActId) (f : Fn FTy Clause) (b : BodyView FTy), prog.fn? fn = some f → f.body = some b →
      ∀ places : CodePath → List Place,
        RowEnds (CallControlRealized prog places act (b.node i) (b.contributes i)) (fun _ => True)
          (Code.rowAt c pt act) := by
  intro act f b hf hb places
  rw [hf₀] at hf
  cases hf
  rw [hb₀] at hb
  cases hb
  exact h act places

/-- Code names its nodes' places at every step when each row at a point its
layout lists does, whatever the places. -/
theorem destinations_of (c : Rows) (env : Env) (prog : Prog FTy Clause) (r : Realization FTy Pt)
    (l : List (Pt × String × Nat)) (hsite : ∀ pt, r.site pt = siteIn l pt)
    (h : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn FTy Clause) (b : BodyView FTy),
      prog.fn? fn = some f → f.body = some b → ∀ places : CodePath → List Place,
        RowEnds (CallControlRealized prog places act (b.node i) (b.contributes i)) (fun _ => True)
          (Code.rowAt c pt act)) l) :
    DestinationsRealized c env prog r := by
  apply destinationsRealized_of
  intro pt act fn i f b hs hf hb places
  rw [hsite] at hs
  exact eachSite_mem _ pt fn i l h (siteIn_mem l pt (fn, i) hs) act f b hf hb places

/-- A point of function `fn` is realized when its node is, in the function
and body the program gives for `fn`. -/
theorem site_at {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {pt : P} {fn : String} {i : Nat} {f₀ : Fn T K} {b₀ : BodyView T}
    (hf₀ : prog.fn? fn = some f₀) (hb₀ : f₀.body = some b₀)
    (h : ∀ act, NodeRealized c prog r f₀ b₀ pt act i) :
    ∀ (act : ActId) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f → f.body = some b →
      NodeRealized c prog r f b pt act i := by
  intro act f b hf hb
  rw [hf₀] at hf
  cases hf
  rw [hb₀] at hb
  cases hb
  exact h act

/-! ## The node a row realizes -/

theorem node_host {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {i : Nat} {site : CallSite} {d : Nat}
    {g : Fn T K} (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .call site d)
    (hg : prog.fn? site.callee = some g) (hh : g.host = true)
    (h : RowEnds (hostCallEnds g) (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hr, hn, hg, hh] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, ite_eq_right hr, hn]
       try dsimp only
       rw [hg]
       try dsimp only
       rw [ite_eq_left hh]
       exact h)

theorem node_source {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {i : Nat} {site : CallSite} {d : Nat}
    {g : Fn T K} (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .call site d)
    (hg : prog.fn? site.callee = some g) (hh : g.host = false)
    (h : RowEnds (sourceCallEnds r g site) (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hr, hn, hg, hh] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, ite_eq_right hr, hn]
       try dsimp only
       rw [hg]
       try dsimp only
       rw [ite_eq_right (by rw [hh]; decide)]
       exact h)

/-- A return node whose row is an evaluation `ev` of the returned values
handed to a return continuation `ret`. -/
theorem node_ret {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {i : Nat} {w : List (PassMode × T)}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .ret w)
    (ev : (List Held → Row P) → Row P) (ret : List Held → Row P) (hrow : Code.rowAt c pt act = ev ret)
    (hev : Evaluates (fun rs => rs.length = f.boundary.results.length) ev)
    (hret : ReturnsWith c r f b act ret) :
    NodeRealized c prog r f b pt act i := by
  have hx : ∃ (ev' : (List Held → Row P) → Row P) (ret' : List Held → Row P),
      Code.rowAt c pt act = ev' ret' ∧ Evaluates (fun rs => rs.length = f.boundary.results.length) ev' ∧
        ReturnsWith c r f b act ret' := ⟨ev, ret, hrow, hev, hret⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_right hr, hn]
  exact hx

/-- A return of the value a row consumes from `p`, in a function with one
result: its evaluation consumes `p` and the return is at once. -/
theorem node_retConsumed {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {i : Nat} {w : List (PassMode × T)}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .ret w)
    (p : Place) (hrow : Code.rowAt c pt act = .consume p retOne)
    (hone : f.boundary.results.length = 1) :
    NodeRealized c prog r f b pt act i :=
  node_ret hi hr hn (fun k => .consume p fun x => k [x]) (fun rs => retOne (rs.headD (.owned .unit))) hrow
    (fun _ => ReachesWith.consume _ _ fun x => ReachesWith.here [x] hone.symm)
    (fun rs hrs => Or.inl (by
      obtain ⟨x, rfl⟩ := single_of_length rs (hrs.trans hone)
      exact returnsHeld_one x))

theorem node_other {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {i : Nat}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .other)
    (h : RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hr, hn] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, ite_eq_right hr, hn]
       exact h)

/-- A host call of `fn`, which does not wait, ends a call node of it. -/
theorem hostCallEnds_host (fn : String) (args : List Owned) (dest : Place) (writes : List Place)
    (next : Pt) : hostCallEnds (hostFn fn) (.host fn args false dest writes next) :=
  Or.inl ⟨args, dest, writes, next, rfl⟩

/-- `exit_now` ends a call node of it whatever value it is given. -/
theorem exitWith_ends (p : Place) :
    RowEnds (hostCallEnds exitFn) (fun why => ¬ L6Stuck why) (exitWith p) :=
  RowEnds.read _ _ fun _ => RowEnds.finish _ (Or.inr ⟨rfl, _, _, rfl⟩)

/-- A call of `g`'s entry with one destination for each of its results ends
a call node of it that starts no strand. -/
theorem sourceCallEnds_call (r : Realization FTy Pt) (g : Fn FTy Clause) (site : CallSite) (e : Pt)
    (args : List (String × Held)) (dests : List Place) (resume : Pt)
    (he : r.entry site.callee = some e) (hs : site.starts = false)
    (hd : dests.length = g.boundary.results.length) :
    sourceCallEnds r g site (.call e args dests resume) :=
  ⟨e, args, he, Or.inl ⟨hs, dests, resume, rfl, hd⟩⟩

/-- A copy calls nothing and goes on at `next`. -/
theorem rowEnds_copyRow {ctl : Control Pt → Prop} {out : String → Prop} (next : Pt)
    (h : ctl (.goto next)) : ∀ src dst : List Place, RowEnds ctl out (copyRow src dst next)
  | _ :: ss, _ :: ds => RowEnds.read _ _ fun _ => RowEnds.write _ _ _ (rowEnds_copyRow next h ss ds)
  | [], _ => RowEnds.finish _ h
  | _ :: _, [] => RowEnds.finish _ h

theorem callEnd_host (fn : String) (args : List Owned) (w : Bool) (d : Place) (ws : List Place)
    (n : Pt) : callEnd fn true (.host fn args w d ws n) = some ⟨args.map Held.owned, [d], n⟩ := by
  first
    | simp [callEnd]
    | (unfold callEnd; simp)

theorem callEnd_call (callee : String) (e : Pt) (args : List (String × Held)) (ds : List Place)
    (n : Pt) : callEnd callee false (.call e args ds n) = some ⟨args.map (·.2), ds, n⟩ := rfl

/-- The observable comparison of `PureLicenceSound` for a deduplicated call
of `callee`: the two histories with the events of the host functions it
reaches left out and each context's host calls renumbered, and the two
ends. -/
def sameUpToDedup (prog : Prog FTy Clause) (callee : String) (o o' : Outcome Pt) : Bool :=
  normalizeHost (dropCalls (hostReach prog callee) [] (history (traceOf o'))) ==
      normalizeHost (dropCalls (hostReach prog callee) [] (history (traceOf o))) &&
    (machineOf o').ended == (machineOf o).ended

/-! ## The structural premises over a layout -/

/-- What `ControlCellsStructural` asks of a control at node `i` of `fn`'s
body `b`: each point it goes on at is placed at a successor of `i` in `fn`,
and each member entry of an overlapped run at a node of `fn`. -/
abbrev StructuralCtl {T P : Type} (r : Realization T P) (fn : String) (b : BodyView T) (i : Nat)
    (ctl : Control P) : Prop :=
  (∀ n ∈ ctl.continuations, ∃ j, r.site n = some (fn, j) ∧ j ∈ b.succ i) ∧
    ∀ n ∈ ctl.memberEntries, ∃ j, r.site n = some (fn, j)

/-- A control that goes on at one point, placed at a successor. -/
theorem structural_next {T P : Type} {r : Realization T P} {fn : String} {b : BodyView T} {i : Nat}
    {ctl : Control P} (n : P) (j : Nat) (hc : ctl.continuations = [n])
    (hm : ctl.memberEntries = []) (hs : r.site n = some (fn, j)) (hj : j ∈ b.succ i) :
    StructuralCtl r fn b i ctl := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hc, List.mem_singleton] at hx
    rw [hx]
    exact ⟨j, hs, hj⟩
  · intro x hx
    rw [hm] at hx
    cases hx

/-- A control that goes on nowhere in the activation. -/
theorem structural_end {T P : Type} {r : Realization T P} {fn : String} {b : BodyView T} {i : Nat}
    {ctl : Control P} (hc : ctl.continuations = []) (hm : ctl.memberEntries = []) :
    StructuralCtl r fn b i ctl := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hc] at hx
    cases hx
  · intro x hx
    rw [hm] at hx
    cases hx

/-- A point of function `fn` follows the structural graph when its rows do,
in the body the program gives for `fn`. -/
theorem structural_at {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {pt : P} {fn : String} {i : Nat} {f₀ : Fn T K} {b₀ : BodyView T}
    (hf₀ : prog.fn? fn = some f₀) (hb₀ : f₀.body = some b₀)
    (h : ∀ act, RowEnds (StructuralCtl r fn b₀ i) (fun _ => True) (Code.rowAt c pt act)) :
    ∀ (act : ActId) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f → f.body = some b →
      RowEnds (StructuralCtl r fn b i) (fun _ => True) (Code.rowAt c pt act) := by
  intro act f b hf hb
  rw [hf₀] at hf
  cases hf
  rw [hb₀] at hb
  cases hb
  exact h act

/-- Every body of a program is numbered (`BodyView.numbered`) when the
program's check of each function's body says so. -/
theorem numbered_of {T K : Type} (prog : Prog T K)
    (h : prog.all (fun f => f.body.all BodyView.numbered) = true) :
    ∀ (fn : String) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f → f.body = some b →
      b.numbered = true := by
  intro fn f b hf hb
  have hall : f.body.all BodyView.numbered = true := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
  rw [hb] at hall
  exact hall

/-- Code follows a program's structural graph when its entry is placed at a
body's entry, each function's entry point at its body's entry, the rows at
each point a layout lists go on at successors, and every body is
numbered. -/
theorem structural_of (c : Rows) (prog : Prog FTy Clause) (r : Realization FTy Pt)
    (l : List (Pt × String × Nat)) (hsite : ∀ pt, r.site pt = siteIn l pt)
    (hcode : ∃ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy), prog.fn? fn = some f ∧
      f.body = some b ∧ r.entry fn = some (Code.entry c) ∧ r.site (Code.entry c) = some (fn, b.entry))
    (hentry : ∀ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy) (e : Pt),
      prog.fn? fn = some f → f.body = some b → r.entry fn = some e → r.site e = some (fn, b.entry))
    (h : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn FTy Clause) (b : BodyView FTy),
      prog.fn? fn = some f → f.body = some b →
      RowEnds (StructuralCtl r fn b i) (fun _ => True) (Code.rowAt c pt act)) l)
    (hnum : prog.all (fun f => f.body.all BodyView.numbered) = true) :
    ControlCellsStructural c prog r := by
  refine ⟨hcode, hentry, ?_, numbered_of prog hnum⟩
  intro pt act fn i f b hs hf hb
  rw [hsite] at hs
  exact eachSite_mem _ pt fn i l h (siteIn_mem l pt (fn, i) hs) act f b hf hb

/-- A program each of whose functions has a body or is declared by a host
module has no supplied definition to confine. -/
theorem noSupplied (c : Rows) (prog : Prog FTy Clause) (l : List (Pt × String × Nat))
    (e : String → Option Pt) (hp : prog.all (fun f => f.body.isSome || f.host) = true) :
    SuppliedCodeConfined c prog (realOf l e) := by
  refine ⟨fun _ h => (h rfl).elim, ?_⟩
  intro fn f hf hb hh
  have hmem : f ∈ prog := List.mem_of_find?_eq_some hf
  have hall := List.all_eq_true.mp hp f hmem
  simp [hb, hh] at hall

/-- No row at a point a layout lists, of a function the callee may run,
creates an object. -/
theorem licensedCreates_of (c : Rows) (prog : Prog FTy Clause) (l : List (Pt × String × Nat))
    (e : String → Option Pt) (callee : String)
    (h : EachSite (fun pt g _ => g ∈ fnReach prog callee →
      ∀ act, RowEnds createsNone (fun _ => True) (Code.rowAt c pt act)) l) :
    LicensedCreatesNone c prog (realOf l e) callee := by
  intro pt act hc
  obtain ⟨g, hg, hpt⟩ := hc
  rcases hpt with ⟨i, hi⟩ | hs
  · exact eachSite_mem _ pt g i l h (siteIn_mem l pt (g, i) hi) hg act
  · cases hs

/-- No row at a point a layout lists, of a function the callee may run,
makes a shared effect. -/
theorem licensedShares_of (c : Rows) (prog : Prog FTy Clause) (l : List (Pt × String × Nat))
    (e : String → Option Pt) (callee : String)
    (h : EachSite (fun pt g _ => g ∈ fnReach prog callee →
      ∀ act, RowSharesNone (Code.rowAt c pt act)) l) :
    LicensedSharesNone c prog (realOf l e) callee := by
  intro pt act hc
  obtain ⟨g, hg, hpt⟩ := hc
  rcases hpt with ⟨i, hi⟩ | hs
  · exact eachSite_mem _ pt g i l h (siteIn_mem l pt (g, i) hi) hg act
  · cases hs

/-! ## Runs of the root context alone

A probe's code runs in one context, the root, and the host makes no step of
its own when no call waits. Then every machine an execution reaches is one
of the root context's run (`reaches_nthRoot`), and a statement about the
machines an execution reaches is checked over that run's machines by the
kernel's evaluation. -/

section Runs

variable {C : Type} [Code C Pt]

/-- The machine after a step of the root context, or the same machine when
it takes none. -/
def nextRoot (c : C) (env : Env) (m : Machine Pt) : Machine Pt :=
  match stepBy c env m [] with
  | some m' => m'
  | none => m

/-- The machine after `k` steps of the root context from the start. -/
def nthRoot (c : C) (env : Env) : Nat → Machine Pt
  | 0 => Machine.start c
  | k + 1 => nextRoot c env (nthRoot c env k)

/-- Whether only the root context can step at `m`: it is the only strand,
and the host takes no step, neither a production of the root context's
outcome nor a termination. -/
def rootOnly (c : C) (env : Env) (m : Machine Pt) : Bool :=
  m.strands.all (fun st => st.id == []) && (stepAt c env m (.host [])).isNone &&
    (stepAt c env m .terminate).isNone

/-- Whether only the root context can step at each of the first `n + 1`
machines of its run, the last taking no step. -/
def rootRun (c : C) (env : Env) (n : Nat) : Bool :=
  (List.range (n + 1)).all (fun k => rootOnly c env (nthRoot c env k)) &&
    (stepBy c env (nthRoot c env n) []).isNone

theorem nextRoot_some {c : C} {env : Env} {m x : Machine Pt} (h : stepBy c env m [] = some x) :
    nextRoot c env m = x := by
  first
    | (unfold nextRoot; rw [h]; done)
    | (unfold nextRoot; rw [h]; rfl)
    | simp only [nextRoot, h]
    | simp [nextRoot, h]

theorem nextRoot_none {c : C} {env : Env} {m : Machine Pt} (h : stepBy c env m [] = none) :
    nextRoot c env m = m := by
  first
    | (unfold nextRoot; rw [h]; done)
    | (unfold nextRoot; rw [h]; rfl)
    | simp only [nextRoot, h]
    | simp [nextRoot, h]

theorem strand?_absent {m : Machine Pt} {s : StrandId}
    (ha : m.strands.all (fun st => st.id == []) = true) (hs : s ≠ []) : m.strand? s = none := by
  unfold Machine.strand?
  rw [List.find?_eq_none]
  intro x hx
  have hx' : x.id = [] := by
    have := List.all_eq_true.mp ha x hx
    first
      | exact beq_iff_eq.mp this
      | simpa using this
  rw [hx']
  intro h
  exact hs (beq_iff_eq.mp h).symm

theorem stepBy_absent (c : C) (env : Env) (m : Machine Pt) (s : StrandId)
    (ha : m.strands.all (fun st => st.id == []) = true) (hs : s ≠ []) : stepBy c env m s = none := by
  have hn := strand?_absent ha hs
  cases hm : m.ended with
  | some v => simp [stepBy, stepStrand, hm]
  | none => simp [stepBy, stepStrand, hm, hn]

/-- Where only the root context can step, a step is the root context's. -/
theorem rootStep {c : C} {env : Env} {m m₁ : Machine Pt} {src : StepSource}
    (hr : rootOnly c env m = true) (hs : stepAt c env m src = some m₁) : stepBy c env m [] = some m₁ := by
  unfold rootOnly at hr
  rw [Bool.and_eq_true, Bool.and_eq_true] at hr
  obtain ⟨⟨ha, hh⟩, ht⟩ := hr
  cases src with
  | host s =>
    by_cases hs0 : s = []
    · subst hs0
      rw [Option.isNone_iff_eq_none.mp hh] at hs
      cases hs
    · have hn : stepAt c env m (.host s) = none := by
        simp [stepAt, produceStep, strand?_absent ha hs0]
      rw [hn] at hs
      cases hs
  | terminate =>
    rw [Option.isNone_iff_eq_none.mp ht] at hs
    cases hs
  | strand s =>
    have h1 : stepAt c env m (.strand s) = stepBy c env m s := rfl
    rw [h1] at hs
    by_cases hs0 : s = []
    · rw [hs0] at hs
      exact hs
    · rw [stepBy_absent c env m s ha hs0] at hs
      cases hs

theorem rootRun_root {c : C} {env : Env} {n k : Nat} (h : rootRun c env n = true) (hk : k ≤ n) :
    rootOnly c env (nthRoot c env k) = true := by
  unfold rootRun at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 k (List.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem rootRun_last {c : C} {env : Env} {n : Nat} (h : rootRun c env n = true) :
    stepBy c env (nthRoot c env n) [] = none := by
  unfold rootRun at h
  rw [Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.mp h.2

/-- Every machine reached from a machine of the root context's run is a
later machine of it. -/
theorem reaches_nthRoot {c : C} {env : Env} {n : Nat} (h : rootRun c env n = true)
    {x m : Machine Pt} (hr : Reaches c env x m) :
    ∀ k, k ≤ n → x = nthRoot c env k → ∃ k', k' ≤ n ∧ m = nthRoot c env k' := by
  induction hr with
  | refl x => intro k hk hx; exact ⟨k, hk, hx⟩
  | step x x' m src hs _ ih =>
    intro k hk hx
    subst hx
    have hs' := rootStep (rootRun_root h hk) hs
    by_cases hkn : k = n
    · subst hkn
      rw [rootRun_last h] at hs'
      cases hs'
    · exact ih (k + 1) (by omega) (nextRoot_some hs').symm

theorem reaches_trans {c : C} {env : Env} {x y z : Machine Pt} (h1 : Reaches c env x y) :
    Reaches c env y z → Reaches c env x z := by
  induction h1 with
  | refl _ => exact id
  | step _ _ _ src hs _ ih => exact fun h2 => Reaches.step _ _ _ src hs (ih h2)

theorem nthRoot_succ (c : C) (env : Env) (k : Nat) :
    Reaches c env (nthRoot c env k) (nthRoot c env (k + 1)) := by
  show Reaches c env (nthRoot c env k) (nextRoot c env (nthRoot c env k))
  cases h : stepBy c env (nthRoot c env k) [] with
  | none =>
    rw [nextRoot_none h]
    exact Reaches.refl _
  | some x =>
    rw [nextRoot_some h]
    exact Reaches.step _ _ _ (.strand []) h (Reaches.refl _)

/-- A machine of the root context's run reaches every later one. -/
theorem nthRoot_le (c : C) (env : Env) {a b : Nat} (hab : a ≤ b) :
    Reaches c env (nthRoot c env a) (nthRoot c env b) := by
  induction hab with
  | refl => exact Reaches.refl _
  | step _ ih => exact reaches_trans ih (nthRoot_succ c env _)

/-- The control a row's execution ends in, if it ends in one. -/
def rowCtl : RowResult Pt → Option (Control Pt)
  | .ok _ _ ctl => some ctl
  | .stuck _ => none

/-- Whether no access event of `m`'s trace after its first `start` events
writes a place that overlaps one of `dests`. -/
def keptAfter (m : Machine Pt) (start : Nat) (dests : List Place) : Bool :=
  (m.trace.toList.drop start).all fun e =>
    match e.kind with
    | .access a => !a.writes || dests.all fun d => !a.place.overlaps d
    | _ => true

/-- Whether strand `s`'s running frame at `m₀` is in activation `a` at node
`i` of `fn`, whose row ends in a call of `callee`; its running frame at `m₁`
is back in `a` at the point the call resumes at; and no access between `m₁`
and `m` writes a place that overlaps one of the call's destinations. -/
def keptFrom {T K : Type} (c : C) (r : Realization T Pt) (prog : Prog T K) (fn callee : String)
    (i : Nat) (s : StrandId) (a : ActId) (m m₀ m₁ : Machine Pt) : Bool :=
  (m₀.strand? s).any fun st₀ => st₀.frames.head?.any fun fr₀ =>
    (rowCtl (execRow st₀.reach (Code.rowAt c fr₀.point fr₀.act) m₀.store [])).any fun ctl =>
      (callEnd callee (prog.isHost callee) ctl).any fun ce =>
        (m₁.strand? s).any fun st₁ => st₁.frames.head?.any fun fr₁ =>
          decide (r.site fr₀.point = some (fn, i)) && decide (fr₀.act = a) &&
            decide (fr₁.point = ce.next) && decide (fr₁.act = a) &&
            keptAfter m m₁.trace.size ce.dests

/-- Whether, at each of the first `n + 1` machines of the root context's run,
every strand whose running frame is at node `j` of `fn` has its call at node
`i` kept until then (`keptFrom`) from two earlier machines of the run. -/
def keptRun {T K : Type} (c : C) (r : Realization T Pt) (env : Env) (prog : Prog T K)
    (fn callee : String) (i j n : Nat) : Bool :=
  (List.range (n + 1)).all fun k =>
    (nthRoot c env k).strands.all fun st => st.frames.head?.all fun fr =>
      if r.site fr.point = some (fn, j) then
        (List.range (k + 1)).any fun b => (List.range (b + 1)).any fun a =>
          keptFrom c r prog fn callee i st.id fr.act (nthRoot c env k) (nthRoot c env a)
            (nthRoot c env b)
      else true

theorem optAny_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => first | cases h | simp at h
  | some x => exact ⟨x, rfl, h⟩

theorem rowCtl_some {x : RowResult Pt} {ctl : Control Pt} (h : rowCtl x = some ctl) :
    ∃ s a, x = .ok s a ctl := by
  cases x with
  | ok s a c =>
    cases h
    exact ⟨s, a, rfl⟩
  | stuck _ => cases h

theorem keptAfter_sound {m : Machine Pt} {start : Nat} {dests : List Place}
    (h : keptAfter m start dests = true) :
    ∀ e ∈ m.trace.toList.drop start, ∀ a : Access, e.kind = .access a → a.writes = true →
      ∀ d ∈ dests, a.place.overlaps d = false := by
  intro e he a hk hw d hd
  have h1 := List.all_eq_true.mp h e he
  simp [hk, hw] at h1
  first
    | exact h1 d hd
    | simpa using h1 d hd

theorem keptFrom_sound {T K : Type} {c : C} {r : Realization T Pt} {prog : Prog T K}
    {fn callee : String} {i : Nat} {s : StrandId} {a : ActId} {m m₀ m₁ : Machine Pt}
    (h : keptFrom c r prog fn callee i s a m m₀ m₁ = true) :
    ∃ (st₀ st₁ : Strand Pt) (fr₀ fr₁ : Frame Pt) (store : Store) (accs : List RowEvent)
      (ctl : Control Pt) (ce : CallEnd Pt),
      m₀.strand? s = some st₀ ∧ st₀.frames.head? = some fr₀ ∧ r.site fr₀.point = some (fn, i) ∧
      fr₀.act = a ∧
      execRow st₀.reach (Code.rowAt c fr₀.point fr₀.act) m₀.store [] = .ok store accs ctl ∧
      callEnd callee (prog.isHost callee) ctl = some ce ∧
      m₁.strand? s = some st₁ ∧ st₁.frames.head? = some fr₁ ∧ fr₁.point = ce.next ∧ fr₁.act = a ∧
      ∀ e ∈ m.trace.toList.drop m₁.trace.size, ∀ x : Access, e.kind = .access x → x.writes = true →
        ∀ d ∈ ce.dests, x.place.overlaps d = false := by
  unfold keptFrom at h
  obtain ⟨st₀, h₀, h⟩ := optAny_some h
  obtain ⟨fr₀, hf₀, h⟩ := optAny_some h
  obtain ⟨ctl, hx, h⟩ := optAny_some h
  obtain ⟨ce, hce, h⟩ := optAny_some h
  obtain ⟨st₁, h₁, h⟩ := optAny_some h
  obtain ⟨fr₁, hf₁, h⟩ := optAny_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hs₀, ha₀⟩, hp₁⟩, ha₁⟩, hkeep⟩ := h
  obtain ⟨store, accs, hx'⟩ := rowCtl_some hx
  exact ⟨st₀, st₁, fr₀, fr₁, store, accs, ctl, ce, h₀, hf₀, hs₀, ha₀, hx', hce, h₁, hf₁, hp₁, ha₁,
    keptAfter_sound hkeep⟩

/-- `ResultsKeptBetween` holds of code whose run is the root context's alone
when the run's machines show it (`keptRun`). -/
theorem resultsKept_of_run {T K : Type} (c : C) (r : Realization T Pt) (env : Env)
    (prog : Prog T K) (fn callee : String) (i j n : Nat) (hrun : rootRun c env n = true)
    (hkept : keptRun c r env prog fn callee i j n = true) :
    ResultsKeptBetween c r env prog fn callee i j := by
  intro m s st fr hm hs hfr hsite
  obtain ⟨k, hk, rfl⟩ := reaches_nthRoot hrun hm 0 (Nat.zero_le n) rfl
  have hs' : (nthRoot c env k).strands.find? (fun x => x.id == s) = some st := hs
  have hmem : st ∈ (nthRoot c env k).strands := List.mem_of_find?_eq_some hs'
  have hid0 := List.find?_some hs'
  have hid : st.id = s := by simpa using hid0
  subst hid
  have h1 := List.all_eq_true.mp hkept k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h2 := List.all_eq_true.mp h1 st hmem
  simp [hfr, hsite] at h2
  obtain ⟨b, hb, a, ha, h4⟩ := h2
  have hbk : b ≤ k := by omega
  have hab : a ≤ b := by omega
  obtain ⟨st₀, st₁, fr₀, fr₁, store, accs, ctl, ce, h₀, hf₀, hs₀, ha₀, hx, hce, h₁, hf₁, hp₁, ha₁,
    hkeep⟩ := keptFrom_sound h4
  exact ⟨nthRoot c env a, nthRoot c env b, st₀, st₁, fr₀, fr₁, store, accs, ctl, ce,
    nthRoot_le c env (Nat.zero_le a), nthRoot_le c env hab, nthRoot_le c env hbk, h₀, hf₀, hs₀,
    ha₀, hx, hce, h₁, hf₁, hp₁, ha₁, hkeep⟩

end Runs

/-! ## (a) `h(); h(); exit_now` -/

/-- A host where every host call's outcome is 7. -/
def hGives7 : Env := { inputs := { hostOutcome := fun _ _ => .owned (u8 7) } }

/-- (a): the second call's result is the status. -/
def twoH : Rows := Rows.ofFns [[
  fun a => .finish (.host "h" [] false (v a "x1") [] (0, 1)),
  fun a => .finish (.host "h" [] false (v a "x2") [] (0, 2)),
  fun a => exitWith (v a "x2") ]]

/-- (a) deduplicated: the second call copies the first call's result. -/
def twoHDeduped : Rows := twoH.put (0, 1) fun a => copyRow [v a "x1"] [v a "x2"] (0, 2)

def mainA : Fn FTy Clause := srcFn "main" (bodyOf [callOf "h", callOf "h", callOf "exit_now"])
def mainA' : Fn FTy Clause := srcFn "main" (bodyOf [callOf "h", .other, callOf "exit_now"])
def progA : Prog FTy Clause := [mainA, hostFn "h", exitFn]
def progA' : Prog FTy Clause := [mainA', hostFn "h", exitFn]
def layoutA : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2)]
def realA : Realization FTy Pt := realOf layoutA fun n => if n = "main" then some (0, 0) else none

theorem fnA_main : progA.fn? "main" = some mainA := by
  first | rfl | (simp [Prog.fn?, List.find?, progA, mainA, srcFn, hostFn, exitFn]; done)
theorem fnA_h : progA.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progA, mainA, srcFn, hostFn, exitFn]; done)
theorem fnA_exit : progA.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progA, mainA, srcFn, hostFn, exitFn]; done)
theorem fnA'_main : progA'.fn? "main" = some mainA' := by
  first | rfl | (simp [Prog.fn?, List.find?, progA', mainA', srcFn, hostFn, exitFn]; done)
theorem fnA'_h : progA'.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progA', mainA', srcFn, hostFn, exitFn]; done)
theorem fnA'_exit : progA'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progA', mainA', srcFn, hostFn, exitFn]; done)
theorem hostA_h : progA.isHost "h" = true := by
  first | rfl | ((rw [Prog.isHost, fnA_h]) <;> rfl) | (simp [Prog.isHost, fnA_h, hostFn]; done)

theorem entryA_main : realA.entry "main" = some (0, 0) := by
  first | rfl | decide | (simp [realA, realOf]; done)
theorem reachA : fnReach progA "h" = ["h"] := by
  first | rfl | decide

/-- The entry points of `realA`, in a program whose `main` has a body that
starts at node 0. -/
theorem entriesA {prog : Prog FTy Clause} {f₀ : Fn FTy Clause} {b₀ : BodyView FTy}
    (hf₀ : prog.fn? "main" = some f₀) (hb₀ : f₀.body = some b₀) (he₀ : b₀.entry = 0) :
    ∀ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy) (e : Pt),
      prog.fn? fn = some f → f.body = some b → realA.entry fn = some e →
      realA.site e = some (fn, b.entry) := by
  intro fn f b e hf hb he
  by_cases hm : fn = "main"
  · subst hm
    rw [entryA_main] at he
    cases he
    rw [hf₀] at hf
    cases hf
    rw [hb₀] at hb
    cases hb
    rw [he₀]
    first | rfl | decide
  · have hn : realA.entry fn = none := by simp [realA, realOf, hm]
    rw [hn] at he
    cases he

theorem siteA_0 {pt : Pt} (h : realA.site pt = some ("main", 0)) : pt = (0, 0) := by
  have hm := siteIn_mem layoutA pt _ h
  first
    | simpa [layoutA] using hm
    | (simp (config := { decide := true }) [layoutA] at hm; exact hm)
theorem siteA_1 {pt : Pt} (h : realA.site pt = some ("main", 1)) : pt = (0, 1) := by
  have hm := siteIn_mem layoutA pt _ h
  first
    | simpa [layoutA] using hm
    | (simp (config := { decide := true }) [layoutA] at hm; exact hm)

-- (a): both sides end with `exit_now(7)`, and the histories agree once `h`'s
-- events are left out and the counts renumbered.
theorem rowsA : ∀ n g, progA.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)
theorem rowsA' : ∀ n g, progA'.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)

#guard hostReach progA "h" == ["h"]
#guard exitOf (run twoH hGives7) == some 7
#guard exitOf (run twoHDeduped hGives7) == some 7
#guard normalizeHost (dropCalls (hostReach progA "h") [] (history (traceOf (run twoH hGives7)))) ==
  [Event.mk [] (.hostCall "exit_now" [u8 7] 0) [] false, Event.mk [] .ended [] false]
#guard sameUpToDedup progA "h" (run twoH hGives7) (run twoHDeduped hGives7)

example : OnlyCountedInputsDiffer hGives7 hGives7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (env : Env) : RealizesCalls twoH env progA realA := by
  refine realizesCalls_of twoH env progA realA layoutA (fun _ => rfl)
    ⟨?_, ?_, ?_, trivial⟩
    (destinations_of twoH env progA realA layoutA (fun _ => rfl) ⟨?_, ?_, ?_, trivial⟩)
  · exact site_at fnA_main rfl fun _ => node_host (by decide) (by decide) rfl fnA_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnA_main rfl fun _ => node_host (by decide) (by decide) rfl fnA_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnA_main rfl fun act => node_host (by decide) (by decide) rfl fnA_exit rfl
      (exitWith_ends (v act "x2"))
  · exact dest_at fnA_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsA)
  · exact dest_at fnA_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsA)
  · exact dest_at fnA_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)

example (env : Env) : RealizesCalls twoHDeduped env progA' realA := by
  refine realizesCalls_of twoHDeduped env progA' realA layoutA (fun _ => rfl)
    ⟨?_, ?_, ?_, trivial⟩
    (destinations_of twoHDeduped env progA' realA layoutA (fun _ => rfl) ⟨?_, ?_, ?_, trivial⟩)
  · exact site_at fnA'_main rfl fun _ => node_host (by decide) (by decide) rfl fnA'_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnA'_main rfl fun act => node_other (by decide) (by decide) rfl
      (rowEnds_copyRow (ctl := ownedByNoKind) (0, 2) trivial [v act "x1"] [v act "x2"])
  · exact site_at fnA'_main rfl fun act => node_host (by decide) (by decide) rfl fnA'_exit rfl
      (exitWith_ends (v act "x2"))
  · exact dest_at fnA'_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsA')
  · exact dest_at fnA'_main rfl fun act _ => rowEnds_copyRow (0, 2) (by exact trivial) [v act "x1"] [v act "x2"]
  · exact dest_at fnA'_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)

example : DedupedAt twoH twoHDeduped realA progA "main" "h" 0 1 := by
  refine ⟨fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteA_1 hs
  refine ⟨[v act "x1"], [v act "x2"], (0, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteA_0 hs'
    exact RowEnds.finish _
      ⟨⟨[], [v act "x1"], (0, 1)⟩, by rw [hostA_h]; exact callEnd_host _ _ _ _ _ _, rfl⟩
  · exact RowEnds.finish _
      ⟨⟨[], [v act "x2"], (0, 2)⟩, by rw [hostA_h]; exact callEnd_host _ _ _ _ _ _, rfl, rfl⟩

example : ArgsUnchangedBetween twoH realA hGives7 progA "main" "h" 0 1 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteA_0 hs] at hx
  rw [siteA_1 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [hostA_h, callEnd_host] at hc
  rw [hostA_h, callEnd_host] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

example : ControlCellsStructural twoH progA realA := by
  refine structural_of twoH progA realA layoutA (fun _ => rfl)
    ⟨"main", mainA, _, fnA_main, rfl, entryA_main, by first | rfl | decide⟩ (entriesA fnA_main rfl rfl)
    ⟨?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnA_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnA_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnA_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)

example : ControlCellsStructural twoHDeduped progA' realA := by
  refine structural_of twoHDeduped progA' realA layoutA (fun _ => rfl)
    ⟨"main", mainA', _, fnA'_main, rfl, entryA_main, by first | rfl | decide⟩
    (entriesA fnA'_main rfl rfl) ⟨?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnA'_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnA'_main rfl fun act =>
      rowEnds_copyRow (ctl := StructuralCtl realA "main" _ 1) (0, 2)
        (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
        [v act "x1"] [v act "x2"]
  · exact structural_at fnA'_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)

example : SuppliedCodeConfined twoH progA realA :=
  noSupplied twoH progA layoutA _ (by first | rfl | decide)

example : SuppliedCodeConfined twoHDeduped progA' realA :=
  noSupplied twoHDeduped progA' layoutA _ (by first | rfl | decide)

-- The machines an execution of `twoH` reaches are its root context's run,
-- and the first call's result is kept until the second call's node.
example : ResultsKeptBetween twoH realA hGives7 progA "main" "h" 0 1 :=
  resultsKept_of_run twoH realA hGives7 progA "main" "h" 0 1 6 (by decide +kernel)
    (by decide +kernel)

example : LicensedCreatesNone twoH progA realA "h" := by
  refine licensedCreates_of twoH progA layoutA _ "h" ⟨?_, ?_, ?_, trivial⟩ <;>
    exact fun hg => absurd hg (by rw [reachA]; decide)

example : LicensedSharesNone twoH progA realA "h" := by
  refine licensedShares_of twoH progA layoutA _ "h" ⟨?_, ?_, ?_, trivial⟩ <;>
    exact fun hg => absurd hg (by rw [reachA]; decide)

/-! ## (b) `f(); f(); g(); exit_now`, `f` holding `h(); h()` -/

/-- (b): `f` returns the second result of `h`; the entry runs `f` twice,
then the host function `g`, whose outcome is keyed by its count, and
`exit_now` with `g`'s result. -/
def fTwice : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 2)),
    fun a => .finish (.host "g" [] false (v a "y") [] (0, 3)),
    fun a => exitWith (v a "y") ],
  [ fun a => .finish (.host "h" [] false (v a "x1") [] (1, 1)),
    fun a => .finish (.host "h" [] false (v a "x2") [] (1, 2)),
    fun a => .consume (v a "x2") retOne ]
]

/-- (b) deduplicated: in each activation of `f` the second call copies the
first call's result, so the node runs twice and leaves out the counts 1 and 3
of the context's host calls. -/
def fTwiceDeduped : Rows := fTwice.put (1, 1) fun a => copyRow [v a "x1"] [v a "x2"] (1, 2)

def mainB : Fn FTy Clause :=
  srcFn "main" (bodyOf [callOf "f", callOf "f", callOf "g", callOf "exit_now"])
def fB : Fn FTy Clause := srcFn "f" (bodyOf [callOf "h", callOf "h", retU8])
def fB' : Fn FTy Clause := srcFn "f" (bodyOf [callOf "h", .other, retU8])
def progB : Prog FTy Clause := [mainB, fB, hostFn "h", hostFn "g", exitFn]
def progB' : Prog FTy Clause := [mainB, fB', hostFn "h", hostFn "g", exitFn]
def layoutB : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((1, 0), "f", 0), ((1, 1), "f", 1), ((1, 2), "f", 2)]
def realB : Realization FTy Pt :=
  realOf layoutB fun n => if n = "main" then some (0, 0) else if n = "f" then some (1, 0) else none

theorem fnB_main : progB.fn? "main" = some mainB := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_f : progB.fn? "f" = some fB := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_h : progB.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_g : progB.fn? "g" = some (hostFn "g") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_exit : progB.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB'_main : progB'.fn? "main" = some mainB := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_f : progB'.fn? "f" = some fB' := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_h : progB'.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_g : progB'.fn? "g" = some (hostFn "g") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_exit : progB'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem hostB_h : progB.isHost "h" = true := by
  first | rfl | ((rw [Prog.isHost, fnB_h]) <;> rfl) | (simp [Prog.isHost, fnB_h, hostFn]; done)
theorem entryB_f : realB.entry "f" = some (1, 0) := by
  first | rfl | decide | (simp [realB, realOf]; done)
theorem entryB_main : realB.entry "main" = some (0, 0) := by
  first | rfl | decide | (simp [realB, realOf]; done)
theorem reachB : fnReach progB "h" = ["h"] := by
  first | rfl | decide

/-- The entry points of `realB`, in a program whose `main` and `f` have
bodies that start at node 0. -/
theorem entriesB {prog : Prog FTy Clause} {f₀ f₁ : Fn FTy Clause} {b₀ b₁ : BodyView FTy}
    (hf₀ : prog.fn? "main" = some f₀) (hb₀ : f₀.body = some b₀) (he₀ : b₀.entry = 0)
    (hf₁ : prog.fn? "f" = some f₁) (hb₁ : f₁.body = some b₁) (he₁ : b₁.entry = 0) :
    ∀ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy) (e : Pt),
      prog.fn? fn = some f → f.body = some b → realB.entry fn = some e →
      realB.site e = some (fn, b.entry) := by
  intro fn f b e hf hb he
  by_cases hm : fn = "main"
  · subst hm
    rw [entryB_main] at he
    cases he
    rw [hf₀] at hf
    cases hf
    rw [hb₀] at hb
    cases hb
    rw [he₀]
    first | rfl | decide
  · by_cases hg : fn = "f"
    · subst hg
      rw [entryB_f] at he
      cases he
      rw [hf₁] at hf
      cases hf
      rw [hb₁] at hb
      cases hb
      rw [he₁]
      first | rfl | decide
    · have hn : realB.entry fn = none := by simp [realB, realOf, hm, hg]
      rw [hn] at he
      cases he

theorem siteB_f0 {pt : Pt} (h : realB.site pt = some ("f", 0)) : pt = (1, 0) := by
  have hm := siteIn_mem layoutB pt _ h
  first
    | simpa [layoutB] using hm
    | (simp (config := { decide := true }) [layoutB] at hm; exact hm)
theorem siteB_f1 {pt : Pt} (h : realB.site pt = some ("f", 1)) : pt = (1, 1) := by
  have hm := siteIn_mem layoutB pt _ h
  first
    | simpa [layoutB] using hm
    | (simp (config := { decide := true }) [layoutB] at hm; exact hm)

/-- The host of `fTwice`: `h` gives 7, and `g`, the context's fifth host call
(count 4), gives 5. -/
def gAtFour : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 4 then 5 else 7)) } }

/-- The inputs `fTwiceDeduped` runs under: the same host, with `g` now the
context's third host call (count 2). -/
def gAtTwo : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 2 then 5 else 7)) } }

-- (b): `g` produces 5 on both sides and the execution ends with 5; the
-- histories agree once `h`'s events are left out of both and each context's
-- remaining calls renumbered. A form that leaves out one run of counts,
-- shifting the later ones by its length, gives `g` the count 3 on one side
-- and 2 on the other, since the deduplicated runs are the counts 1 and 3.
theorem rowsB : ∀ n g, progB.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)
theorem rowsB' : ∀ n g, progB'.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)

#guard hostReach progB "h" == ["h"]
#guard exitOf (run fTwice gAtFour) == some 5
#guard exitOf (run fTwiceDeduped gAtTwo) == some 5
#guard normalizeHost (dropCalls (hostReach progB "h") [] (history (traceOf (run fTwice gAtFour)))) ==
  [ Event.mk [] (.hostNow "g" [] 0 (.owned (u8 5)) [] []) [] false, Event.mk [] (.hostCall "exit_now" [u8 5] 1) [] false,
    Event.mk [] .ended [] false ]
#guard sameUpToDedup progB "h" (run fTwice gAtFour) (run fTwiceDeduped gAtTwo)

example : OnlyCountedInputsDiffer gAtFour gAtTwo := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (env : Env) : RealizesCalls fTwice env progB realB := by
  refine realizesCalls_of fTwice env progB realB layoutB (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of fTwice env progB realB layoutB (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnB_main rfl fun act => node_source (by decide) (by decide) rfl fnB_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r1"] (0, 1) entryB_f rfl rfl))
  · exact site_at fnB_main rfl fun act => node_source (by decide) (by decide) rfl fnB_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r2"] (0, 2) entryB_f rfl rfl))
  · exact site_at fnB_main rfl fun _ => node_host (by decide) (by decide) rfl fnB_g rfl
      (RowEnds.finish _ (hostCallEnds_host "g" [] _ _ _))
  · exact site_at fnB_main rfl fun act => node_host (by decide) (by decide) rfl fnB_exit rfl
      (exitWith_ends (v act "y"))
  · exact site_at fnB_f rfl fun _ => node_host (by decide) (by decide) rfl fnB_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnB_f rfl fun _ => node_host (by decide) (by decide) rfl fnB_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnB_f rfl fun act => node_retConsumed (by decide) (by decide) rfl _ rfl rfl
  · exact dest_at fnB_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnB_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnB_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsB)
  · exact dest_at fnB_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnB_f rfl fun _ _ => RowEnds.finish _ (dest_host rowsB)
  · exact dest_at fnB_f rfl fun _ _ => RowEnds.finish _ (dest_host rowsB)
  · exact dest_at fnB_f rfl fun _ _ => RowEnds.consume _ _ fun h =>
      rowEnds_retOne h (fun _ => by exact trivial) (by exact trivial)

example (env : Env) : RealizesCalls fTwiceDeduped env progB' realB := by
  refine realizesCalls_of fTwiceDeduped env progB' realB layoutB (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of fTwiceDeduped env progB' realB layoutB (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnB'_main rfl fun act => node_source (by decide) (by decide) rfl fnB'_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r1"] (0, 1) entryB_f rfl rfl))
  · exact site_at fnB'_main rfl fun act => node_source (by decide) (by decide) rfl fnB'_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r2"] (0, 2) entryB_f rfl rfl))
  · exact site_at fnB'_main rfl fun _ => node_host (by decide) (by decide) rfl fnB'_g rfl
      (RowEnds.finish _ (hostCallEnds_host "g" [] _ _ _))
  · exact site_at fnB'_main rfl fun act => node_host (by decide) (by decide) rfl fnB'_exit rfl
      (exitWith_ends (v act "y"))
  · exact site_at fnB'_f rfl fun _ => node_host (by decide) (by decide) rfl fnB'_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnB'_f rfl fun act => node_other (by decide) (by decide) rfl
      (rowEnds_copyRow (ctl := ownedByNoKind) (1, 2) trivial [v act "x1"] [v act "x2"])
  · exact site_at fnB'_f rfl fun act => node_retConsumed (by decide) (by decide) rfl _ rfl rfl
  · exact dest_at fnB'_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnB'_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnB'_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsB')
  · exact dest_at fnB'_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnB'_f rfl fun _ _ => RowEnds.finish _ (dest_host rowsB')
  · exact dest_at fnB'_f rfl fun act _ => rowEnds_copyRow (1, 2) (by exact trivial) [v act "x1"] [v act "x2"]
  · exact dest_at fnB'_f rfl fun _ _ => RowEnds.consume _ _ fun h =>
      rowEnds_retOne h (fun _ => by exact trivial) (by exact trivial)

example : DedupedAt fTwice fTwiceDeduped realB progB "f" "h" 0 1 := by
  refine ⟨fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteB_f1 hs
  refine ⟨[v act "x1"], [v act "x2"], (1, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteB_f0 hs'
    exact RowEnds.finish _
      ⟨⟨[], [v act "x1"], (1, 1)⟩, by rw [hostB_h]; exact callEnd_host _ _ _ _ _ _, rfl⟩
  · exact RowEnds.finish _
      ⟨⟨[], [v act "x2"], (1, 2)⟩, by rw [hostB_h]; exact callEnd_host _ _ _ _ _ _, rfl, rfl⟩

example : ArgsUnchangedBetween fTwice realB gAtFour progB "f" "h" 0 1 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteB_f0 hs] at hx
  rw [siteB_f1 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [hostB_h, callEnd_host] at hc
  rw [hostB_h, callEnd_host] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

example : ControlCellsStructural fTwice progB realB := by
  refine structural_of fTwice progB realB layoutB (fun _ => rfl)
    ⟨"main", mainB, _, fnB_main, rfl, entryB_main, by first | rfl | decide⟩
    (entriesB fnB_main rfl rfl fnB_f rfl rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnB_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 3) 3 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at fnB_f rfl fun _ => RowEnds.finish _
      (structural_next (1, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB_f rfl fun _ => RowEnds.finish _
      (structural_next (1, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB_f rfl fun _ =>
      RowEnds.consume _ _ fun h =>
        rowEnds_retOne h (fun _ => by exact structural_end rfl rfl) (by exact trivial)

example : ControlCellsStructural fTwiceDeduped progB' realB := by
  refine structural_of fTwiceDeduped progB' realB layoutB (fun _ => rfl)
    ⟨"main", mainB, _, fnB'_main, rfl, entryB_main, by first | rfl | decide⟩
    (entriesB fnB'_main rfl rfl fnB'_f rfl rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnB'_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB'_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB'_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 3) 3 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB'_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at fnB'_f rfl fun _ => RowEnds.finish _
      (structural_next (1, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnB'_f rfl fun act =>
      rowEnds_copyRow (ctl := StructuralCtl realB "f" _ 1) (1, 2)
        (structural_next (1, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
        [v act "x1"] [v act "x2"]
  · exact structural_at fnB'_f rfl fun _ =>
      RowEnds.consume _ _ fun h =>
        rowEnds_retOne h (fun _ => by exact structural_end rfl rfl) (by exact trivial)

example : SuppliedCodeConfined fTwice progB realB :=
  noSupplied fTwice progB layoutB _ (by first | rfl | decide)

example : SuppliedCodeConfined fTwiceDeduped progB' realB :=
  noSupplied fTwiceDeduped progB' layoutB _ (by first | rfl | decide)

-- In each of `f`'s two activations, the first call's result is kept until
-- the second call's node.
example : ResultsKeptBetween fTwice realB gAtFour progB "f" "h" 0 1 :=
  resultsKept_of_run fTwice realB gAtFour progB "f" "h" 0 1 14 (by decide +kernel)
    (by decide +kernel)

example : LicensedCreatesNone fTwice progB realB "h" := by
  refine licensedCreates_of fTwice progB layoutB _ "h" ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact fun hg => absurd hg (by rw [reachB]; decide)

example : LicensedSharesNone fTwice progB realB "h" := by
  refine licensedShares_of fTwice progB layoutB _ "h" ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact fun hg => absurd hg (by rw [reachB]; decide)

/-! ## (c) `g(); g(); k(); exit_now`, `g` a function whose body is `return h()` -/

/-- (c): `g`, a function with a definition and an empty row, returns the
outcome of the host function `h`; the entry calls `g` twice, then the host
function `k`, which `g` does not reach, then `exit_now` with `k`'s
result. -/
def gTwice : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 2)),
    fun a => .finish (.host "k" [] false (v a "y") [] (0, 3)),
    fun a => exitWith (v a "y") ],
  [ fun a => .finish (.host "h" [] false (v a "x") [] (1, 1)),
    fun a => .consume (v a "x") retOne ]
]

/-- (c) deduplicated: the second call of `g` copies the first call's result,
one step where the call took three, and makes no host call. -/
def gTwiceDeduped : Rows := gTwice.put (0, 1) fun a => copyRow [v a "r1"] [v a "r2"] (0, 2)

def mainC : Fn FTy Clause :=
  srcFn "main" (bodyOf [callOf "g", callOf "g", callOf "k", callOf "exit_now"])
def mainC' : Fn FTy Clause :=
  srcFn "main" (bodyOf [callOf "g", .other, callOf "k", callOf "exit_now"])
def gC : Fn FTy Clause := srcFn "g" (bodyOf [callOf "h", retU8])
def progC : Prog FTy Clause := [mainC, gC, hostFn "h", hostFn "k", exitFn]
def progC' : Prog FTy Clause := [mainC', gC, hostFn "h", hostFn "k", exitFn]
def layoutC : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((1, 0), "g", 0), ((1, 1), "g", 1)]
def realC : Realization FTy Pt :=
  realOf layoutC fun n => if n = "main" then some (0, 0) else if n = "g" then some (1, 0) else none

theorem fnC_main : progC.fn? "main" = some mainC := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_g : progC.fn? "g" = some gC := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_h : progC.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_k : progC.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_exit : progC.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_main : progC'.fn? "main" = some mainC' := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_g : progC'.fn? "g" = some gC := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_h : progC'.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_k : progC'.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_exit : progC'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem hostC_g : progC.isHost "g" = false := by
  first | rfl | ((rw [Prog.isHost, fnC_g]) <;> rfl) | (simp [Prog.isHost, fnC_g, gC, srcFn]; done)
theorem entryC_g : realC.entry "g" = some (1, 0) := by
  first | rfl | decide | (simp [realC, realOf]; done)
theorem entryC_main : realC.entry "main" = some (0, 0) := by
  first | rfl | decide | (simp [realC, realOf]; done)
theorem reachC : fnReach progC "g" = ["g", "h"] := by
  first | rfl | decide

/-- The entry points of `realC`, in a program whose `main` and `g` have
bodies that start at node 0. -/
theorem entriesC {prog : Prog FTy Clause} {f₀ f₁ : Fn FTy Clause} {b₀ b₁ : BodyView FTy}
    (hf₀ : prog.fn? "main" = some f₀) (hb₀ : f₀.body = some b₀) (he₀ : b₀.entry = 0)
    (hf₁ : prog.fn? "g" = some f₁) (hb₁ : f₁.body = some b₁) (he₁ : b₁.entry = 0) :
    ∀ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy) (e : Pt),
      prog.fn? fn = some f → f.body = some b → realC.entry fn = some e →
      realC.site e = some (fn, b.entry) := by
  intro fn f b e hf hb he
  by_cases hm : fn = "main"
  · subst hm
    rw [entryC_main] at he
    cases he
    rw [hf₀] at hf
    cases hf
    rw [hb₀] at hb
    cases hb
    rw [he₀]
    first | rfl | decide
  · by_cases hg : fn = "g"
    · subst hg
      rw [entryC_g] at he
      cases he
      rw [hf₁] at hf
      cases hf
      rw [hb₁] at hb
      cases hb
      rw [he₁]
      first | rfl | decide
    · have hn : realC.entry fn = none := by simp [realC, realOf, hm, hg]
      rw [hn] at he
      cases he

theorem siteC_0 {pt : Pt} (h : realC.site pt = some ("main", 0)) : pt = (0, 0) := by
  have hm := siteIn_mem layoutC pt _ h
  first
    | simpa [layoutC] using hm
    | (simp (config := { decide := true }) [layoutC] at hm; exact hm)
theorem siteC_1 {pt : Pt} (h : realC.site pt = some ("main", 1)) : pt = (0, 1) := by
  have hm := siteIn_mem layoutC pt _ h
  first
    | simpa [layoutC] using hm
    | (simp (config := { decide := true }) [layoutC] at hm; exact hm)

/-- The inputs of `gTwice`: `h` gives 7; `k`, the context's third host call
(count 2), gives 5; and the trusted base exhausts the context once it has
taken seven steps, the last of them `k`'s call, before `exit_now`. -/
def envC : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 2 then 5 else 7)) },
    exhaust := fun s n => s == [] && n == 7 }

/-- The inputs `gTwiceDeduped` runs under: `k` is now the context's second
host call (count 1), and its call the context's fifth step, since the copy
takes one step where the call of `g` took three. -/
def envC' : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 1 then 5 else 7)) },
    exhaust := fun s n => s == [] && n == 5 }

-- (c): `g` reaches `h`, so `h`'s events are the ones left out, and `k`'s
-- stay. The original ends exhausted after `k`'s call, and so does the
-- deduplicated code under inputs whose exhaustion comes two steps earlier;
-- under the original's own inputs it goes on to `exit_now`, so exhaustion
-- is among the inputs the deduplication shifts. Leaving out the events of
-- the callee `g` alone, which makes no host call itself, keeps `h`'s, and
-- the two histories differ.
theorem rowsC : ∀ n g, progC.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)
theorem rowsC' : ∀ n g, progC'.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)

#guard hostReach progC "g" == ["h"]
#guard (match run gTwice envC with
  | .stopped ss _ => ss == [([], Stop.exhausted)]
  | _ => false)
#guard normalizeHost (dropCalls (hostReach progC "g") [] (history (traceOf (run gTwice envC)))) ==
  [ Event.mk [] (.hostNow "k" [] 0 (.owned (u8 5)) [] []) [] false ]
#guard sameUpToDedup progC "g" (run gTwice envC) (run gTwiceDeduped envC')
#guard exitOf (run gTwiceDeduped envC) == some 7
#guard !sameUpToDedup progC "g" (run gTwice envC) (run gTwiceDeduped envC)

example : OnlyCountedInputsDiffer envC envC' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (env : Env) : RealizesCalls gTwice env progC realC := by
  refine realizesCalls_of gTwice env progC realC layoutC (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of gTwice env progC realC layoutC (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnC_main rfl fun act => node_source (by decide) (by decide) rfl fnC_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realC _ _ (1, 0) [] [v act "r1"] (0, 1) entryC_g rfl rfl))
  · exact site_at fnC_main rfl fun act => node_source (by decide) (by decide) rfl fnC_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realC _ _ (1, 0) [] [v act "r2"] (0, 2) entryC_g rfl rfl))
  · exact site_at fnC_main rfl fun _ => node_host (by decide) (by decide) rfl fnC_k rfl
      (RowEnds.finish _ (hostCallEnds_host "k" [] _ _ _))
  · exact site_at fnC_main rfl fun act => node_host (by decide) (by decide) rfl fnC_exit rfl
      (exitWith_ends (v act "y"))
  · exact site_at fnC_g rfl fun _ => node_host (by decide) (by decide) rfl fnC_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnC_g rfl fun act => node_retConsumed (by decide) (by decide) rfl _ rfl rfl
  · exact dest_at fnC_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnC_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnC_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsC)
  · exact dest_at fnC_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnC_g rfl fun _ _ => RowEnds.finish _ (dest_host rowsC)
  · exact dest_at fnC_g rfl fun _ _ => RowEnds.consume _ _ fun h =>
      rowEnds_retOne h (fun _ => by exact trivial) (by exact trivial)

example (env : Env) : RealizesCalls gTwiceDeduped env progC' realC := by
  refine realizesCalls_of gTwiceDeduped env progC' realC layoutC (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of gTwiceDeduped env progC' realC layoutC (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnC'_main rfl fun act => node_source (by decide) (by decide) rfl fnC'_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realC _ _ (1, 0) [] [v act "r1"] (0, 1) entryC_g rfl rfl))
  · exact site_at fnC'_main rfl fun act => node_other (by decide) (by decide) rfl
      (rowEnds_copyRow (ctl := ownedByNoKind) (0, 2) trivial [v act "r1"] [v act "r2"])
  · exact site_at fnC'_main rfl fun _ => node_host (by decide) (by decide) rfl fnC'_k rfl
      (RowEnds.finish _ (hostCallEnds_host "k" [] _ _ _))
  · exact site_at fnC'_main rfl fun act => node_host (by decide) (by decide) rfl fnC'_exit rfl
      (exitWith_ends (v act "y"))
  · exact site_at fnC'_g rfl fun _ => node_host (by decide) (by decide) rfl fnC'_h rfl
      (RowEnds.finish _ (hostCallEnds_host "h" [] _ _ _))
  · exact site_at fnC'_g rfl fun act => node_retConsumed (by decide) (by decide) rfl _ rfl rfl
  · exact dest_at fnC'_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnC'_main rfl fun act _ => rowEnds_copyRow (0, 2) (by exact trivial) [v act "r1"] [v act "r2"]
  · exact dest_at fnC'_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsC')
  · exact dest_at fnC'_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnC'_g rfl fun _ _ => RowEnds.finish _ (dest_host rowsC')
  · exact dest_at fnC'_g rfl fun _ _ => RowEnds.consume _ _ fun h =>
      rowEnds_retOne h (fun _ => by exact trivial) (by exact trivial)

example : DedupedAt gTwice gTwiceDeduped realC progC "main" "g" 0 1 := by
  refine ⟨fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteC_1 hs
  refine ⟨[v act "r1"], [v act "r2"], (0, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteC_0 hs'
    exact RowEnds.finish _
      ⟨⟨[], [v act "r1"], (0, 1)⟩, by rw [hostC_g]; exact callEnd_call _ _ _ _ _, rfl⟩
  · exact RowEnds.finish _
      ⟨⟨[], [v act "r2"], (0, 2)⟩, by rw [hostC_g]; exact callEnd_call _ _ _ _ _, rfl, rfl⟩

example : ArgsUnchangedBetween gTwice realC envC progC "main" "g" 0 1 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteC_0 hs] at hx
  rw [siteC_1 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [hostC_g, callEnd_call] at hc
  rw [hostC_g, callEnd_call] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

example : ControlCellsStructural gTwice progC realC := by
  refine structural_of gTwice progC realC layoutC (fun _ => rfl)
    ⟨"main", mainC, _, fnC_main, rfl, entryC_main, by first | rfl | decide⟩
    (entriesC fnC_main rfl rfl fnC_g rfl rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnC_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 3) 3 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at fnC_g rfl fun _ => RowEnds.finish _
      (structural_next (1, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC_g rfl fun _ =>
      RowEnds.consume _ _ fun h =>
        rowEnds_retOne h (fun _ => by exact structural_end rfl rfl) (by exact trivial)

example : ControlCellsStructural gTwiceDeduped progC' realC := by
  refine structural_of gTwiceDeduped progC' realC layoutC (fun _ => rfl)
    ⟨"main", mainC', _, fnC'_main, rfl, entryC_main, by first | rfl | decide⟩
    (entriesC fnC'_main rfl rfl fnC'_g rfl rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnC'_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC'_main rfl fun act =>
      rowEnds_copyRow (ctl := StructuralCtl realC "main" _ 1) (0, 2)
        (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
        [v act "r1"] [v act "r2"]
  · exact structural_at fnC'_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 3) 3 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC'_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at fnC'_g rfl fun _ => RowEnds.finish _
      (structural_next (1, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnC'_g rfl fun _ =>
      RowEnds.consume _ _ fun h =>
        rowEnds_retOne h (fun _ => by exact structural_end rfl rfl) (by exact trivial)

example : SuppliedCodeConfined gTwice progC realC :=
  noSupplied gTwice progC layoutC _ (by first | rfl | decide)

example : SuppliedCodeConfined gTwiceDeduped progC' realC :=
  noSupplied gTwiceDeduped progC' layoutC _ (by first | rfl | decide)

-- `g`'s first result is kept in `r1` until the second call's node, across
-- the steps of `g`'s first activation.
example : ResultsKeptBetween gTwice realC envC progC "main" "g" 0 1 :=
  resultsKept_of_run gTwice realC envC progC "main" "g" 0 1 10 (by decide +kernel)
    (by decide +kernel)

-- `g` and `h` are the functions a call of `g` may run, and `g`'s rows create
-- nothing and make no shared effect.
example : LicensedCreatesNone gTwice progC realC "g" := by
  refine licensedCreates_of gTwice progC layoutC _ "g" ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun _ _ => RowEnds.finish _ trivial
  · exact fun _ _ => RowEnds.consume _ _ fun h =>
      rowEnds_retOne h (fun _ => by exact trivial) (by exact trivial)

example : LicensedSharesNone gTwice progC realC "g" := by
  refine licensedShares_of gTwice progC layoutC _ "g" ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun hg => absurd hg (by rw [reachC]; decide)
  · exact fun _ _ => RowSharesNone.finish _ trivial
  · exact fun _ _ => RowSharesNone.consume _ _ fun h => rowSharesNone_retOne h

end Probe.Dedup
