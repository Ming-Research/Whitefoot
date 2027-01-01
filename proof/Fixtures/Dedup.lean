import Whitefoot.CallProof.Covers
import Whitefoot.CallStatements
import Whitefoot.FairEnd
import Fixtures.Calls

/-!
# Probes of EFF-3's licence to deduplicate an equal call

EFF-3's sentence on deduplicating a licensed call with an equal one; no
conformance case runs a deduplicated program. Each program runs by the
machine as code `c` and as the code `c'` that deduplicates one of its calls.

- (a) A loop whose body calls `g` twice, then a host function: the
  deduplicated node runs once in each iteration, and both codes make the same
  host calls under the same inputs.
- (b) `g` reaches an overlap site, and the caller then reaches one of its own
  and starts a context: the deduplicated code names the later strands
  otherwise, and is observed the same under the renaming that says so.
- (c) `stamp(clock)` reads the clock it is given, so EFF-3 gives no licence
  [EXEC-7], and the deduplicated code ends otherwise.
- (d) A row that returns the number of its activation, which no program's row
  does: the reason `PureLicenceSound` takes `RowsFollowRenaming`.
- A pair returned into exchanged destinations. The two executions agree
  through the exit call, including its argument and the status.

The `#guard`s check the conclusion of `PureLicenceSound` on (a) and (b)
(`SameObserved` under `Inputs.rename`), and that it fails where a condition
does. The `example`s make (a) a case of the statement: they prove each premise
of the calls and of the callee's code, `RealizesCalls`,
`ControlCellsStructural`, `SuppliedCodeConfined`, `RowsFollowRenaming` and
`DedupedAt` among them, and for (b) the callee's four conditions,
`RealizesCalls` and `DedupedAt`. They do not prove what the other parts owe of
every program: `Accepted`, `RowCoverHyp`, `SafeRuns` and the two of the
overlap cells.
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

def isRef : CallArg → Bool
  | .ref _ => true
  | .byValue .. => false

def passesRefs (site : CallSite) : Bool := site.args.all isRef

/-- Whether each call of a program passes references only. -/
def refsOnly {T K : Type} (prog : Prog T K) : Bool :=
  prog.all fun f => f.body.all fun b => b.nodes.all fun n => n.callSite?.all passesRefs

/-- Such a program passes no integer by value. -/
theorem valueArgs_none {T K C : Type} [Code C Pt] {c : C} {env : Env} {prog : Prog T K} {r : Realization T Pt}
    (refs : refsOnly prog = true) : ValueArgsRealized c env prog r := by
  intro m s st fr fn i f b site store evs ctl args _ _ hf hb call _ _ k move place offsets v bits signed z arg
  exfalso
  have body : (f.body.all fun b => b.nodes.all fun n => n.callSite?.all passesRefs) = true :=
    List.all_eq_true.mp refs f (List.mem_of_find?_eq_some hf)
  rw [hb] at body
  have node : (b.node i).callSite?.all passesRefs = true :=
    List.all_eq_true.mp body _ (CallProof.call_node_mem call)
  rw [call] at node
  have ref : isRef (.byValue move place offsets v) = true := List.all_eq_true.mp node _ (List.mem_of_getElem? arg)
  cases ref

/-- Code realizes a program's calls when the node at each point its layout
lists is realized, its calls name their nodes' places and pass references
only. -/
theorem realizesCalls_of {T K C : Type} [DecidableEq T] [Code C Pt] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T Pt) (l : List (Pt × String × Nat)) (hsite : ∀ pt, r.site pt = siteIn l pt)
    (h : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn T K) (b : BodyView T),
      prog.fn? fn = some f → f.body = some b → NodeRealized c prog r f b pt act i) l)
    (hd : DestinationsRealized c env prog r) (refs : refsOnly prog = true := by first | rfl | decide +kernel) :
    RealizesCalls c env prog r := by
  refine ⟨?_, hd, valueArgs_none refs⟩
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

/-- An end of the execution by a host call, at a call node that contributes
nothing, with no destination. -/
theorem dest_end {prog : Prog FTy Clause} {places : CodePath → List Place} {act : ActId} {site : CallSite}
    {d : Nat} {fn : String} {args : List Owned} {status : Held} :
    CallControlRealized prog places act (.call site d) []
      (.endExecution fn args status : Control Pt) := by
  show ResultsTo places act [] []
  exact resultsTo_nil fun _ hd => nomatch hd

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
  RowEnds.read _ _ fun _ => RowEnds.finish _ (Or.inr ⟨rfl, _, _, _, rfl⟩)

/-- A call of `g`'s entry with one destination for each of its results ends
a call node of it that starts no strand. -/
theorem sourceCallEnds_call (r : Realization FTy Pt) (g : Fn FTy Clause) (site : CallSite) (e : Pt)
    (args : List (String × Held)) (dests : List Place) (resume : Pt)
    (he : r.entry site.callee = some e) (hs : site.starts = false)
    (hd : dests.length = g.boundary.results.length) :
    sourceCallEnds r g site (.call e args dests resume) :=
  ⟨e, args, he, Or.inl ⟨hs, dests, resume, rfl, hd⟩⟩

private theorem ends_reads {ctl : Control Pt → Prop} {out : String → Prop}
    (ps : List Place) (k : List Held → Row Pt) (h : ∀ vs, RowEnds ctl out (k vs)) :
    RowEnds ctl out (readResults ps k) := by
  induction ps generalizing k with
  | nil => exact h []
  | cons p ps ih => exact .read _ _ fun v => ih _ fun vs => h (v :: vs)

/-- A copy calls nothing and goes on at `next`. -/
theorem rowEnds_copyRow {ctl : Control Pt → Prop} {out : String → Prop} (next : Pt)
    (h : ctl (.goto next)) (src dst : List Place) : RowEnds ctl out (copyRow src dst next) := by
  unfold copyRow
  apply ends_reads
  intro vs
  induction dst.zip vs with
  | nil => exact .finish _ h
  | cons w ws ih => exact .write _ _ _ ih

theorem callEnd_call (e : Pt) (args : List (String × Held)) (ds : List Place) (n : Pt) :
    callEnd (.call e args ds n) = some ⟨args.map (·.2), ds, n⟩ := rfl

/-- The comparison of `PureLicenceSound` on two runs: the second is observed
as the first under the renaming `r`. -/
def sameUpTo (r : Renaming) (o o' : Outcome Pt) : Bool :=
  decide (SameObserved r (traceOf o) (traceOf o') (machineOf o).ended (machineOf o').ended)

/-! ## The structural premises over a layout -/

/-- What `ControlCellsStructural` asks of a control at node `i` of `fn`'s
body `b`: each point it goes on at is placed at a successor of `i` in `fn`
and each member entry of an overlapped run at a node of `fn` its entry
reaches, or it is where
a member of `fn` ends. -/
abbrev StructuralCtl {T P : Type} (r : Realization T P) (fn : String) (b : BodyView T) (i : Nat)
    (ctl : Control P) : Prop :=
  (∀ n ∈ ctl.continuations, (∃ j, r.site n = some (fn, j) ∧ ∃ k ∈ b.succ i, EntryPath b k j) ∨ r.memberEnd n = some fn) ∧
    ∀ n ∈ ctl.memberEntries,
      (∃ j, r.site n = some (fn, j) ∧ j ∈ reachableVertices b) ∨ r.memberEnd n = some fn

/-- A control that goes on at one point, placed at a successor. -/
theorem structural_next {T P : Type} {r : Realization T P} {fn : String} {b : BodyView T} {i : Nat}
    {ctl : Control P} (n : P) (j : Nat) (hc : ctl.continuations = [n])
    (hm : ctl.memberEntries = []) (hs : r.site n = some (fn, j)) (hj : j ∈ b.succ i ∧ j < b.nodes.length) :
    StructuralCtl r fn b i ctl := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hc, List.mem_singleton] at hx
    rw [hx]
    exact .inl ⟨j, hs, j, hj.1, .here hj.2⟩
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
    (hnum : prog.all (fun f => f.body.all BodyView.numbered) = true ∧
      prog.all (fun f => f.body.all fun b => decide (b.entry < b.nodes.length)) = true) :
    ControlCellsStructural c prog r := by
  have inside (fn : String) (f : Fn FTy Clause) (b : BodyView FTy)
      (hf : prog.fn? fn = some f) (hb : f.body = some b) : EntryPath b b.entry b.entry := by
    have ok := List.all_eq_true.mp hnum.2 f (List.mem_of_find?_eq_some hf)
    rw [hb] at ok
    exact .here (of_decide_eq_true ok)
  obtain ⟨fn, f, b, hf, hb, he, hs⟩ := hcode
  refine ⟨⟨fn, f, b, hf, hb, he, _, hs, inside fn f b hf hb⟩,
    fun x g v e a d u => ⟨_, hentry x g v e a d u, inside x g v a d⟩, ?_, numbered_of prog hnum.1⟩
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

/-- What each row at a point a layout lists, of a function the callee may
run, meets, the row at every point of such a function meets: the form of the
licence's conditions on the callee's code. -/
theorem calleeRows_of {prog : Prog FTy Clause} {l : List (Pt × String × Nat)}
    {e : String → Option Pt} {callee : String} (Q : Row Pt → Prop) (c : Rows)
    (h : EachSite (fun pt g _ => g ∈ fnReach prog callee → ∀ act, Q (Code.rowAt c pt act)) l) :
    ∀ (pt : Pt) (act : ActId), CalleePoint prog (realOf l e) callee pt → Q (Code.rowAt c pt act) := by
  intro pt act hc
  obtain ⟨g, hg, hpt⟩ := hc
  rcases hpt with ⟨i, hi⟩ | hs
  · exact eachSite_mem _ pt g i l h (siteIn_mem l pt (g, i) hi) hg act
  · cases hs

/-! ## Rows that follow a renaming -/

/-- A row function gives a renamed activation the renamed row. -/
def Follows (row : ActId → Row Pt) : Prop :=
  ∀ (r : Renaming) (act : ActId), row (r.act.to act) = (row act).rename r

/-- Every row of a function's list meets `Q`. -/
def EachRow (Q : (ActId → Row Pt) → Prop) : List (ActId → Row Pt) → Prop
  | [] => True
  | row :: rows => Q row ∧ EachRow Q rows

/-- Every row of every function meets `Q`. -/
def EachFn (Q : (ActId → Row Pt) → Prop) : List (List (ActId → Row Pt)) → Prop
  | [] => True
  | rows :: fns => EachRow Q rows ∧ EachFn Q fns

theorem eachRow_mem {Q : (ActId → Row Pt) → Prop} {row : ActId → Row Pt} :
    ∀ {rows : List (ActId → Row Pt)}, EachRow Q rows → row ∈ rows → Q row
  | [], _, hm => by cases hm
  | _ :: _, h, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact eachRow_mem h.2 hm

theorem eachFn_mem {Q : (ActId → Row Pt) → Prop} {rows : List (ActId → Row Pt)} :
    ∀ {fns : List (List (ActId → Row Pt))}, EachFn Q fns → rows ∈ fns → EachRow Q rows
  | [], _, hm => by cases hm
  | _ :: _, h, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact eachFn_mem h.2 hm

/-- The row of a script at a point is one of its rows, or not defined for a
reason that names no activation. -/
theorem rowOf_cases (fns : List (List (ActId → Row Pt))) (pt : Pt) :
    (∃ rows ∈ fns, ∃ row ∈ rows, ∀ act, (⟨fns⟩ : Script).rowOf pt act = row act) ∨
      ∃ why, ∀ act, (⟨fns⟩ : Script).rowOf pt act = .outside why := by
  cases hf : fns[pt.1]? with
  | none => exact Or.inr ⟨_, fun act => by simp only [Script.rowOf, hf]; rfl⟩
  | some rows =>
    cases hr : rows[pt.2]? with
    | none => exact Or.inr ⟨"no row at this point", fun act => by simp [Script.rowOf, hf, hr]⟩
    | some row =>
      exact Or.inl ⟨rows, List.mem_of_getElem? hf, row, List.mem_of_getElem? hr,
        fun act => by simp [Script.rowOf, hf, hr]⟩

theorem rowsFollow_ofFns (fns : List (List (ActId → Row Pt))) (h : EachFn Follows fns) :
    RowsFollowRenaming (Rows.ofFns fns) := by
  intro r pt act
  show (⟨fns⟩ : Script).rowOf pt (r.act.to act) = ((⟨fns⟩ : Script).rowOf pt act).rename r
  rcases rowOf_cases fns pt with ⟨rows, hrows, row, hrow, heq⟩ | ⟨why, heq⟩
  · rw [heq, heq]
    exact eachRow_mem (eachFn_mem h hrows) hrow r act
  · rw [heq, heq]
    rfl

/-- A row whose accesses and control name bindings and values that hold no
handle follows a renaming by computation. -/
macro "row_names" : tactic =>
  `(tactic| (intro _ _; first | rfl | (simp [Row.rename, Control.rename, renameArgs, Held.rename,
      Owned.rename, Owned.renameStrands, v, u8, Place.binding, Place.rename, Root.rename]; done)))

/-- A read follows a renaming when what follows it does, from each value
under its old names. -/
theorem follows_read (x : String) (k : ActId → Held → Row Pt)
    (hk : ∀ (r : Renaming) (act : ActId) (h : Held),
      k (r.act.to act) h = (k act (h.rename r.symm)).rename r) :
    Follows fun a => .read (v a x) (k a) := by
  intro r act
  show Row.read (v (r.act.to act) x) (k (r.act.to act)) =
    Row.read (v (r.act.to act) x) fun h => (k act (h.rename r.symm)).rename r
  exact congrArg (Row.read (v (r.act.to act) x)) (funext fun h => hk r act h)

theorem exitArgs_rename (r : Renaming) (h : Held) :
    (exitArgs (h.rename r.symm)).map (Owned.rename r) = exitArgs h := by
  cases h with
  | owned o =>
    show [((o.rename r.symm).rename r)] = [o]
    rw [Owned.rename_symm]
  | ref _ _ => rfl
  | range _ _ _ => rfl

theorem exitStatus_rename (r : Renaming) (h : Held) :
    (exitStatus (h.rename r.symm)).rename r = exitStatus h := by
  cases h with
  | owned o =>
    show Held.owned (.agg false 0 (.full ((o.rename r.symm).rename r) .nil)) = _
    rw [Owned.rename_symm]
    rfl
  | ref p ks => exact Held.rename_symm r (.ref p ks)
  | range b es ks => exact Held.rename_symm r (.range b es ks)

theorem follows_exitWith (x : String) : Follows fun a => exitWith (v a x) := by
  refine follows_read x (fun _ h => .finish (.endExecution "exit_now" (exitArgs h) (exitStatus h))) ?_
  intro r _ h
  show Row.finish (.endExecution "exit_now" (exitArgs h) (exitStatus h)) =
    Row.finish (.endExecution "exit_now" ((exitArgs (h.rename r.symm)).map (Owned.rename r))
      ((exitStatus (h.rename r.symm)).rename r))
  rw [exitArgs_rename, exitStatus_rename]

/-! ## Reading a layout back -/

/-- The entry point a list gives a function. -/
def entryIn : List (String × Pt) → String → Option Pt
  | [], _ => none
  | (n, e) :: l, fn => if n = fn then some e else entryIn l fn

theorem entryIn_mem (l : List (String × Pt)) (fn : String) (e : Pt) (h : entryIn l fn = some e) :
    (fn, e) ∈ l := by
  induction l with
  | nil => simp [entryIn] at h
  | cons x l ih =>
    obtain ⟨n, e'⟩ := x
    unfold entryIn at h
    by_cases hn : n = fn
    · rw [ite_eq_left hn] at h
      cases h
      cases hn
      exact List.Mem.head _
    · rw [ite_eq_right hn] at h
      exact List.Mem.tail _ (ih h)

/-- Each function a list gives an entry point has it at its body's entry,
when a check of the list says so. -/
theorem entries_of {prog : Prog FTy Clause} {l : List (Pt × String × Nat)} {es : List (String × Pt)}
    (h : (es.all fun x => (prog.fn? x.1).all fun f => f.body.all fun b =>
      decide (siteIn l x.2 = some (x.1, b.entry))) = true) :
    ∀ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy) (e : Pt),
      prog.fn? fn = some f → f.body = some b → (realOf l (entryIn es)).entry fn = some e →
      (realOf l (entryIn es)).site e = some (fn, b.entry) := by
  intro fn f b e hf hb he
  show siteIn l e = some (fn, b.entry)
  have h1 := List.all_eq_true.mp h (fn, e) (entryIn_mem es fn e he)
  simpa [hf, hb] using h1

/-- The one point a layout places at a node. -/
theorem site_eq {l : List (Pt × String × Nat)} {pt pt₀ : Pt} {x : String × Nat}
    (h : siteIn l pt = some x) (hu : (l.all fun e => decide (e.2 = x → e.1 = pt₀)) = true) : pt = pt₀ :=
  of_decide_eq_true (List.all_eq_true.mp hu _ (siteIn_mem l pt x h)) rfl

/-- A return node whose row returns the value `x` at once, in a function with
one result. -/
theorem node_retValue {T K C P : Type} [Code C P] {c : C} {prog : Prog T K} {r : Realization T P}
    {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {i : Nat} {w : List (PassMode × T)}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .ret w) (x : Owned)
    (hrow : Code.rowAt c pt act = .finish (.ret [x])) (hone : f.boundary.results.length = 1) :
    NodeRealized c prog r f b pt act i :=
  node_ret hi hr hn (fun k => k [Held.owned x]) (fun rs => retOne (rs.headD (.owned .unit))) hrow
    (fun _ => ReachesWith.here [Held.owned x] hone.symm)
    (fun rs hrs => Or.inl (by
      obtain ⟨y, rfl⟩ := single_of_length rs (hrs.trans hone)
      exact returnsHeld_one y))

/-- A body whose node `k` has the edges `edges` gives at `k`. -/
def bodyWith (nodes : List (NodeView FTy)) (edges : List (List Nat)) : BodyView FTy :=
  { bodyOf nodes with succ := fun k => edges.getD k [] }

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
`i` of `fn`, whose row ends in a call; its running frame at `m₁`
is back in `a` at the point the call resumes at; and no access between `m₁`
and `m` writes a place that overlaps one of the call's destinations. -/
def keptFrom {T : Type} (c : C) (r : Realization T Pt) (fn : String) (i : Nat)
    (s : StrandId) (a : ActId) (m m₀ m₁ : Machine Pt) : Bool :=
  (m₀.strand? s).any fun st₀ => st₀.frames.head?.any fun fr₀ =>
    (rowCtl (execRow st₀.reach (Code.rowAt c fr₀.point fr₀.act) m₀.store [])).any fun ctl =>
      (callEnd ctl).any fun ce =>
        (m₁.strand? s).any fun st₁ => st₁.frames.head?.any fun fr₁ =>
          decide (r.site fr₀.point = some (fn, i)) && decide (fr₀.act = a) &&
            decide (fr₁.point = ce.next) && decide (fr₁.act = a) &&
            keptAfter m m₁.trace.size ce.dests

/-- Whether, at each of the first `n + 1` machines of the root context's run,
every strand whose running frame is at node `j` of `fn` has its call at node
`i` kept until then (`keptFrom`) from two earlier machines of the run. -/
def keptRun {T : Type} (c : C) (r : Realization T Pt) (env : Env) (fn : String) (i j n : Nat) : Bool :=
  (List.range (n + 1)).all fun k =>
    (nthRoot c env k).strands.all fun st => st.frames.head?.all fun fr =>
      if r.site fr.point = some (fn, j) then
        (List.range (k + 1)).any fun b => (List.range (b + 1)).any fun a =>
          keptFrom c r fn i st.id fr.act (nthRoot c env k) (nthRoot c env a)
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

theorem keptFrom_sound {T : Type} {c : C} {r : Realization T Pt} {fn : String} {i : Nat}
    {s : StrandId} {a : ActId} {m m₀ m₁ : Machine Pt}
    (h : keptFrom c r fn i s a m m₀ m₁ = true) :
    ∃ (st₀ st₁ : Strand Pt) (fr₀ fr₁ : Frame Pt) (store : Store) (accs : List RowEvent)
      (ctl : Control Pt) (ce : CallEnd Pt),
      m₀.strand? s = some st₀ ∧ st₀.frames.head? = some fr₀ ∧ r.site fr₀.point = some (fn, i) ∧
      fr₀.act = a ∧
      execRow st₀.reach (Code.rowAt c fr₀.point fr₀.act) m₀.store [] = .ok store accs ctl ∧
      callEnd ctl = some ce ∧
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
theorem resultsKept_of_run {T : Type} (c : C) (r : Realization T Pt) (env : Env)
    (fn : String) (i j n : Nat) (hrun : rootRun c env n = true)
    (hkept : keptRun c r env fn i j n = true) :
    ResultsKeptBetween c r env fn i j := by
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

/-! ## (a) A deduplicated call in a loop -/

/-- Whether a held value is the integer 0. -/
def isZero : Held → Bool
  | .owned (.int _ _ i) => i == 0
  | _ => false

theorem isZero_rename (r : Renaming) (h : Held) : isZero (h.rename r) = isZero h := by
  cases h with
  | owned o => cases o <;> rfl
  | ref _ _ => rfl
  | range _ _ _ => rfl

/-- A call of host function `k` with the value of `x`, its outcome to `y`. -/
def callK (x y : String) (next : Pt) : ActId → Row Pt := fun a =>
  .read (v a x) fun h => .finish (.host "k" (exitArgs h) false (v a y) [] next)

/-- The loop's test: `i` is 0 in the first iteration, which makes it 1. -/
def again (body exit : Pt) : ActId → Row Pt := fun a =>
  .read (v a "i") fun h =>
    if isZero h then .write (v a "i") (.owned (u8 1)) (.finish (.goto body)) else .finish (.goto exit)

/-- (a): `main` runs a loop twice; each iteration calls `g` twice, then the
host function `k` with the second call's result. The status is `k`'s last
outcome. `g` returns 9. -/
def loopFns : List (List (ActId → Row Pt)) := [
  [ fun a => .write (v a "i") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 2)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 3)),
    callK "r2" "y" (0, 4),
    again (0, 1) (0, 5),
    fun a => exitWith (v a "y") ],
  [ fun _ => .finish (.ret [u8 9]) ]
]
def loopTwice : Rows := Rows.ofFns loopFns

/-- (a) deduplicated: in each iteration the second call copies the first
call's result. -/
def loopDeduped : Rows := loopTwice.put (0, 2) fun a => copyRow [v a "r1"] [v a "r2"] (0, 3)

def loopEdges : List (List Nat) := [[1], [2], [3], [4], [1, 5], [6]]
def mainL : Fn FTy Clause :=
  srcFn "main" (bodyWith [.other, callOf "g", callOf "g", callOf "k", .other, callOf "exit_now"] loopEdges)
def mainL' : Fn FTy Clause :=
  srcFn "main" (bodyWith [.other, callOf "g", .other, callOf "k", .other, callOf "exit_now"] loopEdges)
def gL : Fn FTy Clause := srcFn "g" (bodyOf [retU8])
def progL : Prog FTy Clause := [mainL, gL, hostFn "k", exitFn]
def progL' : Prog FTy Clause := [mainL', gL, hostFn "k", exitFn]
def layoutL : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((0, 4), "main", 4), ((0, 5), "main", 5), ((1, 0), "g", 0)]
def realL : Realization FTy Pt := realOf layoutL (entryIn [("main", (0, 0)), ("g", (1, 0))])

theorem fnL_main : progL.fn? "main" = some mainL := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL_g : progL.fn? "g" = some gL := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL_k : progL.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL_exit : progL.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL'_main : progL'.fn? "main" = some mainL' := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL'_g : progL'.fn? "g" = some gL := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL'_k : progL'.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem fnL'_exit : progL'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, progL', mainL, mainL', gL, srcFn, hostFn, exitFn]; done)
theorem entryL_g : realL.entry "g" = some (1, 0) := by
  first | rfl | decide | (simp [realL, realOf, entryIn]; done)
theorem hostL_g : progL.isHost "g" = false := by
  first | rfl | (simp [Prog.isHost, fnL_g, gL, srcFn]; done)
theorem reachL : fnReach progL "g" = ["g"] := by first | rfl | decide
theorem rowsL : ∀ n g, progL.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)
theorem rowsL' : ∀ n g, progL'.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)
theorem siteL_1 {pt : Pt} (h : realL.site pt = some ("main", 1)) : pt = (0, 1) :=
  site_eq (l := layoutL) h (by decide)
theorem siteL_2 {pt : Pt} (h : realL.site pt = some ("main", 2)) : pt = (0, 2) :=
  site_eq (l := layoutL) h (by decide)

/-- The host gives `k` 5 at the context's first host call and 6 later. -/
def envL : Env := { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 0 then 5 else 6)) } }

/-- The inputs of `envL`, no strand renamed, as the statement gives them to
the deduplicated code. -/
def envL' : Env := { inputs := envL.inputs.rename Renaming.refl }

-- The deduplicated code makes the same two host calls, with the copied 9, and
-- receives the same outcomes at the same counts. A copy from another place is
-- told apart.
#guard exitOf (run loopTwice envL) == some 6
#guard exitOf (run loopDeduped envL') == some 6
#guard (history (traceOf (run loopDeduped envL'))).map (Event.hostRename Renaming.refl) ==
  [ Event.mk [] (.hostNow "k" [u8 9] 0 (.owned (u8 5)) [] []) [] false,
    Event.mk [] (.hostNow "k" [u8 9] 1 (.owned (u8 6)) [] []) [] false,
    Event.mk [] (.hostCall "exit_now" [u8 6] 2) [] false, Event.mk [] .ended [] false ]
#guard sameUpTo Renaming.refl (run loopTwice envL) (run loopDeduped envL')
#guard !sameUpTo Renaming.refl (run loopTwice envL)
  (run (loopTwice.put (0, 2) fun a => copyRow [v a "i"] [v a "r2"] (0, 3)) envL')

-- Exhaustion is keyed by a strand's count of steps, which the copy lowers by
-- one: the original stops before `k`'s first call, and the deduplicated code
-- does under the exhaustion one step earlier, not under the original's.
#guard sameUpTo Renaming.refl (run loopTwice { envL with exhaust := fun _ n => n == 5 })
  (run loopDeduped { envL' with exhaust := fun _ n => n == 4 })
#guard !sameUpTo Renaming.refl (run loopTwice { envL with exhaust := fun _ n => n == 5 })
  (run loopDeduped { envL' with exhaust := fun _ n => n == 5 })

theorem again_ends {ctl : Control Pt → Prop} {out : String → Prop} (act : ActId) (body exit : Pt)
    (hb : ctl (.goto body)) (he : ctl (.goto exit)) : RowEnds ctl out (again body exit act) := by
  refine RowEnds.read _ _ fun h => ?_
  cases isZero h
  · exact RowEnds.finish _ he
  · exact RowEnds.write _ _ _ (RowEnds.finish _ hb)

example (env : Env) : RealizesCalls loopTwice env progL realL := by
  refine realizesCalls_of loopTwice env progL realL layoutL (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of loopTwice env progL realL layoutL (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnL_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnL_main rfl fun act => node_source (by decide) (by decide) rfl fnL_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realL _ _ (1, 0) [] [v act "r1"] (0, 2) entryL_g rfl rfl))
  · exact site_at fnL_main rfl fun act => node_source (by decide) (by decide) rfl fnL_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realL _ _ (1, 0) [] [v act "r2"] (0, 3) entryL_g rfl rfl))
  · exact site_at fnL_main rfl fun _ => node_host (by decide) (by decide) rfl fnL_k rfl
      (RowEnds.read _ _ fun _ => RowEnds.finish _ (hostCallEnds_host "k" _ _ _ _))
  · exact site_at fnL_main rfl fun act => node_other (by decide) (by decide) rfl
      (again_ends act (0, 1) (0, 5) (by exact trivial) (by exact trivial))
  · exact site_at fnL_main rfl fun act => node_host (by decide) (by decide) rfl fnL_exit rfl
      (exitWith_ends (v act "y"))
  · exact site_at fnL_g rfl fun _ => node_retValue (by decide) (by decide) rfl (u8 9) rfl rfl
  · exact dest_at fnL_main rfl fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))
  · exact dest_at fnL_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnL_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnL_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (dest_host rowsL)
  · exact dest_at fnL_main rfl fun act _ => again_ends act (0, 1) (0, 5) (by exact trivial) (by exact trivial)
  · exact dest_at fnL_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ dest_end
  · exact dest_at fnL_g rfl fun _ _ => RowEnds.finish _ (by exact trivial)

example (env : Env) : RealizesCalls loopDeduped env progL' realL := by
  refine realizesCalls_of loopDeduped env progL' realL layoutL (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of loopDeduped env progL' realL layoutL (fun _ => rfl)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnL'_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnL'_main rfl fun act => node_source (by decide) (by decide) rfl fnL'_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realL _ _ (1, 0) [] [v act "r1"] (0, 2) entryL_g rfl rfl))
  · exact site_at fnL'_main rfl fun act => node_other (by decide) (by decide) rfl
      (rowEnds_copyRow (ctl := ownedByNoKind) (0, 3) trivial [v act "r1"] [v act "r2"])
  · exact site_at fnL'_main rfl fun _ => node_host (by decide) (by decide) rfl fnL'_k rfl
      (RowEnds.read _ _ fun _ => RowEnds.finish _ (hostCallEnds_host "k" _ _ _ _))
  · exact site_at fnL'_main rfl fun act => node_other (by decide) (by decide) rfl
      (again_ends act (0, 1) (0, 5) (by exact trivial) (by exact trivial))
  · exact site_at fnL'_main rfl fun act => node_host (by decide) (by decide) rfl fnL'_exit rfl
      (exitWith_ends (v act "y"))
  · exact site_at fnL'_g rfl fun _ => node_retValue (by decide) (by decide) rfl (u8 9) rfl rfl
  · exact dest_at fnL'_main rfl fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))
  · exact dest_at fnL'_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnL'_main rfl fun act _ => rowEnds_copyRow (0, 3) (by exact trivial) [v act "r1"] [v act "r2"]
  · exact dest_at fnL'_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (dest_host rowsL')
  · exact dest_at fnL'_main rfl fun act _ => again_ends act (0, 1) (0, 5) (by exact trivial) (by exact trivial)
  · exact dest_at fnL'_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ dest_end
  · exact dest_at fnL'_g rfl fun _ _ => RowEnds.finish _ (by exact trivial)

example : ControlCellsStructural loopTwice progL realL := by
  refine structural_of loopTwice progL realL layoutL (fun _ => rfl)
    ⟨"main", mainL, _, fnL_main, rfl,
      by first | rfl | decide | (simp [realL, realOf, entryIn]; done), by first | rfl | decide⟩
    (entries_of (by first | rfl | decide | decide +kernel)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnL_main rfl fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl)))
  · exact structural_at fnL_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 2) 2 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnL_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 3) 3 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnL_main rfl fun _ => RowEnds.read _ _ fun _ => RowEnds.finish _
      (structural_next (0, 4) 4 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnL_main rfl fun act => again_ends act (0, 1) (0, 5)
      (structural_next (0, 1) 1 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
      (structural_next (0, 5) 5 rfl rfl (by first | rfl | decide) (by first | decide | rfl))
  · exact structural_at fnL_main rfl fun _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at fnL_g rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)

example : SuppliedCodeConfined loopTwice progL realL :=
  noSupplied loopTwice progL layoutL _ (by first | rfl | decide)

example : RowsFollowRenaming loopTwice := by
  refine rowsFollow_ofFns loopFns ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ⟨?_, trivial⟩, trivial⟩
  · row_names
  · row_names
  · row_names
  · refine follows_read "r2" (fun a h => .finish (.host "k" (exitArgs h) false (v a "y") [] (0, 4))) ?_
    intro r act h
    show Row.finish (.host "k" (exitArgs h) false (v (r.act.to act) "y") [] (0, 4)) =
      Row.finish (.host "k" ((exitArgs (h.rename r.symm)).map (Owned.rename r)) false
        (v (r.act.to act) "y") [] (0, 4))
    rw [exitArgs_rename]
  · refine follows_read "i" (fun a h =>
      if isZero h then .write (v a "i") (.owned (u8 1)) (.finish (.goto (0, 1)))
      else .finish (.goto (0, 5))) ?_
    intro r act h
    rw [isZero_rename]
    cases isZero h <;> rfl
  · exact follows_exitWith "y"
  · row_names

example : DedupedAt loopTwice loopDeduped realL "main" 1 2 := by
  refine ⟨rfl, rfl, rfl,
    fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteL_2 hs
  refine ⟨[v act "r1"], [v act "r2"], (0, 3), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteL_1 hs'
    exact RowEnds.finish _ ⟨⟨[], [v act "r1"], (0, 2)⟩, callEnd_call _ _ _ _, rfl⟩
  · exact RowEnds.finish _ ⟨⟨[], [v act "r2"], (0, 3)⟩, callEnd_call _ _ _ _, rfl, rfl⟩

example (env : Env) : ArgsUnchangedBetween loopTwice realL env "main" 1 2 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteL_1 hs] at hx
  rw [siteL_2 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [callEnd_call] at hc hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

example (env : Env) : CallTakesNothing loopTwice realL env "main" 2 := by
  intro m s st fr store evs ctl ce _ _ _ hs hx hc
  rw [siteL_2 hs] at hx
  obtain ⟨-, rfl, rfl⟩ := RowResult.ok.inj hx
  rw [callEnd_call] at hc
  obtain rfl := Option.some.inj hc
  refine ⟨fun a ha => ?_, fun h hh => ?_⟩
  · have ha' : a ∈ ([] : List Access) := ha
    cases ha'
  · have hh' : h ∈ ([] : List Held) := hh
    cases hh'

-- The machines an execution of `loopTwice` reaches are its root context's
-- run, and in each iteration the first call's result is kept until the second
-- call's node.
example : ResultsKeptBetween loopTwice realL envL "main" 1 2 :=
  resultsKept_of_run loopTwice realL envL "main" 1 2 15 (by decide +kernel) (by decide +kernel)

/-- A point of `main` is none of a function a call of `g` may run. -/
theorem notReachedL {Q : Prop} (h : "main" ∈ fnReach progL "g") : Q :=
  absurd h (by rw [reachL]; decide)

example : LicensedCreatesNone loopTwice progL realL "g" :=
  calleeRows_of (l := layoutL) (RowEnds createsNone fun _ => True) loopTwice
    ⟨notReachedL, notReachedL, notReachedL, notReachedL, notReachedL, notReachedL,
      fun _ _ => RowEnds.finish _ (by exact trivial), trivial⟩

example : LicensedSharesNone loopTwice progL realL "g" :=
  calleeRows_of (l := layoutL) RowSharesNone loopTwice
    ⟨notReachedL, notReachedL, notReachedL, notReachedL, notReachedL, notReachedL,
      fun _ _ => RowSharesNone.finish _ (by exact trivial), trivial⟩

example : LicensedReadsNone loopTwice progL realL "g" :=
  ⟨hostL_g, calleeRows_of (l := layoutL) (RowEnds takesNoInput fun _ => True) loopTwice
    ⟨notReachedL, notReachedL, notReachedL, notReachedL, notReachedL, notReachedL,
      fun _ _ => RowEnds.finish _ (by exact trivial), trivial⟩⟩

example : LicensedStartsNone loopTwice progL realL "g" :=
  calleeRows_of (l := layoutL) (RowEnds startsNoContext fun _ => True) loopTwice
    ⟨notReachedL, notReachedL, notReachedL, notReachedL, notReachedL, notReachedL,
      fun _ _ => RowEnds.finish _ (by exact trivial), trivial⟩

/-! ## (b) A deduplicated callee with an overlap site -/

/-- (b): `g` reaches an overlap site of one member and returns 9. `main`
calls `g` twice, reaches an overlap site whose member calls the host function
`m`, starts a context that calls the host function `k`, joins it and exits
with its result. -/
def overlapCode : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 2)),
    fun _ => .finish (.overlap [((0, 6), [])] [] (0, 3)),
    fun a => .finish (.start (2, 0) [] (some (v a "c")) (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun a => exitWith (v a "c"),
    fun a => .finish (.host "m" [] false (v a "z") [] (0, 7)),
    fun _ => .finish (.ret [u8 0]) ],
  [ fun _ => .finish (.overlap [((1, 2), [])] [] (1, 1)),
    fun _ => .finish (.ret [u8 9]),
    fun _ => .finish (.ret [u8 0]) ],
  [ fun a => .finish (.host "k" [] false (v a "q") [] (2, 1)),
    fun a => .consume (v a "q") retOne ]
]

/-- (b) deduplicated: the second call of `g` copies the first call's result
and reaches no overlap site. -/
def overlapDeduped : Rows := overlapCode.put (0, 1) fun a => copyRow [v a "r1"] [v a "r2"] (0, 2)

/-- The implementation takes the permission of `main`'s own site, the third
the root context reaches; `m`, called by its member, gives 4, and `k`, called
by the context started after it, gives 5. -/
def envO : Env :=
  { inputs := { hostOutcome := fun s _ => .owned (u8 (if s == [2] then 4 else if s == [3] then 5 else 0)) },
    overlap := fun _ n => n == 2 }

/-- The strands of `overlapCode` under their names in `overlapDeduped`. The
second call of `g` gave its site's member the name `[1]`; without it `main`'s
member is `[1]` and the context `[2]`. The name `[3]` is left for the member
that no longer is. -/
def shiftStrands : Permutation StrandId where
  to
    | 1 :: s => 3 :: s
    | 2 :: s => 1 :: s
    | 3 :: s => 2 :: s
    | s => s
  inv
    | 3 :: s => 1 :: s
    | 1 :: s => 2 :: s
    | 2 :: s => 3 :: s
    | s => s
  inv_to
    | [] => rfl
    | 0 :: _ => rfl
    | 1 :: _ => rfl
    | 2 :: _ => rfl
    | 3 :: _ => rfl
    | (_ + 4) :: _ => rfl
  to_inv
    | [] => rfl
    | 0 :: _ => rfl
    | 1 :: _ => rfl
    | 2 :: _ => rfl
    | 3 :: _ => rfl
    | (_ + 4) :: _ => rfl

def shift : Renaming := ⟨shiftStrands, Permutation.refl _⟩

/-- The same inputs under the new names, with the permission taken at the
same site of `main`, now the second the root context reaches. -/
def envO' : Env := { inputs := envO.inputs.rename shift, overlap := fun _ n => n == 1 }

-- The two are observed the same under `shift` and under no lesser change: not
-- with the old names, nor with the old choice at a count that now names no
-- site, which leaves `m`'s call to the root context.
#guard exitOf (run overlapCode envO) == some 5
#guard exitOf (run overlapDeduped envO') == some 5
#guard ((history (traceOf (run overlapCode envO))).map Event.strand) == [[2], [3], [], []]
#guard ((history (traceOf (run overlapDeduped envO'))).map Event.strand) == [[1], [2], [], []]
#guard sameUpTo shift (run overlapCode envO) (run overlapDeduped envO')
#guard !sameUpTo Renaming.refl (run overlapCode envO) (run overlapDeduped envO')
#guard !sameUpTo Renaming.refl (run overlapCode envO) (run overlapDeduped envO)
#guard !sameUpTo shift (run overlapCode envO) (run overlapDeduped { envO' with overlap := envO.overlap })

-- Taking the permission at the callee's sites too changes no name.
#guard sameUpTo shift (run overlapCode { envO with overlap := fun _ _ => true })
  (run overlapDeduped { envO' with overlap := fun _ _ => true })

def startW : NodeView FTy := .call { callee := "w", args := [], starts := true } 1
def mainO : Fn FTy Clause :=
  srcFn "main" (bodyWith
    [callOf "g", callOf "g", .other, startW, .other, callOf "exit_now", callOf "m", retU8]
    [[1], [2], [3], [4], [5], [8], [7], [8]])
def gO : Fn FTy Clause := srcFn "g" (bodyWith [.other, retU8, retU8] [[1], [3], [3]])
def wO : Fn FTy Clause := srcFn "w" (bodyOf [callOf "k", retU8])
def progO : Prog FTy Clause := [mainO, gO, wO, hostFn "m", hostFn "k", exitFn]
def layoutO : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((0, 4), "main", 4), ((0, 5), "main", 5), ((0, 6), "main", 6), ((0, 7), "main", 7),
   ((1, 0), "g", 0), ((1, 1), "g", 1), ((1, 2), "g", 2), ((2, 0), "w", 0), ((2, 1), "w", 1)]
def realO : Realization FTy Pt :=
  realOf layoutO (entryIn [("main", (0, 0)), ("g", (1, 0)), ("w", (2, 0))])

theorem fnO_main : progO.fn? "main" = some mainO := by
  first | rfl | (simp [Prog.fn?, List.find?, progO, mainO, gO, wO, srcFn, hostFn, exitFn]; done)
theorem fnO_g : progO.fn? "g" = some gO := by
  first | rfl | (simp [Prog.fn?, List.find?, progO, mainO, gO, wO, srcFn, hostFn, exitFn]; done)
theorem fnO_w : progO.fn? "w" = some wO := by
  first | rfl | (simp [Prog.fn?, List.find?, progO, mainO, gO, wO, srcFn, hostFn, exitFn]; done)
theorem fnO_m : progO.fn? "m" = some (hostFn "m") := by
  first | rfl | (simp [Prog.fn?, List.find?, progO, mainO, gO, wO, srcFn, hostFn, exitFn]; done)
theorem fnO_k : progO.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progO, mainO, gO, wO, srcFn, hostFn, exitFn]; done)
theorem fnO_exit : progO.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progO, mainO, gO, wO, srcFn, hostFn, exitFn]; done)
theorem entryO_g : realO.entry "g" = some (1, 0) := by
  first | rfl | decide | (simp [realO, realOf, entryIn]; done)
theorem entryO_w : realO.entry "w" = some (2, 0) := by
  first | rfl | decide | (simp [realO, realOf, entryIn]; done)
theorem hostO_g : progO.isHost "g" = false := by
  first | rfl | (simp [Prog.isHost, fnO_g, gO, srcFn]; done)
theorem reachO : fnReach progO "g" = ["g"] := by first | rfl | decide
theorem rowsO : ∀ n g, progO.fn? n = some g → g.boundary.row = [] := rows_empty (by rfl)

example (env : Env) : RealizesCalls overlapCode env progO realO := by
  refine realizesCalls_of overlapCode env progO realO layoutO (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of overlapCode env progO realO layoutO (fun _ => rfl)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnO_main rfl fun act => node_source (by decide) (by decide) rfl fnO_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realO _ _ (1, 0) [] [v act "r1"] (0, 1) entryO_g rfl rfl))
  · exact site_at fnO_main rfl fun act => node_source (by decide) (by decide) rfl fnO_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realO _ _ (1, 0) [] [v act "r2"] (0, 2) entryO_g rfl rfl))
  · exact site_at fnO_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.finish _ (by exact trivial))
  · exact site_at fnO_main rfl fun act => node_source (by decide) (by decide) rfl fnO_w rfl
      (RowEnds.finish _ ⟨(2, 0), [], entryO_w,
        Or.inr ⟨rfl, some (v act "c"), (0, 4), none, rfl, fun _ => rfl, by first | rfl | simp⟩⟩)
  · exact site_at fnO_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.finish _ (by exact trivial))
  · exact site_at fnO_main rfl fun act => node_host (by decide) (by decide) rfl fnO_exit rfl
      (exitWith_ends (v act "c"))
  · exact site_at fnO_main rfl fun _ => node_host (by decide) (by decide) rfl fnO_m rfl
      (RowEnds.finish _ (hostCallEnds_host "m" [] _ _ _))
  · exact site_at fnO_main rfl fun _ => node_retValue (by decide) (by decide) rfl (u8 0) rfl rfl
  · exact site_at fnO_g rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.finish _ (by exact trivial))
  · exact site_at fnO_g rfl fun _ => node_retValue (by decide) (by decide) rfl (u8 9) rfl rfl
  · exact site_at fnO_g rfl fun _ => node_retValue (by decide) (by decide) rfl (u8 0) rfl rfl
  · exact site_at fnO_w rfl fun _ => node_host (by decide) (by decide) rfl fnO_k rfl
      (RowEnds.finish _ (hostCallEnds_host "k" [] _ _ _))
  · exact site_at fnO_w rfl fun _ => node_retConsumed (by decide) (by decide) rfl _ rfl rfl
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _ (dest_call (by rfl))
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _
      (And.intro (resultsTo_nil fun _ hd => ⟨"c", List.eq_of_mem_singleton hd⟩) (refArgs_nil rfl))
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.read _ _ fun _ => RowEnds.finish _ dest_end
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _ (dest_host rowsO)
  · exact dest_at fnO_main rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnO_g rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnO_g rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnO_g rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnO_w rfl fun _ _ => RowEnds.finish _ (dest_host rowsO)
  · exact dest_at fnO_w rfl fun _ _ => RowEnds.consume _ _ fun h =>
      rowEnds_retOne h (fun _ => by exact trivial) (by exact trivial)

example : DedupedAt overlapCode overlapDeduped realO "main" 0 1 := by
  refine ⟨rfl, rfl, rfl,
    fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := site_eq (l := layoutO) (pt₀ := (0, 1)) hs (by decide)
  refine ⟨[v act "r1"], [v act "r2"], (0, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := site_eq (l := layoutO) (pt₀ := (0, 0)) hs' (by decide)
    exact RowEnds.finish _ ⟨⟨[], [v act "r1"], (0, 1)⟩, callEnd_call _ _ _ _, rfl⟩
  · exact RowEnds.finish _ ⟨⟨[], [v act "r2"], (0, 2)⟩, callEnd_call _ _ _ _, rfl, rfl⟩

/-- A point of a function that `g` does not reach is none a call of it may
run. -/
theorem notReachedO {Q : Prop} {n : String} (hn : n ∉ ["g"]) (h : n ∈ fnReach progO "g") : Q :=
  absurd h (by rw [reachO]; exact hn)

/-- `g`'s rows end in an overlap site and in returns, so they meet each of the
licence's conditions that those controls do. -/
theorem licensedO (ctl : Control Pt → Prop) (hs : ctl (.overlap [((1, 2), [])] [] (1, 1)))
    (hr : ∀ vs, ctl (.ret vs)) :
    ∀ (pt : Pt) (act : ActId), CalleePoint progO realO "g" pt →
      RowEnds ctl (fun _ => True) (Code.rowAt overlapCode pt act) :=
  calleeRows_of (l := layoutO) (RowEnds ctl fun _ => True) overlapCode
    ⟨notReachedO (by decide), notReachedO (by decide), notReachedO (by decide), notReachedO (by decide),
      notReachedO (by decide), notReachedO (by decide), notReachedO (by decide), notReachedO (by decide),
      fun _ _ => RowEnds.finish _ hs, fun _ _ => RowEnds.finish _ (hr _),
      fun _ _ => RowEnds.finish _ (hr _), notReachedO (by decide), notReachedO (by decide), trivial⟩

example : LicensedCreatesNone overlapCode progO realO "g" :=
  licensedO createsNone (by exact trivial) fun _ => by exact trivial
example : LicensedReadsNone overlapCode progO realO "g" :=
  ⟨hostO_g, licensedO takesNoInput (by exact trivial) fun _ => by exact trivial⟩
example : LicensedStartsNone overlapCode progO realO "g" :=
  licensedO startsNoContext (by exact trivial) fun _ => by exact trivial
example : LicensedSharesNone overlapCode progO realO "g" :=
  calleeRows_of (l := layoutO) RowSharesNone overlapCode
    ⟨notReachedO (by decide), notReachedO (by decide), notReachedO (by decide), notReachedO (by decide),
      notReachedO (by decide), notReachedO (by decide), notReachedO (by decide), notReachedO (by decide),
      fun _ _ => RowSharesNone.finish _ (by exact trivial),
      fun _ _ => RowSharesNone.finish _ (by exact trivial),
      fun _ _ => RowSharesNone.finish _ (by exact trivial), notReachedO (by decide),
      notReachedO (by decide), trivial⟩

/-! ## (c) A callee that reads a clock -/

/-- (c): `stamp` takes a clock by value and returns what the host function
`now`, whose row writes the clock, gives. `stamp`'s own row is empty, since
the clock is its own. -/
def stampTwice : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [("clock", .owned .unit)] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [("clock", .owned .unit)] [v a "r2"] (0, 2)),
    fun a => exitWith (v a "r2") ],
  [ fun a => .finish (.host "now" [] false (v a "t") [v a "clock"] (1, 1)),
    fun a => .consume (v a "t") retOne ]
]
def stampDeduped : Rows := stampTwice.put (0, 1) fun a => copyRow [v a "r1"] [v a "r2"] (0, 2)

def stampC : Fn FTy Clause :=
  { name := "stamp", boundary := bnd [valP "clock"] [] (results := [.u8]),
    body := some (bodyOf [callOf "now", retU8]) }
def nowC : Fn FTy Clause :=
  { name := "now", boundary := bnd [refP "clock"] [ent .writes "clock" []] (results := [.u8]), body := none,
    host := true }
def progC : Prog FTy Clause :=
  [srcFn "main" (bodyOf [callOf "stamp", callOf "stamp", callOf "exit_now"]), stampC, nowC, exitFn]
def realC : Realization FTy Pt :=
  realOf [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((1, 0), "stamp", 0),
      ((1, 1), "stamp", 1)]
    (entryIn [("main", (0, 0)), ("stamp", (1, 0))])

/-- The clock reads 7 and then 8. -/
def envC : Env := { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 0 then 7 else 8)) } }

-- The boundary meets the licence's conditions on it, and the deduplicated
-- code exits with the first reading where the original exits with the second.
#guard licensed stampC.boundary false false
#guard exitOf (run stampTwice envC) == some 8
#guard exitOf (run stampDeduped { inputs := envC.inputs.rename Renaming.refl }) == some 7

-- `LicensedReadsNone` refuses it, for the host call its body makes.
example : ¬ LicensedReadsNone stampTwice progC realC "stamp" := by
  intro h
  have hr : RowEnds takesNoInput (fun _ => True)
      (.finish (.host "now" [] false (v ([], 1) "t") [v ([], 1) "clock"] (1, 1)) : Row Pt) :=
    h.2 (1, 0) ([], 1) ⟨"stamp", by first | decide | decide +kernel, Or.inl ⟨0, by first | rfl | decide⟩⟩
  cases hr with
  | finish _ hc => exact hc

/-! ## Two results whose destinations exchange places -/

/-- The second call receives the same pair in reverse destination order.
Its first write must not change the value copied to its second destination. -/
def pairTwice : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "x", v a "y"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "y", v a "x"] (0, 2)),
    fun a => exitWith (v a "x") ],
  [ fun _ => .finish (.ret [u8 1, u8 2]) ]
]

def pairDeduped : Rows := pairTwice.put (0, 1) fun a =>
  copyRow [v a "x", v a "y"] [v a "y", v a "x"] (0, 2)

#guard exitOf (run pairTwice) == some 2
#guard exitOf (run pairDeduped) == some 2

private def pairEnv : Env := {}
private def pairEnv' : Env := { pairEnv with inputs := pairEnv.inputs.rename Renaming.refl }
private def pairEnd := nthRoot pairTwice pairEnv 5
private def copyEnd := nthRoot pairDeduped pairEnv' 4

private def pairAgrees : Bool :=
  pairEnd.ended.isSome && copyEnd.ended.isSome &&
    decide (pairEnd.ended = some [exitStatus (.owned (u8 2))]) &&
    decide (SameObserved Renaming.refl pairEnd.trace copyEnd.trace pairEnd.ended copyEnd.ended)

private theorem pair_check : pairAgrees = true := by decide +kernel

/-- Both executions reach the same observed exit, with no change of names. -/
theorem pair_observed :
    ∃ m n : Machine Pt,
      Reaches pairTwice pairEnv (Machine.start pairTwice) m ∧ Final pairTwice pairEnv m ∧
      Reaches pairDeduped pairEnv' (Machine.start pairDeduped) n ∧ Final pairDeduped pairEnv' n ∧
      m.ended = some [exitStatus (.owned (u8 2))] ∧
      SameObserved Renaming.refl m.trace n.trace m.ended n.ended := by
  have h := pair_check
  simp only [pairAgrees, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨pairEnd, copyEnd, nthRoot_le pairTwice pairEnv (Nat.zero_le 5), final_of_ended h.1.1.1,
    nthRoot_le pairDeduped pairEnv' (Nat.zero_le 4), final_of_ended h.1.1.2, h.1.2, h.2⟩

/-! ## (d) A row that computes with its activation's number -/

/-- (d): `g` returns the number of its own activation. -/
def numberCode : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 2)),
    fun a => .finish (.call (1, 0) [] [v a "r3"] (0, 3)),
    fun a => exitWith (v a "r3") ],
  [ fun a => .finish (.ret [u8 a.2]) ]
]

-- Deduplicating the second call renumbers the third activation, which the
-- status then shows.
#guard exitOf (run numberCode) == some 3
#guard exitOf (run (numberCode.put (0, 1) fun a => copyRow [v a "r1"] [v a "r2"] (0, 2))) == some 2

/-- Activations 1 and 2 of each strand exchanged. -/
def swapActs : Permutation ActId where
  to
    | (s, 1) => (s, 2)
    | (s, 2) => (s, 1)
    | a => a
  inv
    | (s, 1) => (s, 2)
    | (s, 2) => (s, 1)
    | a => a
  inv_to
    | (_, 0) => rfl
    | (_, 1) => rfl
    | (_, 2) => rfl
    | (_, _ + 3) => rfl
  to_inv
    | (_, 0) => rfl
    | (_, 1) => rfl
    | (_, 2) => rfl
    | (_, _ + 3) => rfl

example : ¬ RowsFollowRenaming numberCode := by
  intro h
  have he : (Row.finish (.ret [u8 2]) : Row Pt) = Row.finish (.ret [u8 1]) :=
    h ⟨Permutation.refl _, swapActs⟩ (1, 0) ([], 1)
  simp [u8] at he

end Probe.Dedup
