import Whitefoot.ConcurrencyProof.HeldSteps
import Whitefoot.ConcurrencyProof.MemberAccumulates

/-! # The row at which a called function accumulates a cell

A function that a member calls accumulates the cell its reference parameter leads
to, as in `set p^ = p^ +wrap v;`. The row of that statement reads the parameter,
then what the cell holds, evaluates the operation, reads the parameter again as the
base of its target, keeps the cell's old value in the function's own temporary and
writes the result (`accumulates_through`). While runs that differ in what the cell
holds go through it, the parameter leads to one place in all of them, so the step
is one of those `HeldStep` lists, as a member's own accumulation is
(`callee_accumulates`): the cell is left with the result over its present value.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L2's rows for the comparison of runs in part L12 (#2186).
-/

namespace Kernel
namespace Varied

open Operand MoreHandles FrameStep

variable {Q : Type}

/-! ## Through a reference -/

/-- What follows the read of a reference variable by a referent step. -/
def through (k : Place → Row Q) : Held → Row Q
  | .ref q _ => k q
  | .range .. => .outside "a range reference's referent read whole"
  | .owned _ => .outside "a referent step of a value that is no reference"

/-- One operation over what the reference at `P` leads to and an operand, whose own
row is `E`. -/
def accThrough (left : Bool) (eval : List Owned → Except String Owned) (P : Place) (E : Row Held)
    (k : Held → Row Q) : Row Q :=
  if left then .read P (through fun q => .read q fun o => graft (operated true eval k o) E)
  else graft (fun h => .read P (through fun q => .read q fun o => operated false eval k o h)) E

theorem Dead.through {k : Place → Row Q} (dead : ∀ q, Dead (k q)) (h : Held) : Dead (through k h) := by
  cases h with
  | ref q ks => exact dead q
  | range b es ks => exact True.intro
  | owned v => exact True.intro

theorem Dead.accThrough {left : Bool} {eval : List Owned → Except String Owned} {P : Place} {E : Row Held}
    {k : Held → Row Q} (dead : ∀ h, Dead (k h)) : Dead (accThrough left eval P E k) := by
  unfold Varied.accThrough
  split
  · exact fun h => Dead.through (k := fun q => .read q fun o => Operand.graft (Varied.operated true eval k o) E)
      (fun _ o => Dead.graft (fun v => Dead.operated (fun _ => dead _) o v) E) h
  · exact Dead.graft (k := fun h => .read P (Varied.through fun q => .read q fun o => Varied.operated false eval k o h))
      (fun h w => Dead.through (k := fun q => .read q fun o => Varied.operated false eval k o h)
        (fun _ o => Dead.operated (fun _ => dead _) o h) w) E

/-! ## Going on from the place the reference leads to -/

/-- Where the reference at `P` leads to `T`, the row is one that accumulates `T`,
with one more read of `P`. -/
theorem settle_accThrough {left : Bool} {eval : List Owned → Except String Owned} {P T : Place} {ks : List Place}
    {E : Row Held} {k : Held → Row Q} (ne : T ≠ P) :
    settle P (.ref T ks) (accThrough left eval P E k) =
      if left then .read P fun _ => accRow true eval T (settle P (.ref T ks) E) fun v => settle P (.ref T ks) (k v)
      else accRow false eval T (graft (fun v => .read P fun _ => back v) (settle P (.ref T ks) E))
        fun v => settle P (.ref T ks) (k v) := by
  cases left with
  | true =>
    simp only [accThrough, accRow, ↓reduceIte, settle, through, ne, settle_graft, settle_operated]
  | false =>
    simp only [accThrough, accRow, Bool.false_eq_true, ↓reduceIte, settle_graft, settle, through, ne, settle_operated,
      graft_graft, graft, back]

theorem settle_displace {P T O : Place} {h v : Held} {hold : Held → Held} {C : Control Q} (ne : T ≠ P) :
    settle P h (displace hold T O C v) = displace hold T O C v := by
  simp only [displace, settle, ne, ↓reduceIte]

section Yields

variable {cells : CellMap} {temps : Temps} {r : StrandReach} {s : Store} {whole : Row Q} {left : Bool}
  {eval : List Owned → Except String Owned} {P T O : Place} {E : Row Held} {hold : Held → Held} {C : Control Q}
  {act own : ActId} {p x : String} {ks : List Place} {identity : Owned} {combine : Owned → Owned → Owned}
  {Ty : Owned → Prop}

/-- The row takes the result over the cell's present value. -/
theorem yields_through (row : whole = accThrough left eval P E fun v => .read P (through fun q => displace hold q O C v))
    (ne : T ≠ P) (at_ : P.redirectBy r.redirect = .binding own p) (free : differs cells temps (.binding own p) = false)
    (here : s.root? (.binding own p) = some (.ref T ks))
    (leaves : ∀ s' evs ctl, execRow r whole s [] = .ok s' evs ctl → Leaves (.binding own p) evs)
    (target : T.redirectBy r.redirect = .binding act x) (cell : cells (.binding act x) = some (.op identity combine, Ty))
    (combines : Combines left eval combine Ty)
    (still : ∀ s' evs ctl, execRow r (settle P (.ref T ks) E) s [] = .ok s' evs ctl →
      ∀ a ∈ RowEvent.accesses evs, differs cells temps a.place.root = false) :
    Yields r cells temps s whole (displace hold T O C) (some ⟨.binding act x, .result⟩) := by
  have tracks : Tracks cells temps (.binding act x) ⟨.binding act x, .old⟩ := .inr ⟨rfl, identity, combine, Ty, cell⟩
  have last : ∀ u, settle P (.ref T ks) (.read P (through fun q => displace hold q O C (.owned u))) =
      .read P fun _ => displace hold T O C (.owned u) := by
    intro u
    simp only [settle, ↓reduceIte, through, settle_displace ne]
  refine .known at_ free here leaves ?_
  rw [row, settle_accThrough ne]
  cases left with
  | true =>
    simp only [↓reduceIte]
    exact .led at_ free (.after at_ free last (.over rfl target tracks cell combines still))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine .after at_ free last (.over rfl target tracks cell combines fun s' evs ctl ok a mem => ?_)
    obtain ⟨u, mid, v, first, rest⟩ := of_execRow_graft ok
    obtain ⟨_, _, _, rest⟩ := of_read at_ rest
    have rest : RowResult.ok u (mid ++ [.access { kind := .read, place := .binding own p } none]) (.goto v) =
        .ok s' evs ctl := rest
    cases rest
    unfold RowEvent.accesses at mem
    rw [List.filterMap_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact still _ _ _ first a mem
    · have is : a = { kind := .read, place := .binding own p } := by simpa using mem
      rw [is]
      exact free

end Yields

/-! ## The row of the source -/

section Source

variable {prm : RowParams} {src : Source} {info : PosLookup} {mk : SourcePt → List Passed → Q} {act : ActId}
  {scope : List (String × String)}

/-- The place a reference variable `t` leads to. -/
def referent (t : Tok) (step : Tree) : Tree := .node "place" [.node "pbase" [.leaf t], step]

theorem withPlace_through {t star : Tok} {step : Tree} {p : String} (n : Nat) (found : scope.lookup t.text = some p)
    (whole : step.kids = [.leaf star]) (k : Place → Row Q) :
    withPlace prm src act scope (n + 3) (referent t step) k = .read (.binding act p) (through k) := by
  unfold referent
  rw [withPlace]
  simp only [Tree.kids, found]
  rw [withSteps]
  simp only [whole]
  refine congrArg (Row.read (Place.binding act p)) (funext fun h => ?_)
  cases h with
  | ref q ks =>
    show withSteps prm src act scope (n + 1) q [] k = k q
    rw [withSteps]
  | range b es ks => rfl
  | owned v => rfl

theorem withAtom_through {t star : Tok} {step : Tree} {p : String} (n : Nat) (found : scope.lookup t.text = some p)
    (whole : step.kids = [.leaf star]) (k : Held → Row Q) :
    withAtom prm src act scope (n + 4) (.node "atom" [referent t step]) k =
      .read (.binding act p) (through fun q => .read q k) := by
  have goes := withPlace_through (prm := prm) (src := src) (act := act) n found whole (fun q => Row.read q k)
  cases step with
  | leaf => cases whole
  | node name ks =>
    cases (show ks = [.leaf star] from whole)
    unfold referent at goes ⊢
    rw [withAtom]
    simp only [Tree.kids]
    exact goes

/-- One operation over what a reference leads to and an operand, in either order. -/
theorem operation_through {caller : String} {e operand step : Tree} {t star : Tok} {p row : String} {left : Bool}
    {n : Nat} (binary : binaryRow? prm src e =
      some (row, if left then .node "atom" [referent t step] else operand,
        if left then operand else .node "atom" [referent t step]))
    (found : scope.lookup t.text = some p) (whole : step.kids = [.leaf star]) :
    callOf prm src e = none ∧ objectOf prm src e = none ∧ instanceOf? prm src caller none e = none ∧
      ∀ k : Held → Row Q, withExpr prm src act scope (n + 4) e k =
        accThrough left (prm.operation row []) (.binding act p) (withAtom prm src act scope (n + 4) operand back) k := by
  obtain ⟨call, object, instance_, runs⟩ :=
    binaryRow_some (Q := Q) (act := act) (scope := scope) (caller := caller) binary
  refine ⟨call, object, instance_, fun k => ?_⟩
  rw [runs]
  cases left with
  | true =>
    refine (?_ : _ = Row.read (.binding act p) (through fun q => .read q fun o =>
      graft (operated true (prm.operation row []) k o) (withAtom prm src act scope (n + 4) operand back)))
    exact (withAtom_through n found whole _).trans (congrArg (Row.read _) (congrArg through (funext fun q =>
      congrArg (Row.read q) (funext fun o => withAtom_graft _ _ _))))
  | false =>
    refine (withAtom_graft _ _ _).trans (congrArg (fun k => graft k _) (funext fun h => ?_))
    exact withAtom_through n found whole _

/-- The row an assignment to the place `q` ends in, once it has its value. -/
def assignedAt (prm : RowParams) (src : Source) (info : PosLookup) (mk : SourcePt → List Passed → Q) (pt : SourcePt)
    (act : ActId) (f : SourceFn) (pi : PosInfo) (h : Held) (q : Place) : Row Q :=
  let last := fun rel => edge mk prm info f act pt.pos pt.phase [] pi.next rel
  match prm.displaced src pt act with
  | none => .outside "whether an assignment's target holds a value waits for part L4"
  | some .vacant => .write q h (last [])
  | some (.held walk) =>
    .read q fun o => .write (.binding act displacedName) o (.write q h (last [(.binding act displacedName, walk)]))

set_option maxHeartbeats 1000000 in
/-- The right side runs before selecting the destination [SET-1]. -/
theorem set_selected {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {dest e : Tree}
    (prod : pi.stmt.prod = "set_stmt") (place : pi.stmt.kids.find? (·.prod == "place") = some dest)
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) (first : pt.phase = 0)
    (call : callOf prm src e = none) (object : objectOf prm src e = none)
    (instance_ : instanceOf? prm src pt.fn none e = none) :
    stmtRow mk prm src info pt act f pi =
      withExpr prm src act pi.scope pi.fuel e fun h =>
        withPlace prm src act pi.scope pi.fuel dest (assignedAt prm src info mk pt act f pi h) := by
  have update : updateOf prm src pi.stmt = none := by
    unfold updateOf
    rw [expr]
    simp only [Option.bind_some, call]
  have target : targetUpdateOf? prm src pt.fn pi.stmt = none := by
    unfold targetUpdateOf?
    rw [expr]
    simp only [Option.bind_some, instance_]
  simp only [stmtRow, first, prod, update, target, place, expr, call, object, instance_, beq_self_eq_true, ↓reduceIte,
    show ¬ leavePhase 0 ≤ 0 from by decide, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true]
  refine congrArg (withExpr prm src act pi.scope pi.fuel e) (funext fun h => ?_)
  refine congrArg (withPlace prm src act pi.scope pi.fuel dest) (funext fun q => ?_)
  unfold assignedAt
  rw [first]
  cases prm.displaced src pt act with
  | none => rfl
  | some holds => cases holds <;> rfl

set_option maxHeartbeats 1000000 in
/-- The first row of an assignment to what a reference leads to, whose right side
enters no function and makes no object. -/
theorem set_through {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {t star : Tok} {step e : Tree} {p : String} {n : Nat}
    (prod : pi.stmt.prod = "set_stmt") (place : pi.stmt.kids.find? (·.prod == "place") = some (referent t step))
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) (whole : step.kids = [.leaf star]) (first : pt.phase = 0)
    (found : pi.scope.lookup t.text = some p) (fuel : pi.fuel = n + 3) (call : callOf prm src e = none)
    (object : objectOf prm src e = none) (instance_ : instanceOf? prm src pt.fn none e = none) :
    stmtRow mk prm src info pt act f pi =
      withExpr prm src act pi.scope pi.fuel e fun h =>
        .read (.binding act p) (through (assignedAt prm src info mk pt act f pi h)) := by
  rw [set_selected prod place expr first call object instance_]
  refine congrArg (withExpr prm src act pi.scope pi.fuel e) (funext fun h => ?_)
  rw [fuel, withPlace_through n found whole]

end Source

/-! ## The row of the code -/

/-- A point outside a member's own statements at which a function runs the first row
of a statement that returns nothing, launches no site and moves no part of a
binding. -/
structure CalleePoint (c : SiteCode) (pt : SourcePt) (f : SourceFn) (pi : PosInfo) : Prop where
  launch : c.siteAt pt = none
  role : pt.caller = none
  first : pt.phase = 0
  fn : c.base.source.fn? pt.fn = some f
  info : posInfo f pt.pos = some pi
  stays : (pi.stmt.prod == "return_stmt") = false
  unmoved : partMove? pi.scope pi.stmt = none

/-- The row there is the source's. -/
theorem CalleePoint.row {c : SiteCode} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {act : ActId}
    (h : CalleePoint c pt f pi) :
    (Code.rowAt c pt act : Row SourcePt) =
      stmtRow (fun q _ => q) c.base.params c.base.source posInfo pt act f pi := by
  obtain ⟨site, role, first, fn_, info, stays, unmoved⟩ := h
  obtain ⟨fn, pos, phase, who⟩ := pt
  cases (show phase = 0 from first)
  cases (show who = none from role)
  have fn_ : c.base.source.fn? fn = some f := fn_
  have info : posInfo f pos = some pi := info
  have stage : listStage? c.base.params c.base.source fn pi.stmt 0 = none := by simp [listStage?, stays]
  have base : sourceRowOf c.base.params c.base.source posInfo { fn, pos, phase := 0, caller := none } act =
      stmtRow (fun q _ => q) c.base.params c.base.source posInfo { fn, pos, phase := 0, caller := none } act f pi := by
    unfold sourceRowOf sourceRowWith
    simp only [fn_, info, stage, unmoved]
  show c.rowAt _ act = _
  simp only [SiteCode.rowAt, site]
  unfold SiteCode.plainRow
  simp only [fn_]
  exact (ite_eq_right (by simp)).trans ((ite_eq_right (by simp [runLeavePhase])).trans base)

/-- A statement that gives what a reference parameter `p` leads to the value of one
operation over its present value and an operand. -/
structure AccumulatesThrough (c : SiteCode) (pi : PosInfo) (p row : String) (operand : Tree) (left : Bool) : Prop where
  prod : pi.stmt.prod = "set_stmt"
  shape : ∃ (t t' star star' : Tok) (step step' e : Tree),
    pi.stmt.kids.find? (·.prod == "place") = some (referent t step) ∧ step.kids = [.leaf star] ∧
      pi.scope.lookup t.text = some p ∧ pi.stmt.kids.find? (·.prod == "expr") = some e ∧
        step'.kids = [.leaf star'] ∧ pi.scope.lookup t'.text = some p ∧
          binaryRow? c.base.params c.base.source e =
            some (row, if left then .node "atom" [referent t' step'] else operand,
              if left then operand else .node "atom" [referent t' step'])

/-- The row at which a function accumulates what a reference parameter leads to. A
statement no statement follows has none. That the target holds a value is part
L4's to say (`held`). -/
theorem CalleePoint.accumulates_through {c : SiteCode} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {act : ActId}
    (h : CalleePoint c pt f pi) {p row : String} {operand : Tree} {left : Bool}
    (acc : AccumulatesThrough c pi p row operand left)
    (held : c.base.params.displaced c.base.source pt act ≠ some .vacant) :
    Dead (Code.rowAt c pt act : Row SourcePt) ∨ ∃ walk ends rel q,
      c.base.params.displaced c.base.source pt act = some (.held walk) ∧
      (Code.rowAt c pt act : Row SourcePt) = accThrough left (c.base.params.operation row []) (.binding act p)
        (withAtom c.base.params c.base.source act pi.scope pi.fuel operand back) fun v =>
          .read (.binding act p) (through fun T => displace id T (.binding act displacedName)
            (.scopeExit ends ((.binding act displacedName, walk) :: rel) q) v) := by
  obtain ⟨t, t', star, star', step, step', e, place, whole, found, expr, whole', found', binary⟩ := acc.shape
  have fuel : pi.fuel = pi.stmt.tokens.length * 4 + 4 + 4 := by
    obtain ⟨s0, _, rfl⟩ := Option.map_eq_some_iff.mp h.info
    rfl
  obtain ⟨call, object, instance_, runs⟩ := operation_through (Q := SourcePt) (act := act) (caller := pt.fn)
    (n := pi.stmt.tokens.length * 4 + 4) binary found' whole'
  have made := set_through (mk := fun q _ => q) (info := posInfo) (act := act) (f := f) (prm := c.base.params)
    (src := c.base.source) (pt := pt) (n := pi.stmt.tokens.length * 4 + 5) acc.prod place expr whole h.first found
    fuel call object instance_
  rw [h.row, made, fuel, runs]
  cases d : c.base.params.displaced c.base.source pt act with
  | none =>
    refine .inl (Dead.accThrough fun v => fun w => Dead.through (fun q => ?_) w)
    unfold assignedAt
    rw [d]
    exact True.intro
  | some holds =>
    cases holds with
    | vacant => exact absurd d held
    | held walk =>
      rcases edge_transfers (mk := fun q _ => q) (prm := c.base.params) (info := posInfo) (f := f) (act := act)
          (pos := pt.pos) (phase := pt.phase) (established := []) (target := pi.next)
          (first := [(.binding act displacedName, walk)]) with
        ⟨why, out⟩ | ⟨C, eq, ⟨no, _⟩ | ⟨ends, more, q, rfl⟩⟩
      · refine .inl (Dead.accThrough fun v => fun w => Dead.through (fun q => ?_) w)
        unfold assignedAt
        rw [d]
        dsimp only
        rw [out]
        exact fun _ => True.intro
      · cases no
      · refine .inr ⟨walk, ends, more, q, rfl, ?_⟩
        refine congrArg (accThrough left _ _ _) (funext fun v => ?_)
        refine congrArg (Row.read _) (congrArg through (funext fun T => ?_))
        unfold assignedAt
        rw [d]
        dsimp only
        rw [eq]
        rfl

/-! ## The step -/

/-- The step at which a function that a member called accumulates the cell its
reference parameter leads to is one of `HeldStep`: it writes the cell the result
over its present value, and keeps that value in the function's own temporary. The
row does not write the parameter (`leaves`), and its operand touches no place at
which the runs differ (`still`). Operand cover (#2185) allows the activation's
own bindings. To establish `still`, #2186 must also relate the checked states
of those temporaries to the actual run. -/
theorem callee_accumulates {c : SiteCode} {env : Env} {cells : CellMap} {temps : Temps} {s : StrandId}
    {m m' : Machine SourcePt} {es : List Effect} {st : Strand SourcePt} {h : Frame SourcePt}
    {fs : List (Frame SourcePt)} (raw : stepStrand c env m s = .next m' es) (found : m.strand? s = some st)
    (run : st.mode = .run) (idle : st.pending = []) (frames : st.frames = h :: fs) {f : SourceFn} {pi : PosInfo}
    (point : CalleePoint c h.point f pi) {p row : String} {operand : Tree} {left : Bool}
    (acc : AccumulatesThrough c pi p row operand left)
    (held : c.base.params.displaced c.base.source h.point h.act ≠ some .vacant)
    (own : (Place.binding h.act p).redirectBy st.reach.redirect = .binding h.act p)
    (old : (Place.binding h.act displacedName).redirectBy st.reach.redirect = .binding h.act displacedName)
    (free : differs cells temps (.binding h.act p) = false)
    (spare : differs cells temps (.binding h.act displacedName) = false) {T : Place} {ks : List Place}
    (here : m.store.root? (.binding h.act p) = some (.ref T ks)) (ne : T ≠ .binding h.act p) {act : ActId} {x : String}
    (target : T.redirectBy st.reach.redirect = .binding act x) {identity : Owned} {combine : Owned → Owned → Owned}
    {Ty : Owned → Prop} (cell : cells (.binding act x) = some (.op identity combine, Ty))
    (combines : Combines left (c.base.params.operation row []) combine Ty)
    (leaves : ∀ s' evs ctl, execRow st.reach (Code.rowAt c h.point h.act) m.store [] = .ok s' evs ctl →
      Leaves (.binding h.act p) evs)
    (still : ∀ s' evs ctl, execRow st.reach (settle (.binding h.act p) (.ref T ks)
        (withAtom c.base.params c.base.source h.act pi.scope pi.fuel operand back)) m.store [] = .ok s' evs ctl →
      ∀ a ∈ RowEvent.accesses evs, differs cells temps a.place.root = false) :
    HeldStep c cells temps s m m'
      ((temps.spoil (.binding act x)).put (.binding h.act displacedName) (some ⟨.binding act x, .varied⟩)) := by
  obtain ⟨_, _, _, ran⟩ := row_of_step raw found run idle frames
  rcases point.accumulates_through (act := h.act) acc held with dead | ⟨walk, ends, rel, q, _, made⟩
  · exact absurd ran dead.no
  · exact .cell found run idle frames
      (yields_through made ne own free here leaves target cell combines still) (fun _ => rfl) (fun _ => rfl)
      (.inr ⟨_, _, _, rfl⟩) target old cell spare

#print axioms callee_accumulates

end Varied
end Kernel
