module

public import Whitefoot.ConcurrencyProof.AccumulatingRow
public import Whitefoot.ConcurrencyProof.CellSteps

/-! # The row at which a member accumulates a cell

A member of a derived site runs an assignment to a binding by the source's own
row, each name in the activation it belongs to (`SetPoint.row`). Where the
assignment accumulates the binding by an operation over its present value, read
from the binding or from a temporary, that row evaluates the operation, keeps the
old value in the member's own temporary and owes its release
(`SetPoint.accumulates`); where it marks the binding, the row writes it and owes
nothing (`SetPoint.marks`). A statement no statement follows has no such row: it
reaches no control (`Dead`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L2's rows for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

@[expose] public section


namespace Kernel
namespace Varied

open Operand

/-! ## Names of a member's own -/

theorem place_own (w : MemberAt) (own : ActId) {n : String} (home : w.home own n = own) :
    w.place own (.binding own n) = .binding own n := by
  simp [MemberAt.place, Place.binding, home]

theorem releases_own (w : MemberAt) (own : ActId) {n : String} (inner : w.isOuter n = false)
    (home : w.home own n = own) (ends : List String)
    (walk : Owned → List ObjId) (more : List (Place × (Owned → List ObjId))) :
    w.releases own ends ((.binding own n, walk) :: more) = (.binding own n, walk) :: w.releases own ends more := by
  have mine : w.leftToStarter own ends (.binding own n) = false := by
    simp [MemberAt.leftToStarter, Place.binding, inner]
  unfold MemberAt.releases
  rw [List.filter_cons_of_pos (by rw [mine]; rfl), List.map_cons, place_own w own home]

/-! ## Which statements mark a cell -/

/-- An operation over two atoms reads storage or computes, so it is no constant. -/
theorem constant_of_binary {prm : RowParams} {src : Source} {e : Tree} {z : String × Tree × Tree}
    (h : binaryRow? prm src e = some z) : constant? prm src e = none := by
  unfold binaryRow? at h
  unfold constant?
  split at h
  · rename_i kids
    simp only [kids]
  · rename_i kids
    rw [kids]
    rfl
  · rename_i kids
    split at h
    · rename_i call _ _
      simp only [kids, call]
    · cases h
  · cases h

/-- A statement that gives a binding no constant marks none. -/
theorem unmarked {c : SiteCode} {fn : String} {pos : SPos} {f : SourceFn} {pi : PosInfo} {x : String} {e : Tree}
    (fn_ : c.base.source.fn? fn = some f) (info : posInfo f pos = some pi) (set_ : wholeSet? pi.stmt = some (x, e))
    (computed : constant? c.base.params c.base.source e = none) : c.marks fn pos = false := by
  cases m : c.marks fn pos with
  | false => rfl
  | true =>
    exfalso
    unfold SiteCode.marks at m
    rw [fn_] at m
    obtain ⟨s, _, m⟩ := List.any_eq_true.mp m
    obtain ⟨y, _, m⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp m).2
    obtain ⟨z, got, _⟩ := (Option.any_eq_true _ _).mp ((Bool.and_eq_true _ _).mp m).2
    obtain ⟨st, at_, wrote⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨s0, stands, rfl⟩ := Option.map_eq_some_iff.mp info
    have same : st = s0.stmt := by
      have at_ : (stmtAt f.body pos).map (·.stmt) = some st := at_
      rw [stands] at at_
      exact (Option.some.inj at_).symm
    subst same
    unfold MemberCtx.markAt at wrote
    obtain ⟨⟨x', e'⟩, set', wrote⟩ := Option.bind_eq_some_iff.mp wrote
    cases set'.symm.trans set_
    obtain ⟨_, _, wrote⟩ := Option.bind_eq_some_iff.mp wrote
    obtain ⟨_, _, wrote⟩ := Option.bind_eq_some_iff.mp wrote
    have wrote : (constant? c.base.params c.base.source e).map _ = some z := wrote
    rw [computed] at wrote
    cases wrote

/-! ## The row -/

/-- The first row of a statement that returns nothing, launches no site and moves
no part of a binding is the source's, in the member. -/
theorem member_row {c : SiteCode} {w : MemberAt} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {act : ActId}
    (site : c.siteAt pt = none) (role : pt.caller = some (.member w)) (member : c.hasMember w = true)
    (first : pt.phase = 0) (fn_ : c.base.source.fn? pt.fn = some f) (info : posInfo f pt.pos = some pi)
    (stays : (pi.stmt.prod == "return_stmt") = false) (unmoved : partMove? pi.scope pi.stmt = none) :
    (Code.rowAt c pt act : Row SourcePt) = w.row act (stmtRow (fun q _ => q) c.marking.base.params c.base.source posInfo
      { pt with caller := none } act f pi) := by
  obtain ⟨fn, pos, phase, who⟩ := pt
  cases (show phase = 0 from first)
  cases (show who = some (.member w) from role)
  have fn_ : c.base.source.fn? fn = some f := fn_
  have info : posInfo f pos = some pi := info
  have stage : listStage? c.marking.base.params c.base.source fn pi.stmt 0 = none := by simp [listStage_eq, stays]
  have base : sourceRowOf c.marking.base.params c.base.source posInfo { fn, pos, phase := 0, caller := none } act =
      stmtRow (fun q _ => q) c.marking.base.params c.base.source posInfo { fn, pos, phase := 0, caller := none } act
        f pi := by
    unfold sourceRowOf sourceRowWith
    simp only [fn_, info, stage, statementMove_none unmoved]
  have plain : c.marking.plainRow { fn, pos, phase := 0, caller := none } act =
      stmtRow (fun q _ => q) c.marking.base.params c.base.source posInfo { fn, pos, phase := 0, caller := none } act
        f pi := by
    have fn_ : c.marking.base.source.fn? fn = some f := fn_
    unfold SiteCode.plainRow
    simp only [fn_]
    exact (ite_eq_right (by simp)).trans ((ite_eq_right (by simp [loopLaunchPhase])).trans
      ((ite_eq_right (by simp [runLeavePhase])).trans base))
  show c.rowAt _ act = _
  simp only [SiteCode.rowAt, site, member, ↓reduceIte, show ((0 : Nat) == memberReturnPhase) = false from rfl,
    Bool.false_eq_true, plain]

/-- A point at which member `w` runs the first row of an assignment to a whole
binding, that launches no site and moves no part of a binding. -/
structure SetPoint (c : SiteCode) (w : MemberAt) (pt : SourcePt) (f : SourceFn) (pi : PosInfo) (x : String)
    (e : Tree) : Prop where
  launch : c.siteAt pt = none
  role : pt.caller = some (.member w)
  member : c.hasMember w = true
  first : pt.phase = 0
  fn : c.base.source.fn? pt.fn = some f
  info : posInfo f pt.pos = some pi
  set_ : wholeSet? pi.stmt = some (x, e)
  unmoved : partMove? pi.scope pi.stmt = none

namespace SetPoint

variable {c : SiteCode} {w : MemberAt} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {x r : String} {e : Tree}
  {act : ActId}

/-- The row there is the source's, in the member. -/
theorem row (h : SetPoint c w pt f pi x e) :
    (Code.rowAt c pt act : Row SourcePt) = w.row act (stmtRow (fun q _ => q) c.marking.base.params c.base.source posInfo
      { pt with caller := none } act f pi) :=
  member_row h.launch h.role h.member h.first h.fn h.info (by rw [(wholeSet_some h.set_).1]; rfl) h.unmoved

theorem fuel (h : SetPoint c w pt f pi x e) : pi.fuel = pi.stmt.tokens.length * 4 + 5 + 3 := by
  obtain ⟨s0, _, rfl⟩ := Option.map_eq_some_iff.mp h.info
  rfl

/-- An operand's row in the member is the source's, each name in the activation it
belongs to. -/
theorem operand (h : SetPoint c w pt f pi x e) (atom : Tree) :
    c.operandRow pt act pi atom =
      w.operand act (withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom back) := by
  unfold SiteCode.operandRow
  rw [h.role]
  rfl

/-- The row at which a member gives a binding the value of one operation over what
a whole binding `o` holds and an operand: the binding itself, or a temporary that
holds the binding's present value. The value the source's row displaces is kept in
the member's own temporary, whose release the row leaves owed first. That the
target holds a value is part L4's to say (`held`). The temporary belongs to
the member (`home`) and the starter does not release it (`old`). The latter
alone does not determine its home for names outside the current scope. -/
theorem accumulates (h : SetPoint c w pt f pi x e) (target : pi.scope.lookup x = some r) {o row : String}
    {atom : Tree} {t : Tok} {left : Bool}
    (binary : binaryRow? c.base.params c.base.source e =
      some (row, if left then named t else atom, if left then atom else named t))
    (found : pi.scope.lookup t.text = some o)
    (held : c.base.params.displaced c.base.source { pt with caller := none } act ≠ some .vacant)
    (old : w.isOuter displacedName = false) (home : w.home act displacedName = act) :
    Dead (Code.rowAt c pt act : Row SourcePt) ∨ ∃ walk ends rel q,
      c.base.params.displaced c.base.source { pt with caller := none } act = some (.held walk) ∧
      (Code.rowAt c pt act : Row SourcePt) = accRow left (c.base.params.operation row [])
        (w.place act (.binding act o)) (c.operandRow pt act pi atom)
        (displace (w.held act) (w.place act (.binding act r)) (.binding act displacedName)
          (.scopeExit ends ((.binding act displacedName, walk) :: rel) q)) := by
  have unmarked := unmarked h.fn h.info h.set_ (constant_of_binary binary)
  have made := accumulating_row (mk := fun q _ => q) (info := posInfo) (act := act) (f := f)
    (prm := c.marking.base.params) (src := c.base.source) (pt := { pt with caller := none }) h.set_ h.first target
    h.fuel binary found
  rw [h.operand atom]
  rw [h.row, made, row_accRow]
  cases d : c.base.params.displaced c.base.source { pt with caller := none } act with
  | none =>
    have shown : c.marking.base.params.displaced c.base.source { pt with caller := none } act = none :=
      (ite_eq_right (by rw [unmarked]; exact Bool.false_ne_true)).trans d
    refine .inl (Dead.accRow fun v => ?_)
    unfold assignedRow
    rw [shown]
    exact True.intro
  | some holds =>
    cases holds with
    | vacant => exact absurd d held
    | held walk =>
      have shown : c.marking.base.params.displaced c.base.source { pt with caller := none } act = some (.held walk) :=
        (ite_eq_right (by rw [unmarked]; exact Bool.false_ne_true)).trans d
      rcases edge_transfers (mk := fun q _ => q) (prm := c.marking.base.params) (info := posInfo) (f := f) (act := act)
          (pos := pt.pos) (phase := pt.phase) (established := []) (target := pi.next)
          (first := [(.binding act displacedName, walk)]) with
        ⟨why, out⟩ | ⟨C, eq, ⟨no, _⟩ | ⟨ends, more, q, rfl⟩⟩
      · refine .inl (Dead.accRow fun v => ?_)
        unfold assignedRow
        rw [shown]
        dsimp only
        rw [out]
        exact fun _ => True.intro
      · cases no
      · refine .inr ⟨walk, ends.filter fun n => !w.isOuter n, w.releases act ends more, w.next q, rfl, ?_⟩
        refine accRow_congr fun v => ?_
        have last : assignedRow c.marking.base.params c.base.source posInfo (fun q _ => q) { pt with caller := none } act
            f pi r (.owned v) = displace id (.binding act r) (.binding act displacedName)
              (.scopeExit ends ((.binding act displacedName, walk) :: more) q) (.owned v) := by
          unfold assignedRow
          rw [shown]
          dsimp only
          rw [eq]
          rfl
        rw [last, row_displace w act v (by intro _ _ _ no; cases no), place_own w act home]
        show displace _ _ _ (.scopeExit _ (w.releases act ends _) _) _ = _
        rw [releases_own w act old home]

/-- The row at which a member marks a binding is one write of the constant, and
what follows the write is a transfer or the statement's missing successor. -/
theorem marksRow (h : SetPoint c w pt f pi x e) (found : pi.scope.lookup x = some r) {v : Owned}
    (constant : constant? c.base.params c.base.source e = some v)
    (marked : c.marks pt.fn pt.pos = true) :
    ∃ last, (Code.rowAt c pt act : Row SourcePt) = .write (w.place act (.binding act r)) (.owned v) last ∧
      ((∃ why, last = .outside why) ∨ ∃ ctl, last = .finish ctl ∧ Transfers ctl) := by
  have made := marking_row (mk := fun q _ => q) (info := posInfo) (act := act) (f := f) (prm := c.marking.base.params)
    (src := c.base.source) (pt := { pt with caller := none }) h.set_ h.first found h.fuel constant
  have shown : c.marking.base.params.displaced c.base.source { pt with caller := none } act = some .vacant :=
    ite_eq_left marked
  rw [h.row, made]
  unfold assignedRow
  rw [shown]
  dsimp only
  rcases edge_transfers (mk := fun q _ => q) (prm := c.marking.base.params) (info := posInfo) (f := f) (act := act)
      (pos := pt.pos) (phase := pt.phase) (established := []) (target := pi.next) (first := []) with
    ⟨why, out⟩ | ⟨C, eq, ⟨_, q, rfl⟩ | ⟨ends, more, q, rfl⟩⟩
  · rw [out]
    exact ⟨_, rfl, .inl ⟨why, rfl⟩⟩
  · rw [eq]
    exact ⟨_, rfl, .inr ⟨_, rfl, .inl ⟨_, rfl⟩⟩⟩
  · rw [eq]
    exact ⟨_, rfl, .inr ⟨_, rfl, .inr ⟨_, _, _, rfl⟩⟩⟩

/-- The row at which a member marks a binding: it writes the binding, and reads
and releases nothing. -/
theorem marks (h : SetPoint c w pt f pi x e) (found : pi.scope.lookup x = some r) {v : Owned}
    (constant : constant? c.base.params c.base.source e = some v)
    (marked : c.marks pt.fn pt.pos = true) :
    Dead (Code.rowAt c pt act : Row SourcePt) ∨ ∃ ctl, Transfers ctl ∧
      (Code.rowAt c pt act : Row SourcePt) = .write (w.place act (.binding act r)) (.owned v) (.finish ctl) := by
  obtain ⟨last, row, ⟨why, rfl⟩ | ⟨ctl, rfl, moves⟩⟩ := h.marksRow (act := act) found constant marked
  · rw [row]
    exact .inl True.intro
  · exact .inr ⟨ctl, moves, row⟩

end SetPoint

end Varied
end Kernel
