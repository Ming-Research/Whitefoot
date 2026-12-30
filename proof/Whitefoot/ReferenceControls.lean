import Whitefoot.ReferenceOrigins

/-! # Control of a run member before hand-back

The reference graph merges several machine phases. Check the phase of
the actual successor separately, before applying MemberAt.next.
-/

namespace Kernel.ReferenceControls

def phase (k : Nat) : Bool := k == 0 || k == runLeavePhase || k == leavePhase 0 || k == leavePhase 1

def localGo (ctl : Control SourcePt) : Prop :=
  (∃ p, ctl = .goto p ∧ phase p.phase = true) ∨
    ∃ ends rel p, ctl = .scopeExit ends rel p ∧ phase p.phase = true

def afterEdge (fn : SourceFn) (p : SPos) (k : Nat) (target : Option Arrival) : Bool :=
  (target.map (throughCompletion fn.body p k)).all fun a => phase a.1.2

theorem edge_go {fn : SourceFn} {p : SPos} {k : Nat} {target : Option Arrival}
    {prm : RowParams} {a : ActId} {est own : List String}
    {first : List (Place × (Owned → List ObjId))} (ok : afterEdge fn p k target = true) :
    RowFinishes localGo (edge (fun q _ => q) prm posInfo fn a p k est target first own) := by
  unfold edge
  unfold afterEdge at ok
  cases eq : target.map (throughCompletion fn.body p k) with
  | none => exact .outside _
  | some arrival =>
    obtain ⟨⟨q, ph⟩, passed⟩ := arrival
    rw [eq, Option.all_some] at ok
    dsimp only
    split
    · exact .finish _ (.inl ⟨_, rfl, ok⟩)
    · exact .finish _ (.inr ⟨_, _, _, rfl, ok⟩)

def expression (prm : RowParams) (src : Source) (name : String) (e : Tree) : Bool :=
  (callOf prm src e).isNone && (objectOf prm src e).isNone &&
  (instanceOf? prm src name none e).isNone && (spawnOf prm src e).isNone &&
  (instanceOf? prm src name (some "spawn") e).isNone

def branch (fn : SourceFn) (p : SPos) (pi : PosInfo) (i : Nat) : Bool :=
  let target := testEdge fn.body p pi.stmt pi.next i
  (testTarget posInfo fn p 0 [] pi.stmt i target).all fun a => phase a.1.2

/-- Ordinary bindings, assignments and two-way tests. A call or
object operation would need its own continuation proof. -/
def statement (prm : RowParams) (src : Source) (name : String) (fn : SourceFn)
    (p : SPos) (pi : PosInfo) : Bool :=
  let s := pi.stmt
  let expr := fun t : Tree => (t.kids.find? (·.prod == "expr")).any (expression prm src name)
  (partMove? pi.scope s).isNone && afterEdge fn p 0 pi.next &&
    afterEdge fn p 0 (followingWith fn.body p) &&
    afterEdge fn p (leavePhase 0) (testEdge fn.body p s pi.next 0) &&
    afterEdge fn p (leavePhase 1) (testEdge fn.body p s pi.next 1) &&
    ((s.prod == "let_stmt" && (formOf s).isNone && (valueForm? s).isNone &&
      (s.kids.find? (·.prod == "ordinary_let_rhs")).any expr) ||
     (s.prod == "set_stmt" && (updateOf prm src s).isNone &&
      (targetUpdateOf? prm src name s).isNone && expr s) ||
     (s.prod == "if_stmt" && expr s && branch fn p pi 0 && branch fn p pi 1))

def resume (code : SiteCode) (s : SourceSite) (fn : SourceFn) : Bool :=
  (s.positions.getLast?.bind fun last =>
    (followingWith fn.body last).map (last, ·)).all fun (last, target) =>
      let next := stmtContinuation posInfo fn last target
      let called := (posInfo fn last).any fun pi =>
        callStatement code.base.params code.base.source pi.stmt
      phase (if next.1 == (last, 1) && !called then runLeavePhase else next.1.2)

def checked (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    resume code s fn && s.solo.all fun member => (member.positions fn).all fun p =>
      (posInfo fn p).all (statement code.marking.base.params code.base.source s.fn fn p)

theorem localGo.member {ctl : Control SourcePt} (h : localGo ctl) (v : MemberAt) (a : ActId) :
    (∃ q, v.control a ctl = .goto (v.next q) ∧ phase q.phase = true) ∨
      ∃ ends rel q, v.control a ctl = .scopeExit ends rel (v.next q) ∧ phase q.phase = true := by
  rcases h with ⟨q, rfl, ok⟩ | ⟨ends, rel, q, rfl, ok⟩
  · exact .inl ⟨q, rfl, ok⟩
  · exact .inr ⟨_, _, q, rfl, ok⟩

#print axioms edge_go
#print axioms localGo.member

end Kernel.ReferenceControls

namespace Kernel.ReferenceControls

theorem atMember {code : SiteCode} {v : MemberAt} {pt : SourcePt} {fn : SourceFn} {pi : PosInfo}
    (ok : checked code = true) (point : pt.RunPoint code) (inside : pt.inside = some v)
    (known : code.base.source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi) :
    statement code.marking.base.params code.base.source pt.fn fn pt.pos pi = true := by
  obtain ⟨⟨s, mem, name, member, here, region, _⟩, same, within, _⟩ := point v inside
  have check := List.all_eq_true.mp ok s mem
  rw [name, same, known, Option.any_some] at check
  have pos : pt.pos ∈ member.positions fn := by
    apply List.mem_filter.mpr
    exact ⟨mem_bodyPositions_of_info info, List.isPrefixOf_iff_prefix.mpr (by rw [region]; exact within)⟩
  have actual := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 member here)
    pt.pos pos
  rw [info, Option.all_some] at actual
  exact actual

#print axioms atMember

end Kernel.ReferenceControls
