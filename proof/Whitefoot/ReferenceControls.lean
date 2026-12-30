import Whitefoot.ReferenceOrigins

/-! # Control of a run member before hand-back

The reference graph merges several machine phases. Check the phase of
the actual successor separately, before applying MemberAt.next.
-/

namespace Kernel.ReferenceControls

def phase (k : Nat) : Bool := k == 0 || k == leavePhase 0 || k == leavePhase 1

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
      let k := if next.1 == (last, 1) && !called then runLeavePhase else next.1.2
      phase k || (k == runLeavePhase && code.inRun s.fn next.1.1)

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

namespace Kernel.ReferenceControls

variable {prm : RowParams} {src : Source} {pt : SourcePt} {a : ActId} {fn : SourceFn} {pi : PosInfo}

private theorem choose {i : Nat} (ok : branch fn pt.pos pi i = true) :
    RowFinishes localGo
      (match testTarget posInfo fn pt.pos 0 [] pi.stmt i (testEdge fn.body pt.pos pi.stmt pi.next i) with
       | some q => Row.finish (.goto {fn := pt.fn, pos := q.1.1, phase := q.1.2})
       | none => .outside whyNormalExit) := by
  simp only [branch] at ok
  split
  · rename_i q eq
    rw [eq, Option.all_some] at ok
    exact .finish _ (.inl ⟨_, rfl, ok⟩)
  · exact .outside _

/-- The successful controls of a checked statement at phase zero.
Expression and place evaluations may read arbitrary values. -/
theorem zero (ok : statement prm src pt.fn fn pt.pos pi = true) (start : pt.phase = 0) :
    RowFinishes localGo (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  unfold statement at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
  have edge := ok.1.1.1.1.2
  have low : ¬ leavePhase 0 ≤ 0 := by decide
  have other : ((0 : Nat) == 1) = false := rfl
  rcases ok.2 with (⟨⟨⟨kind, form⟩, value⟩, rhs⟩ | ⟨⟨⟨kind, update⟩, target⟩, expr⟩) |
      ⟨⟨⟨kind, expr⟩, yes⟩, no⟩
  · obtain ⟨r, found, expr⟩ := (Option.any_eq_true _ _).mp rhs
    obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, spawn⟩, fork⟩ := plain
    simp only [stmtRow, start, low, ↓reduceIte, kind, form, value, found, other,
      Bool.false_eq_true, atExpr, call, spawn, object, instance_, fork]
    exact RowFinishes.of_withExpr fun _ => .write _ _ _ (edge_go edge)
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [stmtRow, start, kind, update, target, atExpr, call, object, instance_,
      beq_self_eq_true, ↓reduceIte, low, other, Bool.false_eq_true]
    apply RowFinishes.of_withExpr
    intro h
    split
    · apply RowFinishes.of_withPlace
      intro q
      split
      · exact .outside _
      · exact .write _ _ _ (edge_go edge)
      · exact .read _ _ fun _ => .write _ _ _ (.write _ _ _ (edge_go edge))
    · exact .outside _
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [stmtRow, start, kind, atExpr, call, object, instance_, beq_self_eq_true,
      ↓reduceIte, low, other, Bool.false_eq_true, List.append_nil]
    apply RowFinishes.of_withExpr
    intro h
    split
    · exact choose (pt := pt) yes
    · exact choose (pt := pt) no
    · exact .outside _

#print axioms zero

end Kernel.ReferenceControls

namespace Kernel.ReferenceControls

variable {prm : RowParams} {src : Source} {pt : SourcePt} {a : ActId} {fn : SourceFn} {pi : PosInfo}

theorem ordinary (ok : statement prm src pt.fn fn pt.pos pi = true)
    (stage : phase pt.phase = true) :
    RowFinishes localGo (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [phase, Bool.or_eq_true, beq_iff_eq] at stage
  have facts := ok
  simp only [statement, Bool.and_eq_true] at facts
  rcases stage with (start | first) | second
  · exact zero ok start
  · simp only [stmtRow, first, Nat.le_refl, ↓reduceIte, Nat.sub_self]
    exact edge_go facts.1.1.2
  · simp only [stmtRow, second, show leavePhase 0 ≤ leavePhase 1 from by decide, ↓reduceIte,
      show leavePhase 1 - leavePhase 0 = 1 from rfl]
    exact edge_go facts.1.2

theorem source (ok : statement prm src pt.fn fn pt.pos pi = true)
    (known : src.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (plain : pt.caller = none) (stage : phase pt.phase = true) :
    RowFinishes localGo (sourceRowOf prm src posInfo pt a) := by
  have conditions := ok
  simp only [statement, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at conditions
  have moves := conditions.1.1.1.1.1
  have kind : pi.stmt.prod ≠ "return_stmt" := by
    rcases conditions.2 with (bind | set) | test
    · rw [bind.1.1.1]; decide
    · rw [set.1.1.1]; decide
    · rw [test.1.1.1]; decide
  have list : listStage? prm src pt.fn pi.stmt pt.phase = none := by
    simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, plain, known, info, list, moves]
  exact ordinary ok stage

/-- Only a run's continuation may enter the special leave phase. -/
def Allowed (code : SiteCode) (pt : SourcePt) : Prop :=
  phase pt.phase = true ∨ pt.phase = runLeavePhase ∧ code.inRun pt.fn pt.pos = true

theorem plainRow {code : SiteCode} (rows : code.hasRunRows = true)
    (known : code.base.source.fn? pt.fn = some fn) (stage : Allowed code pt)
    (info : posInfo fn pt.pos = some pi)
    (ok : statement code.marking.base.params code.base.source pt.fn fn pt.pos pi = true) :
    RowFinishes localGo (code.marking.plainRow {pt with caller := none} a) := by
  have noLoop : code.marking.isLoop pt.fn pt.pos = false := by
    cases h : code.marking.isLoop pt.fn pt.pos with
    | false => rfl
    | true =>
      obtain ⟨s, mem, test⟩ := List.any_eq_true.mp h
      have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)).1
      simp [form] at test
  have found : code.marking.base.source.fn? pt.fn = some fn := known
  unfold SiteCode.plainRow
  simp only [found, noLoop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [statement, Bool.and_eq_true] at ok
    exact edge_go ok.1.1.1.2
  · rename_i notLeave
    apply source (pt := {pt with caller := none}) ok known info rfl
    rcases stage with ordinary | ⟨leave, group⟩
    · exact ordinary
    · exact (notLeave (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr leave, group⟩)).elim

#print axioms plainRow

end Kernel.ReferenceControls
