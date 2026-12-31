module

public import Whitefoot.ReferenceOrigins

/-! # Control of a run member before hand-back

The reference graph merges several machine phases. Check the phase of
the actual successor separately, before applying MemberAt.next.
-/

@[expose] public section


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

/-- Ordinary bindings, assignments, two-way tests, conditional values and
deliveries. A call or object operation would need its own continuation proof. -/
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
     (s.prod == "if_stmt" && expr s && branch fn p pi 0 && branch fn p pi 1) ||
     (s.prod == "let_stmt" && (formOf s).isNone &&
      (valueForm? s).any (fun v => v.prod == "value_if" && expr v) && branch fn p pi 0 && branch fn p pi 1) ||
     (s.prod == "value_if" && expr s && branch fn p pi 0 && branch fn p pi 1) ||
     (s.prod == "give_stmt" &&
      (enclosingInit fn.body p).any (fun q => afterEdge fn p 0 (followingWith fn.body q.1)) && expr s))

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
  have later : ((0 : Nat) == 13) = false := rfl
  rcases ok.2 with ((((⟨⟨⟨kind, form⟩, value⟩, rhs⟩ | ⟨⟨⟨kind, update⟩, target⟩, expr⟩) |
      ⟨⟨⟨kind, expr⟩, yes⟩, no⟩) | ⟨⟨⟨⟨kind, form⟩, value⟩, yes⟩, no⟩) | ⟨⟨⟨kind, expr⟩, yes⟩, no⟩) |
      ⟨⟨kind, init⟩, expr⟩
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
  · obtain ⟨v, found, both⟩ := (Option.any_eq_true _ _).mp value
    obtain ⟨two, expr⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [stmtRow, start, kind, form, found, two, atExpr, call, object, instance_, beq_self_eq_true,
      ↓reduceIte, low, other, Bool.false_eq_true, List.append_nil]
    apply RowFinishes.of_withExpr
    intro h
    split
    · exact choose (pt := pt) yes
    · exact choose (pt := pt) no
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
  · obtain ⟨⟨q, x⟩, owner, leads⟩ := (Option.any_eq_true _ _).mp init
    obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [stmtRow, start, kind, owner, atExpr, call, object, instance_, ↓reduceIte, low, other, later,
      Bool.or_self, Bool.false_eq_true]
    exact RowFinishes.of_withExpr fun _ => .write _ _ _ (edge_go leads)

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
    rcases conditions.2 with ((((bind | set) | test) | value) | inner) | give
    · rw [bind.1.1.1]; decide
    · rw [set.1.1.1]; decide
    · rw [test.1.1.1]; decide
    · rw [value.1.1.1.1]; decide
    · rw [inner.1.1.1]; decide
    · rw [give.1.1]; decide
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

namespace Kernel.ReferenceControls

variable {code : SiteCode} {pt : SourcePt} {a : ActId} {v : MemberAt}

/-- Waiting starters already face their continuation. Preparation instead
faces the same site with a launch tag. -/
def Stage (code : SiteCode) (_ : ActId) (pt : SourcePt) : Prop :=
  ∀ v, pt.caller = some (.member v) → pt.phase ≠ memberReturnPhase → Allowed code pt

theorem plain (role : pt.caller = none) : Stage code a pt := by
  intro _ member
  rw [role] at member
  cases member

theorem next (valid : phase pt.phase = true ∨
    pt.phase = runLeavePhase ∧ code.inRun v.fn pt.pos = true) : Stage code a (v.next pt) := by
  unfold MemberAt.next
  split
  · split
    · intro _ impossible
      cases impossible
    · exact fun _ _ _ => valid
  · exact fun _ _ active => (active rfl).elim

theorem back {s : SourceSite} {q : SourcePt} (point : pt.RunPoint code)
    (here : code.siteAt pt = some s) (form : s.form = .run)
    (role : q.caller = none) (valid : phase q.phase = true ∨
      q.phase = runLeavePhase ∧ code.inRun s.fn q.pos = true) :
    Stage code a (backTo pt.inside q) := by
  cases inside : pt.inside with
  | none => exact plain role
  | some w =>
    apply next
    rw [(point.enclosing here form w inside).2.1]
    exact valid

theorem localRow {fn : SourceFn} (rows : code.hasRunRows = true)
    (tested : checked code = true) (point : pt.RunPoint code) (inside : pt.inside = some v)
    (known : code.base.source.fn? pt.fn = some fn) (stage : Allowed code pt) :
    RowFinishes localGo (code.marking.plainRow {pt with caller := none} a) := by
  cases info : posInfo fn pt.pos with
  | some pi => exact plainRow rows known stage info (atMember tested point inside known info)
  | none =>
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
    · rename_i leaving
      obtain ⟨s, mem, test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp leaving).2
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      obtain ⟨⟨same, form⟩, pos⟩ := test
      have positions := SiteCode.hasRunRows.rows (code := code.marking) rows s mem fn
        (by rw [same]; exact found)
      rw [form] at positions
      obtain ⟨t, atPos⟩ := positions _ (List.mem_of_elem_eq_true pos)
      simp [posInfo, atPos] at info
    · simp only [sourceRowOf, sourceRowWith, found, info]
      exact .outside _

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

theorem transfer (ok : ReferenceRun c.code) (tested : checked c.code = true)
    (before : RunFrame c.code L f.act f.point) (stage : Stage c.code f.act f.point)
    (run : Launch.Running c env m t f fs store evs ctl)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase) :
    (∃ q, ctl = .goto (v.next q) ∧ phase q.phase = true) ∨
      ∃ ends rel q, ctl = .scopeExit ends rel (v.next q) ∧ phase q.phase = true := by
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  obtain ⟨origin, same, _⟩ := before.1 v inside
  have member := origin.hasMember ok.rows
  obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
  rw [same] at found
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp [SiteCode.rowAt, away, role, member, ordinary] at row
  exact own_execRow_finishes (Q := fun k =>
    (∃ q, k = .goto (v.next q) ∧ phase q.phase = true) ∨
      ∃ ends rel q, k = .scopeExit ends rel (v.next q) ∧ phase q.phase = true)
    t.reach (v.row_finishes f.act (fun _ h => localGo.member h v f.act)
      (localRow ok.rows tested before.1 inside found (stage v role ordinary))) row

theorem away (ok : ReferenceRun c.code) (tested : checked c.code = true)
    (before : RunFrame c.code L f.act f.point) (stage : Stage c.code f.act f.point)
    (run : Launch.Running c env m t f fs store evs ctl)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (Stage c.code) f (m.counts f.origin) m.store.acts
      (n.members.drop m.members.length) ctl := by
  rcases before.2.1 noSite with role | ⟨w, role⟩
  · apply StandingFrames.leadsAt_of_leadsTo
    refine own_execRow_finishes t.reach ?_ run.row
    cases known : c.code.base.source.fn? f.point.fn with
    | none => exact FollowedRefs.unknown_row (c := c.code) known trivial
    | some fn =>
      rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
      simp only [SiteCode.rowAt, noSite, role]
      have flows := SiteCode.plainFlows (code := c.code) (pt := f.point)
        (a := f.act) (prm := c.code.base.params) rfl ok.rows ok.texts known
      have eq : { f.point with caller := none } = f.point := by rw [← role]
      rw [eq] at flows
      exact flows.mono fun _ h => h.mono (fun _ lead => plain lead.1)
        (fun _ enter _ _ _ => plain enter.1) (fun _ h => h.elim)
  · by_cases last : f.point.phase = memberReturnPhase
    · have inside : f.point.inside = some w := by simp [SourcePt.inside, role]
      have member := (before.1 w inside).1.hasMember ok.rows
      apply StandingFrames.leadsAt_of_leadsTo
      refine own_execRow_finishes t.reach ?_ run.row
      rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
      simp only [SiteCode.rowAt, noSite, role, member, last, beq_self_eq_true, ↓reduceIte]
      exact w.handBack_finishes f.act trivial
    · rcases transfer ok tested before stage run noSite role last with
        ⟨q, rfl, valid⟩ | ⟨_, _, q, rfl, valid⟩ <;> exact next (a := f.act) (.inl valid)

theorem site {s : SourceSite} (tested : checked c.code = true)
    (point : f.point.RunPoint c.code) (run : Launch.Running c env m t f fs store evs ctl)
    (here : c.code.siteAt f.point = some s) (form : s.form = .run) :
    StandingFrames.LeadsAt (Stage c.code) f (m.counts f.origin) m.store.acts
      (n.members.drop m.members.length) ctl := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  cases found : c.code.base.source.fn? s.fn with
  | none =>
    simp only [SiteCode.rowAt, here, siteRow, found, execRow] at row
    cases row
  | some fn =>
    cases ready : s.ready fn f.point with
    | false =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      have prep : ∃ refs, ctl = .goto { f.point with caller := some (.launch none refs f.point.inside) } :=
        own_execRow_finishes (Q := fun k => ∃ refs,
          k = .goto { f.point with caller := some (.launch none refs f.point.inside) }) t.reach
          (readRefs_finishes (homeIn f.point.inside f.act)
            (k := fun refs => .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
            (fun refs => .finish _ ⟨refs, rfl⟩) (usedRefs fn s.positions) []) row
      obtain ⟨refs, rfl⟩ := prep
      show Stage c.code f.act _
      intro _ impossible
      cases impossible
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · rename_i members made
        split at row
        · cases row
        · rename_i last target endsAt
          simp only [execRow] at row
          cases row
          constructor
          · have test := List.all_eq_true.mp tested s (List.mem_of_find?_eq_some here)
            rw [found, Option.any_some] at test
            have valid := (Bool.and_eq_true_iff.mp test).1
            unfold resume at valid
            rw [endsAt, Option.all_some] at valid
            apply back point here form rfl
            rcases Bool.or_eq_true_iff.mp valid with ordinary | leave
            · exact .inl ordinary
            · obtain ⟨stage, group⟩ := Bool.and_eq_true_iff.mp leave
              exact .inr ⟨eq_of_beq stage, group⟩
          · intro j e entry _ _ _
            obtain ⟨p, _, created⟩ :=
              (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e entry
            obtain ⟨_, _, ⟨_, _, called⟩ | own⟩ := RowReasons.siteMember_entry created
            · rw [called]
              intro _ impossible
              cases impossible
            · rw [own]
              exact next (.inl rfl)

theorem reached (ok : ReferenceRun c.code) (tested : checked c.code = true)
    (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On (Stage c.code) m := by
  induction past with
  | start =>
    intro y hy
    rw [List.mem_singleton.mp hy]
    refine StandingFrames.at_run rfl fun g hg => ?_
    rw [List.mem_singleton.mp hg]
    exact plain c.code.entry_caller
  | @step u z R src before step ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    refine (StandingFrames.stepAtFrame (K' := Stage c.code)
      before.reached step (ih active) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      ?_).resolve_left (fun bad => bad live)
    intro g frame old prior id which st lookup out events control row
    subst src
    obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
      (n := z) step frame lookup row
    subst id
    have actual := ok.running before run
    cases here : c.code.siteAt g.point with
    | none => exact away (n := z) ok tested actual prior run here
    | some s =>
      have form := eq_of_beq (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp ok.rows s (List.mem_of_find?_eq_some here))).1
      exact site (n := z) tested actual.1 run here form

theorem goes (ok : ReferenceRun c.code) (tested : checked c.code = true)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs ctl)
    (noSite : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase) :
    (∃ p, ctl = .goto p) ∨ ∃ ends rel p, ctl = .scopeExit ends rel p := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have stage := reached ok tested past run.live t (List.mem_of_find?_eq_some run.lookup) f facing
  rcases transfer ok tested (ok.running past run) stage run noSite role ordinary with
    ⟨_, eq, _⟩ | ⟨_, _, _, eq, _⟩
  · exact .inl ⟨_, eq⟩
  · exact .inr ⟨_, _, _, eq⟩

#print axioms reached
#print axioms goes

end Kernel.ReferenceControls

namespace Kernel.ReferenceRun

theorem listedAway {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (before : Followed c env m L) (listed : RefersAsListed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) (step : stepBy c env m t.id = some n)
    (active : n.ended = none) (away : c.code.siteAt f.point = none)
    (returns : ∀ {v : MemberAt} {d : ReferenceDelivery}, f.point.caller = some (.member v) →
      f.point.phase = memberReturnPhase → L.owed f.act = some d →
      ∀ name ∈ d.names,
        (∀ value, m.store.root? (.binding f.act name) = some value →
          ∀ p ∈ value.places, ∀ x, p.root ≠ .binding f.act x) ∧
        ∀ y ∈ m.strands, ∀ g ∈ y.facing, g.act = d.recipient →
          RefersAsListed.Fits L f.act c.code g.point name) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have actual := ok.running before run
  rcases actual.2.1 away with role | ⟨v, role⟩
  · have outer : f.point.inside = none := by simp [SourcePt.inside, role]
    exact listed.outerStep before run step active away outer (RunFrame.free (f := f) actual outer) ok.rows ok.texts
  · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
    obtain ⟨origin, same, _⟩ := actual.1 v inside
    have member := origin.hasMember ok.rows
    by_cases last : f.point.phase = memberReturnPhase
    · apply listed.memberReturn before run step active away role member last ok.direct origin
      intro d due
      obtain ⟨w, atPoint, owner⟩ := actual.2.2 d due
      cases Option.some.inj (inside.symm.trans atPoint)
      exact ⟨owner, returns role last due⟩
    · obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
      rw [same] at found
      exact listed.localMember before run step active away role member last ok.rows ok.texts found
        (ReferenceControls.goes ok tested before run away role last)

/-- Isolate the two obligations at a successful writer return. Ordinary
rows, launch, and returns without a debt need no store hypothesis. -/
theorem listedOfReturns {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (past : Followed c env m L) (live : m.ended = none)
    (returns : ∀ {u n : Machine SourcePt} {R : Ledger}
      {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
      {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}
      {d : ReferenceDelivery},
      Followed c env u R → RefersAsListed c env u R →
      Launch.Running c env u t f fs store evs ctl → stepBy c env u t.id = some n →
      n.ended = none → c.code.siteAt f.point = none → f.point.caller = some (.member v) →
      f.point.phase = memberReturnPhase → R.owed f.act = some d →
      ∀ name ∈ d.names,
        (∀ value, u.store.root? (.binding f.act name) = some value →
          ∀ p ∈ value.places, ∀ x, p.root ≠ .binding f.act x) ∧
        ∀ y ∈ u.strands, ∀ g ∈ y.facing, g.act = d.recipient →
          RefersAsListed.Fits R f.act c.code g.point name) : RefersAsListed c env m L := by
  have sites : ReferenceChecks.RunSteps c.code := ok.checks.runSteps (List.all_eq_true.mpr fun s mem =>
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.rows s mem)).1)
  apply past.listedOfRows live sites
  intro u n R t f fs store evs ctl before listed run step active away
  apply ok.listedAway tested before listed run step active away
  intro v d role last due
  exact returns before listed run step active away role last due

#print axioms listedOfReturns

end Kernel.ReferenceRun
