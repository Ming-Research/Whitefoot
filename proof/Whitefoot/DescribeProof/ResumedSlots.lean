module

public import Whitefoot.DescribeProof.CallLanding
public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.RootTypes.Arrive

/-!
# The slots listed where a call resumes (part L8, #2187)

A call resumes at the statement after it, or at a later phase of its own
statement. Only the row that takes the value from the statement's own slot
reads one there (`again`). After a declaration, a write back or a call whose
results are released, the row lists none.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallLanding

open CallEdges EntryCalls SiteTargets FirstReads _root_.Kernel.DescribeProof.Formed
open RootTypes (letParts among one_among found_prod)

section Row

variable {P : Type} {N : Root → Prop}

private theorem edge_begins {mk : SourcePt → List Passed → P} {prm : RowParams} {info : PosLookup} {f : SourceFn}
    {act : ActId} {pos : SPos} {ph : Nat} {est : List String} {q : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {own : List String} :
    Begins N (edge mk prm info f act pos ph est q first own) := by
  unfold edge
  repeat' first
    | exact True.intro
    | dsimp only
    | split

/-- No two of the children a `let` reads its expression from. -/
private theorem side_alone {ks : List Tree} (one : (among letParts ks).length ≤ 1) {p q : String} {a : Tree}
    (found : ks.find? (·.prod == p) = some a) (side : letParts.contains p = true) (other : letParts.contains q = true)
    (ne : p ≠ q) : ks.find? (·.prod == q) = none := by
  cases second : ks.find? (·.prod == q) with
  | none => rfl
  | some b =>
    have is := found_prod found
    have is' := found_prod second
    have same := one_among one (List.mem_of_find?_eq_some found) (List.mem_of_find?_eq_some second)
      (by rw [is]; exact side) (by rw [is']; exact other)
    exact absurd (is.symm.trans ((congrArg Tree.prod same).trans is')) ne

private theorem no_value {s : Tree} (one : (among letParts s.kids).length ≤ 1) {p : String} {a : Tree}
    (found : s.kids.find? (·.prod == p) = some a) (side : letParts.contains p = true)
    (first : p ≠ "value_if") (second : p ≠ "value_match") : valueForm? s = none := by
  cases form : valueForm? s with
  | none => rfl
  | some v =>
    obtain ⟨mem, is⟩ := value_side form
    have own := found_prod found
    have same := one_among one (List.mem_of_find?_eq_some found) mem (by rw [own]; exact side)
      (by rcases is with is | is <;> rw [is] <;> decide)
    have eq := own.symm.trans (congrArg Tree.prod same)
    rcases is with is | is
    · exact absurd (eq.trans is) first
    · exact absurd (eq.trans is) second

private theorem early1 : ¬ leavePhase 0 ≤ 1 := by decide

variable {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {act : ActId} {pi : PosInfo}

/-- At the phase a statement keeps for its way out the row only jumps, unless
the result still waits in the statement's slot. -/
private theorem out_begins {l : Landing} (landed : Landed prm src f pt.pos pi.stmt l) (named : pt.fn = f.name)
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1) (phase : pt.phase = 1) :
    l = again pt.pos ∨ Begins N (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  cases landed with
  | packed | value | passed | tested | returned | assigned => exact .inl rfl
  | @tuple c g as kind form call calls =>
    right
    obtain ⟨⟨y, z⟩, form, eq⟩ := Option.map_eq_some_iff.1 form
    dsimp only at eq
    subst eq
    simp only [stmtRow, phase, early1, kind, form, call, callOf_instance calls, Option.bind_some, Option.isSome_none,
      Nat.one_ne_zero, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    exact edge_begins
  | @bound rhs kind right =>
    right
    have noCall := side_alone (one kind) right (by decide) (q := "call") (by decide) (by decide)
    have noPlace := side_alone (one kind) right (by decide) (q := "place") (by decide) (by decide)
    have noValue := no_value (one kind) right (by decide) (by decide) (by decide)
    simp only [stmtRow, phase, early1, kind, noCall, noPlace, noValue, right, Option.bind_none, Option.isSome_none,
      Nat.one_ne_zero, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    repeat' first
      | exact edge_begins
      | exact True.intro
      | contradiction
      | split
  | @updated param place kind update =>
    right
    unfold updatedBy? at update
    cases first : updateOf prm src pi.stmt with
    | some u =>
      simp only [stmtRow, phase, early1, kind, first, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      exact edge_begins
    | none =>
      rw [first] at update
      obtain ⟨u, second, _⟩ := Option.bind_eq_some_iff.1 update
      rw [← named] at second
      simp only [stmtRow, phase, early1, kind, first, second, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      exact edge_begins
  | @given q x kind init =>
    right
    simp only [stmtRow, phase, early1, kind, init, BEq.rfl, Bool.true_or, ↓reduceIte]
    repeat' first
      | exact edge_begins
      | exact True.intro
      | split
  | released kind | discarded kind | alone kind =>
    right
    simp only [stmtRow, phase, early1, kind, ↓reduceIte]
    exact edge_begins

/-- Nor does a row that releases a call's results take one of them: the strand
does, once the row has ended. -/
private theorem release_begins (kind : pi.stmt.prod = "expr_stmt") (phase : pt.phase = 3 ∨ pt.phase = 15) :
    Begins N (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  rcases phase with phase | phase
  all_goals
    simp only [stmtRow, phase, show ¬ leavePhase 0 ≤ 3 by decide, show ¬ leavePhase 0 ≤ 15 by decide, kind, ↓reduceIte]
    repeat' first
      | exact edge_begins
      | exact True.intro
      | split

/-- The row at a later phase of a statement whose call has returned is the one
of the statement that call's row ran. -/
private theorem later_row {t s : Tree} {q : SourcePt} (plain : pt.caller = none) (found : src.fn? pt.fn = some f)
    (stands : stmtAt f.body pt.pos = some t) (here : q.pos = pt.pos) (rowed : Rowed f q t s)
    (other : q.phase ≠ guardCallPhase) (phase : pt.phase = 1 ∨ pt.phase = 3 ∨ pt.phase = 15) :
    ∃ pi : PosInfo, pi.stmt = s ∧
      sourceRowOf prm src posInfo pt act = stmtRow (fun q _ => q) prm src posInfo pt act f pi := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = t.stmt ∧ pi.scope = scopeAt f pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by
    cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
    | none => rfl
    | some x =>
      have := (RootTypes.stage_return stage).2.1
      omega
  unfold sourceRowOf sourceRowWith
  simp only [plain, found, info, stage]
  unfold Rowed at rowed
  rw [here, ← sc, ← st] at rowed
  rcases rowed with ⟨_, none_, rfl⟩ | ⟨_, m, moved, rfl⟩ | ⟨two, _⟩
  rotate_right
  · exact absurd two other
  · refine ⟨pi, rfl, ?_⟩
    simp only [none_]
  · refine ⟨{ pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }, rfl, ?_⟩
    have zero : pt.phase ≠ 0 := by omega
    have eleven : pt.phase ≠ afterPartMove := by
      have : afterPartMove = 11 := rfl
      omega
    obtain ⟨fn, pos, ph, from_⟩ := pt
    have plain : from_ = none := plain
    subst plain
    have zero : ph ≠ 0 := zero
    have eleven : ph ≠ afterPartMove := eleven
    simp only [moved, zero, eleven, ↓reduceIte]

end Row

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {pt d : SourcePt} {t s : Tree} {l : Landing} {act : ActId}

private theorem own_slots {row : Row SourcePt} (found : (R.source src).fn? d.fn = some f)
    (stands : stmtAt f.body d.pos = some t) (kind : t.stmt.prod ≠ "return_stmt")
    (late : d.phase = 1 ∨ d.phase = 3 ∨ d.phase = 15)
    (begins : Begins (fun r => r ≠ .binding act (hiddenName "result" d.pos)) row) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) row d act = [] := by
  unfold hiddenSlots
  dsimp only
  refine List.append_eq_nil_iff.mpr ⟨List.append_eq_nil_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)
  · refine ite_eq_right ?_
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp only [found, Option.bind_some, stands, Option.map_some]
    exact ite_eq_right (by simpa using kind)

/-- Where a call resumes the row lists no hidden slot, unless it takes the
result from the statement's own. -/
theorem resumed_slots (reads : R.Reads src) (found : (R.source src).fn? f.name = some f)
    (stands : stmtAt f.body pt.pos = some t) (rowed : Rowed f pt t s)
    (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (landed : LandedAt (R.params src) (R.source src) f pt s l) (next : l.next.map (pointOf f.name) = some d) :
    (∃ ph, l = .held [hiddenName "result" pt.pos] (some ((pt.pos, ph), []))) ∨
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) d act) d
        act = [] := by
  rcases landed with ⟨other, landed⟩ | ⟨_, rfl⟩
  rotate_left
  · exact .inl ⟨_, rfl⟩
  refine Or.imp (fun (is : l = again pt.pos) => ⟨1, is⟩) id ?_
  have same : s.prod = t.stmt.prod := by
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, _, moved, rfl⟩ | ⟨two, _⟩
    · rfl
    · exact partMove_prod moved
    · exact absurd two other
  -- At a later phase of the statement itself.
  have own (ph : Nat) (at_ : d = pointOf f.name ((pt.pos, ph), [])) (late : ph = 1 ∨ ph = 3 ∨ ph = 15)
      (kind : s.prod ≠ "return_stmt")
      (begins : ∀ pi : PosInfo, pi.stmt = s → Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos))
        (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo d act f pi)) :
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) d act) d
        act = [] := by
    subst at_
    refine own_slots found stands (by rw [← same]; exact kind) late ?_
    refine FormsProof.row_begins reads (d := pointOf f.name ((pt.pos, ph), [])) rfl
      (show ph ≠ 2 by omega) (show ph ≠ runLeavePhase by unfold runLeavePhase; omega)
      (show ph ≠ loopLaunchPhase by unfold loopLaunchPhase; omega) ?_
    obtain ⟨pi, st, eq⟩ := later_row (prm := R.params src) (act := act) (pt := pointOf f.name ((pt.pos, ph), []))
      (q := pt) rfl found stands rfl rowed other late
    rw [eq]
    exact begins pi st
  -- At the statement after it, or at its own way out where bindings leave.
  have onward_ {p : SPos} (kind : s.prod ≠ "return_stmt")
      (at_ : ((followingWith f.body p).map (stmtContinuation posInfo f pt.pos)).map (pointOf f.name) = some d) :
      l = again pt.pos ∨
        hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) d act) d
          act = [] := by
    obtain ⟨u, some_, eq⟩ := Option.map_eq_some_iff.1 at_
    obtain ⟨a, followed, rfl⟩ := Option.map_eq_some_iff.1 some_
    unfold stmtContinuation at eq
    split at eq
    · right
      subst eq
      have came := resume_came _ _ _ _ _ followed
      have phases : a.1.2 ≠ 2 ∧ a.1.2 ≠ runLeavePhase ∧ a.1.2 ≠ loopLaunchPhase := by
        unfold runLeavePhase loopLaunchPhase
        rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      refine SitePlaces.no_slots ?_ (FormsProof.row_begins reads (d := pointOf f.name a) rfl phases.1 phases.2.1 phases.2.2
        (fresh_begins (fun g hg => reads_unhashed reads hg) rfl
          (FormsProof.came_fresh (d := pointOf f.name a) found came) act))
      rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only <;> omega
    · by_cases again_ : l = again pt.pos
      · exact .inl again_
      right
      refine own 1 eq.symm (.inl rfl) kind fun pi st => ?_
      subst st
      subst eq
      exact (out_begins (pt := pointOf f.name ((pt.pos, 1), [])) landed rfl one rfl).resolve_left again_
  cases landed with
  | packed | value | passed | tested | returned | assigned => exact .inl rfl
  | tuple kind | bound kind | updated kind | alone kind => exact onward_ (by rw [kind]; decide) next
  | given kind => exact onward_ (by rw [kind]; decide) next
  | released kind =>
    right
    obtain ⟨u, some_, eq⟩ := Option.map_eq_some_iff.1 next
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 some_
    refine own 3 eq.symm (.inr (.inl rfl)) (by rw [kind]; decide) fun pi st => ?_
    subst eq
    exact release_begins (by rw [st]; exact kind) (.inl rfl)
  | discarded kind =>
    right
    refine own 15 (Option.some.inj next).symm (.inr (.inr rfl)) (by rw [kind]; decide) fun pi st => ?_
    obtain rfl := Option.some.inj next
    exact release_begins (by rw [st]; exact kind) (.inr rfl)

end Kernel.DescribeProof.CallLanding
