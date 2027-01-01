module

public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.StateProof.Writes
public import Whitefoot.RowActsStatements.Forms

/-!
# A run whose last arrival saves nothing (#2416)

Between the two writes of an exchange an arrival saves what the second one goes
through (`ArrivalAt.saved`). A loop's header and a call go on from an arrival that
saves nothing. No clause of an act but `savedAfter` reads what its arrivals save, so a
run from such an arrival also ends at one (`taken_unmarked`), under no more
valuations.
-/

@[expose] public section

namespace Kernel

namespace FormsProof

open StateProof ExchangeOrigin

variable {σ : StateSetting}

/-- The arrival without what it saves. -/
abbrev _root_.Kernel.ArrivalAt.unmark (a : ArrivalAt σ) : ArrivalAt σ := { a with saved := none }

theorem unmark_self {a : ArrivalAt σ} (none_ : a.saved = none) : a.unmark = a := by
  obtain ⟨store, entry, history, place, took, saved⟩ := a
  change saved = none at none_
  subst none_
  rfl

theorem unmark_inj {a b : ArrivalAt σ} (same : a.unmark = b.unmark) (saved : a.saved = b.saved) : a = b := by
  obtain ⟨_, _, _, _, _, x⟩ := a
  obtain ⟨_, _, _, _, _, y⟩ := b
  simp only [ArrivalAt.unmark, ArrivalAt.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := same
  change x = y at saved
  subst saved
  rfl

/-- Whether an act changes the store, so that the arrival after it may save
something else than the one before it. -/
def changesStore : Act σ → Bool
  | .write .. | .through .. | .declare .. | .atomic .. => true
  | _ => false

theorem ordinary_quiet {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop} {act : Act σ}
    (quiet : changesStore act = false) : Ordinary st a prior act := by
  cases act <;> first | trivial | cases quiet

theorem placeUnder_fresh {st : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (root : String) (path : SPath) :
    placeUnder σ st (v.supply batch) root path = placeUnder σ st v root path := by
  have same := evalAll_supply v st batch fresh
  simp only [placeUnder, placeAtPath, rangeAddress, same] <;> rfl

theorem quiet_unmark {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (quiet : changesStore act = false) (taken : ActTaken σ st v a b act) :
    ActTaken σ st v a.unmark b.unmark act ∧ b.saved = a.saved := by
  cases act with
  | write | through | declare | atomic => cases quiet
  | branch =>
    obtain ⟨content, type, rfl⟩ := taken
    exact ⟨⟨content, type, rfl⟩, rfl⟩
  | leave =>
    obtain ⟨eq, rest⟩ := taken
    exact ⟨⟨congrArg ArrivalAt.unmark eq, rest⟩, congrArg (·.saved) eq⟩
  | _ =>
    obtain ⟨rfl, rest⟩ := taken
    exact ⟨⟨rfl, rest⟩, rfl⟩

theorem quiet_marked {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (quiet : changesStore act = false) (saved : b.saved = a.saved)
    (taken : ActTaken σ st v a.unmark b.unmark act) : ActTaken σ st v a b act := by
  cases act with
  | write | through | declare | atomic => cases quiet
  | branch =>
    obtain ⟨content, type, eq⟩ := taken
    exact ⟨content, type, unmark_inj eq saved⟩
  | leave =>
    obtain ⟨eq, rest⟩ := taken
    exact ⟨unmark_inj (b := { a with history := b.history }) eq saved, rest⟩
  | _ =>
    obtain ⟨eq, rest⟩ := taken
    obtain rfl := unmark_inj eq saved
    exact ⟨rfl, rest⟩

theorem change_unmark {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (changes : changesStore act = true) (taken : ActTaken σ st v a b act) : ActTaken σ st v a b.unmark act := by
  cases act with
  | write =>
    obtain ⟨p, h, formal, place, gives, put, same, attr, apart, typed, hist, alike, leaves, _, _⟩ := taken
    exact ⟨p, h, formal, place, gives, put, same, attr, apart, typed, hist, alike, leaves, savedAfter_none rfl,
      fun _ => rfl⟩
  | through =>
    obtain ⟨t, p, h, mem, sel, only, valid, place, gives, put, same, attr, apart, typed, hist, temp, leaves, _, _⟩ :=
      taken
    exact ⟨t, p, h, mem, sel, only, valid, place, gives, put, same, attr, apart, typed, hist, temp, leaves,
      savedAfter_none rfl, fun _ => rfl⟩
  | declare =>
    obtain ⟨p, at_, put, entry, took, others, kept, free, typed, hist, path, named, _⟩ := taken
    exact ⟨p, at_, put, entry, took, others, kept, free, typed, hist, path, named, rfl⟩
  | atomic =>
    obtain ⟨p, at_, held, entry, took, others, off, kept, nodes, typed, facts, hist, path, same, _⟩ := taken
    exact ⟨p, at_, held, entry, took, others, off, kept, nodes, typed, facts, hist, path, same, rfl⟩
  | _ => cases changes

/-- What a write saves is right of the place and the content it writes, which no
input of its own changes. -/
theorem change_marked {st : State σ} {v : SValuation} {one two : List (String × Option Held)} {a b : ArrivalAt σ}
    {act : Act σ} (fresh1 : ∀ n ∈ st.nodes, one.lookup n.name = none)
    (fresh2 : ∀ n ∈ st.nodes, two.lookup n.name = none)
    (changes : changesStore act = true) (known : ActTaken σ st (v.supply one) a b act)
    (taken : ActTaken σ st (v.supply two) a b.unmark act) : ActTaken σ st (v.supply two) a b act := by
  have same1 := evalAll_supply v st one fresh1
  have same2 := evalAll_supply v st two fresh2
  have gives : ∀ {w : WriteKind} {h h' : Option Held}, (w = .effect → b.saved = none) →
      WriteGives st (evalAll σ (v.supply one) st) h w → WriteGives st (evalAll σ (v.supply two) st) h' w →
      b.saved = none ∨ h = h' := by
    intro w h h' clean g g'
    rw [same1] at g
    rw [same2] at g'
    cases w with
    | value x => exact .inr (g.1.trans g'.1.symm)
    | effect => exact .inl (clean rfl)
    | consumed => exact .inr (Eq.trans g (Eq.symm g'))
  have clean : b.saved = none → ActTaken σ st (v.supply two) a b act := fun none_ => by
    rw [unmark_self none_] at taken
    exact taken
  cases act with
  | write =>
    obtain ⟨p, h, _, place, g, _, _, _, _, _, _, _, _, saved, effect⟩ := known
    have taken' := taken
    obtain ⟨p', h', formal, place', g', put, same, attr, apart, typed, hist, alike, leaves, _, _⟩ := taken'
    rw [placeUnder_fresh fresh1] at place
    have place2 := place'
    rw [placeUnder_fresh fresh2] at place2
    obtain rfl := Option.some.inj (place.symm.trans place2)
    rcases gives effect g g' with none_ | rfl
    · exact clean none_
    · exact ⟨p, h, formal, place', g', put, same, attr, apart, typed, hist, alike, leaves, saved, effect⟩
  | through =>
    obtain ⟨t, p, h, _, _, only, _, place, g, _, _, _, _, _, _, _, _, saved, effect⟩ := known
    have taken' := taken
    obtain ⟨t', p', h', mem, sel, only', valid, place', g', put, same, attr, apart, typed, hist, temp, leaves, _, _⟩ :=
      taken'
    have only2 := only'
    rw [same1] at only
    rw [same2] at only2
    obtain rfl := (List.cons.inj (only.symm.trans only2)).1
    have place2 := place'
    rw [Writes.throughPlace_val (u := v.supply one) (v := v) rfl rfl same1] at place
    rw [Writes.throughPlace_val (u := v.supply two) (v := v) rfl rfl same2] at place2
    obtain rfl := Option.some.inj (place.symm.trans place2)
    rcases gives effect g g' with none_ | rfl
    · exact clean none_
    · exact ⟨t, p, h, mem, sel, only', valid, place', g', put, same, attr, apart, typed, hist, temp, leaves, saved,
        effect⟩
  | declare =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, none_⟩ := known
    exact clean none_
  | atomic =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, none_⟩ := known
    exact clean none_
  | _ => cases changes

theorem permit_unmark {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    (permit : Permit st act a b prior) : Permit st act a b.unmark prior := by
  cases permit with
  | ordinary valid => exact .ordinary valid
  | finish s cut last pending write =>
    refine .finish s cut last pending fun v hv cover => ?_
    have w := write v hv cover
    exact ⟨w.address, w.resolves, w.saved, w.typed, w.value, w.put, w.kept, w.store, w.history, rfl⟩

section Steps

variable {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}

theorem change_from (changes : changesStore act = true)
    (here : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act)
    {w : SValuation} (from_ : FromAct st act a b.unmark prior w) : FromAct st act a b prior w := by
  obtain ⟨v, batch, holds, cover, fresh, taken, output⟩ := from_
  obtain ⟨one, clean, known⟩ := here v holds cover
  exact ⟨v, batch, holds, cover, fresh, change_marked clean fresh changes known taken, output⟩

theorem quiet_from (quiet : changesStore act = false) {less : SValuation → Prop} (fewer : ∀ v, less v → prior v)
    (here : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act)
    {w : SValuation} (from_ : FromAct st act a.unmark b.unmark less w) : FromAct st act a b prior w := by
  obtain ⟨v, batch, holds, cover, fresh, taken, output⟩ := from_
  have cover : CoversUnder σ st a v := cover
  obtain ⟨_, _, known⟩ := here v (fewer v holds) cover
  exact ⟨v, batch, fewer v holds, cover, fresh, quiet_marked quiet (quiet_unmark quiet known).2 taken, output⟩

end Steps

/-- Either the last arrival alone is replaced, or no act changes the store and both
ends of the run are, under any part of its valuations. -/
theorem run_unmark {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) :
    (∃ out', ActsTaken σ st acts a b.unmark prior out' ∧ ∀ w, out' w → out w) ∨
      ∀ less : SValuation → Prop, (∀ v, less v → prior v) →
        ∃ out', ActsTaken σ st acts a.unmark b.unmark less out' ∧ ∀ w, out' w → out w := by
  induction taken with
  | nil st a prior => exact .inr fun less fewer => ⟨less, .nil _ _ _, fewer⟩
  | @cons st act acts a a' b prior out permit here rest ih =>
    rcases ih with ⟨out', run, sub⟩ | both
    · exact .inl ⟨out', .cons _ _ _ _ _ _ _ _ (permit := permit) here run, sub⟩
    · cases changes : changesStore act with
      | true =>
        obtain ⟨out', run, sub⟩ := both (FromAct st act a a'.unmark prior) fun _ => change_from changes here
        refine .inl ⟨out', .cons _ _ _ _ _ _ _ _ (permit := permit_unmark permit) (fun v hv cover => ?_) run, sub⟩
        obtain ⟨batch, fresh, one⟩ := here v hv cover
        exact ⟨batch, fresh, change_unmark changes one⟩
      | false =>
        refine .inr fun less fewer => ?_
        obtain ⟨out', run, sub⟩ := both (FromAct st act a.unmark a'.unmark less) fun _ => quiet_from changes fewer here
        refine ⟨out', .cons _ _ _ _ _ _ _ _ (permit := .ordinary (ordinary_quiet changes)) (fun v hv cover => ?_) run, sub⟩
        obtain ⟨batch, fresh, one⟩ := here v (fewer v hv) cover
        exact ⟨batch, fresh, (quiet_unmark changes one).1⟩
  | @known st act acts a a' b prior x h out permit value here rest ih =>
    have here' : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a a' act := fun v hv cover => by
      obtain ⟨batch, fresh, one, _⟩ := here v hv cover
      exact ⟨batch, fresh, one⟩
    rcases ih with ⟨out', run, sub⟩ | both
    · exact .inl ⟨out', .known _ _ _ _ _ _ _ x h _ (permit := permit) value here run, sub⟩
    · cases changes : changesStore act with
      | true =>
        obtain ⟨out', run, sub⟩ := both (FromKnown st act a a'.unmark prior x h) fun _ from_ =>
          ⟨change_from changes here' from_.1, from_.2⟩
        refine .inl ⟨out', .known _ _ _ _ _ _ _ x h _ (permit := permit_unmark permit) value
          (fun v hv cover => ?_) run, sub⟩
        obtain ⟨batch, fresh, one, content⟩ := here v hv cover
        exact ⟨batch, fresh, change_unmark changes one, content⟩
      | false =>
        refine .inr fun less fewer => ?_
        obtain ⟨out', run, sub⟩ := both (FromKnown st act a.unmark a'.unmark less x h) fun _ from_ =>
          ⟨quiet_from changes fewer here' from_.1, from_.2⟩
        refine ⟨out', .known _ _ _ _ _ _ _ x h _ (permit := .ordinary (ordinary_quiet changes)) value
          (fun v hv cover => ?_) run, sub⟩
        obtain ⟨batch, fresh, one, content⟩ := here v (fewer v hv) cover
        exact ⟨batch, fresh, (quiet_unmark changes one).1, content⟩

/-- A run from an arrival that saves nothing also ends at one, which differs in
nothing else, under no more valuations. -/
theorem taken_unmarked {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (unmarked : a.saved = none) :
    ∃ out', ActsTaken σ st acts a b.unmark prior out' ∧ ∀ w, out' w → out w := by
  rcases run_unmark taken with one | both
  · exact one
  · have run := both prior fun _ holds => holds
    rw [unmark_self unmarked] at run
    exact run

/-- What a row gives a call's arguments holds at an arrival that saves nothing. -/
theorem arguments_unmarked {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} (given : ArgumentsGiven R src m s f st before info a inputs store events c a1 values)
    (unmarked : a.saved = none) :
    ∃ b out, b.saved = none ∧ ArgumentsGiven R src m s f st before info a inputs store events c b out := by
  obtain ⟨taken, entry, place, took, agree, rest⟩ := given
  obtain ⟨out, run, sub⟩ := taken_unmarked taken unmarked
  refine ⟨a1.unmark, out, rfl, run, entry, place, took, agree, ?_⟩
  cases c
  all_goals first
    | exact fun v hv cover => rest v (sub v hv) cover
    | obtain ⟨own, r, targs, ws, called, valid, ran, each⟩ := rest
      exact ⟨own, r, targs, ws, called, valid, ran, fun v hv cover => each v (sub v hv) cover⟩

/-- The leavings after a run are also the leavings after its stripped arrival. -/
theorem leavesIn_unmark {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) : LeavesIn act t ends S gone a.unmark b.unmark := by
  induction h with
  | nil st a valid => exact .nil st a.unmark valid
  | cons st root gone a h b valid left _ ih => exact .cons st root gone a.unmark h b.unmark valid left ih

end FormsProof

end Kernel
