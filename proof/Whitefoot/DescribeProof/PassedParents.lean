module

public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.PassedApart

/-!
# What a reference is taken of is live (part L8, #2162)

A reference to a part, to a run or to selected entries of what another reference
names, or selected by it, is live only where that other one was live when it was taken (`LiveReference.made`). The other is
one a variable holds, whose validity taking it asks (`holder_valid_of`), or one the
same statement formed. Of the second, `State.temporariesKept` says that no act
between can have ended it, or that it is a run of an own binding and only other bindings
were moved between, which end nothing of it (`kept_split`, `runs_split`). So it is live by
the act that formed it (`parent_live`).
-/

@[expose] public section


namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes
open StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-! ## What the acts have made and not ended -/

/-- `x` is what one of the acts made or read as a reference, and no act since can
end one. -/
def Unended (st : State σ) (acts : List (Act σ)) (x : String) : Prop :=
  ∃ before act since name, acts = before ++ act :: since ∧ act.makesReference? = some name ∧
    (∀ s ∈ since, s.mayEnd = false) ∧ ((st.applyAll before).perform act).canon name = x

/-- The references `State.temporariesKept` takes as made after some acts are ones
it began with, where none of the acts can end one, or made by the acts. The runs it
lists beside them are `runsAfter`. -/
theorem kept_split : ∀ (first : List (Act σ)) {rest : List (Act σ)} {st : State σ} {made : List String}
    {runs : List (String × String)}, st.temporariesKept made (first ++ rest) runs = true →
      ∃ now, (st.applyAll first).temporariesKept now rest (runsAfter st runs first) = true ∧
        ∀ x ∈ now, (x ∈ made ∧ ∀ s ∈ first, s.mayEnd = false) ∨ Unended st first x
  | [], _, _, made, _, h => ⟨made, h, fun _ mem => .inl ⟨mem, fun _ h => by cases h⟩⟩
  | act :: first, rest, st, made, runs, h => by
    simp only [List.cons_append, State.temporariesKept, Bool.and_eq_true] at h
    obtain ⟨now, kept, each⟩ := kept_split first h.2
    refine ⟨now, kept, fun x mem => ?_⟩
    rcases each x mem with ⟨old, quiet⟩ | ⟨before, act', since, name, rfl, makes, still, is⟩
    · unfold State.nextMade at old
      cases ends : act.mayEnd with
      | true =>
        rw [ends] at old
        simp at old
      | false =>
        simp only [ends, Bool.false_eq_true, ↓reduceIte, List.mem_append] at old
        rcases old with new | old
        · cases makes : act.makesReference? with
          | none =>
            rw [makes] at new
            simp at new
          | some name =>
            rw [makes] at new
            have is : x = (st.perform act).canon name := by simpa using new
            exact .inr ⟨[], act, first, name, rfl, makes, quiet, is.symm⟩
        · refine .inl ⟨old, fun s mem => ?_⟩
          rcases List.mem_cons.1 mem with rfl | mem
          · exact ends
          · exact quiet s mem
    · exact .inr ⟨act :: before, act', since, name, rfl, makes, still, is⟩

theorem ends_none {act : Act σ} (quiet : act.mayEnd = false) (st : State σ) (v : SValuation) (a : ArrivalAt σ) :
    act.ends st v a = none := by
  cases act <;> first | rfl | exact absurd quiet (by simp [Act.mayEnd])

/-- Acts that can end no reference spare each. -/
theorem taken_unended {h : Held} : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop}, (∀ s ∈ acts, s.mayEnd = false) → ActsTaken σ st acts a b prior out →
      TakenSparing h st acts a b prior out
  | [], _, _, _, _, _, _, taken => by
    cases taken
    exact .nil _ _ _
  | act :: acts, st, a, b, prior, out, quiet, taken => by
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    refine .cons st act acts a a' b prior mid out ?_ head
      (taken_unended (fun s mem => quiet s (List.mem_cons_of_mem _ mem)) later)
    intro v _ _ ev ends
    rw [ends_none (quiet act List.mem_cons_self)] at ends
    cases ends

/-- Such acts of an evaluation keep each root's version. -/
theorem unended_rootVer (laws : StateLaws σ) (r : String) : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → ArgumentActs acts → (∀ s ∈ acts, s.mayEnd = false) →
      (st.applyAll acts).rootVer r = st.rootVer r
  | [], _, _, _, _, _ => rfl
  | act :: acts, st, w, formed, evals, quiet => by
    obtain ⟨one, rest⟩ := formed_cons formed
    have still : act.quiet = true := by
      rcases argument_act_cases (evals act List.mem_cons_self) with ⟨root, ver, rfl⟩ | ⟨still, _⟩
      · exact absurd (quiet _ List.mem_cons_self) (by simp [Act.mayEnd])
      · exact still
    exact (unended_rootVer laws r (RootTypes.perform_wf laws w one) rest
      (fun s mem => evals s (List.mem_cons_of_mem _ mem)) fun s mem => quiet s (List.mem_cons_of_mem _ mem)).trans
      ((perform_quiet laws w act one still).1.rootVer r)

/-! ## A reference a variable holds, where another is taken of it -/

/-- A reference a version of a whole root holds is no temporary. -/
theorem holder_not_temporary {st : State σ} {ref : String} (holders : st.holdersOf ref ≠ []) :
    st.temporaryReference (st.canon ref) = false := by
  obtain ⟨⟨r, ver⟩, mem⟩ := List.exists_mem_of_ne_nil _ holders
  unfold State.holdersOf at mem
  have says := (List.mem_filter.1 mem).2
  dsimp only at says
  rw [Bool.or_eq_true] at says
  cases is : st.temporaryReference (st.canon ref) with
  | false => rfl
  | true =>
    exfalso
    unfold State.temporaryReference at is
    obtain ⟨formed, apart⟩ := Bool.and_eq_true_iff.1 is
    rcases says with read | given
    · split at read
      · next found =>
        rw [found] at formed
        cases formed
      · cases read
    · split at given
      · next found =>
        have out := List.all_eq_true.1 apart _ (List.mem_of_find?_eq_some found)
        rw [← beq_iff_eq.1 given] at out
        simp at out
      · next found =>
        have out := List.all_eq_true.1 apart _ (List.mem_of_find?_eq_some found)
        rw [← beq_iff_eq.1 given] at out
        simp at out
      · cases given

/-- What an act that takes a part or a run of `ref` asks of `ref`. -/
def ParentValid (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) : Prop :=
  referenceValid st a v ref = true ∨ validReferenceSource st a (evalAll σ v st) (st.canon ref) true = true

theorem rangeAt_parent {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name root : String} {path : SPath}
    {ty : σ.Ty} {selector : Capture} {extent : Term}
    (h : rangeAt σ st v a name root path ty selector extent = true) :
    (selector.canonical st.canon).parent?.all (validReferenceSource st a (evalAll σ v st) · true) = true := by
  unfold rangeAt at h
  dsimp only [Id.run, pure, bind] at h
  iterate 7
    split at h
    rotate_left
    · cases h
  split at h
  · cases h
  · next good => simpa using good

theorem parent_valid {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {v : SValuation}
    {batch : List (String × Option Held)} {ref : String} (parent : ref ∈ act.divides)
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (took : ActTaken σ st (v.supply batch) a b act) :
    ParentValid st a v ref := by
  have same : referenceValid st a (v.supply batch) ref = referenceValid st a v ref := by
    unfold referenceValid heldReferenceValid
    rw [evalAll_supply v st batch fresh]
  cases act with
  | slice name len r mode lo hi ty e =>
    obtain rfl := List.mem_singleton.1 parent
    obtain ⟨_, _, at_, _⟩ := took
    unfold sliceAt at at_
    dsimp only at at_
    split at at_
    · simp only [Bool.and_eq_true] at at_
      exact .inl (same.symm.trans at_.1.1.1)
    · cases at_
  | refPart name r path ty =>
    obtain rfl := List.mem_singleton.1 parent
    exact .inl (same.symm.trans took.2.2.1)
  | entries name len map set ty e =>
    obtain ⟨_, _, at_⟩ := took
    unfold mapEntriesAt at at_
    dsimp only at at_
    split at at_
    · obtain ⟨keys, _, all⟩ := (Option.any_eq_true ..).1 at_
      simp only [Bool.and_eq_true] at all
      refine .inl (same.symm.trans ?_)
      rcases List.mem_cons.1 parent with is | is
      · rw [is]
        exact all.1.1.1.1
      · rw [List.mem_singleton.1 is]
        exact all.1.1.1.2
    · cases at_
  | formRange name len root path ty sel e =>
    cases sel with
    | interval mode lo hi p =>
      obtain rfl : p = some ref := Option.mem_toList.1 parent
      obtain ⟨_, _, at_, _⟩ := took
      have valid := rangeAt_parent at_
      rw [evalAll_supply v st batch fresh] at valid
      exact .inr valid
    | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])
  | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])

theorem source_content {st : State σ} {a : ArrivalAt σ} {memo : List (String × Option Held)} {ref : String}
    {temporary : Bool} (valid : validReferenceSource st a memo ref temporary = true) :
    ∃ h, contentIn memo (st.canon ref) = some h := by
  refine Option.isSome_iff_exists.1 ?_
  unfold validReferenceSource at valid
  dsimp only at valid
  split at valid
  · cases at_ : a.place ref with
    | none =>
      rw [at_] at valid
      cases valid
    | some p =>
      rw [at_] at valid
      simp only [Option.any_some, Bool.and_eq_true] at valid
      exact valid.1.2
  · obtain ⟨r, _, valid⟩ := List.any_eq_true.1 valid
    cases at_ : a.place r.1 with
    | none =>
      rw [at_] at valid
      cases valid
    | some p =>
      rw [at_] at valid
      simp only [Option.any_some, Bool.and_eq_true] at valid
      exact valid.1.2

theorem ParentValid.content {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref : String}
    (valid : ParentValid st a v ref) (idem : st.canon (st.canon ref) = st.canon ref) :
    ∃ h, contentIn (evalAll σ v st) (st.canon ref) = some h := by
  rcases valid with valid | valid
  · unfold referenceValid at valid
    rcases Bool.or_eq_true_iff.1 valid with held | temporary
    · exact source_content held
    · exact Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 temporary).2
  · have := source_content valid
    rwa [idem] at this

/-- Where a binding of the state holds `ref`, a valid one does. -/
theorem holder_valid_of {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref : String}
    (valid : ParentValid st a v ref) (idem : st.canon (st.canon ref) = st.canon ref)
    (holders : st.holdersOf ref ≠ []) : heldReferenceValid st a v ref = true := by
  rcases valid with valid | valid
  · unfold referenceValid at valid
    rw [holder_not_temporary holders, Bool.false_and, Bool.false_and, Bool.or_false] at valid
    exact valid
  · have same : st.holdersOf (st.canon ref) = st.holdersOf ref := by
      unfold State.holdersOf
      rw [idem]
    have some_ : (st.holdersOf ref).isEmpty = false := by
      cases is : st.holdersOf ref with
      | nil => exact absurd is holders
      | cons _ _ => rfl
    unfold heldReferenceValid validReferenceSource
    unfold validReferenceSource at valid
    dsimp only at valid ⊢
    rw [same, idem] at valid
    simp only [some_, Bool.false_eq_true, ↓reduceIte] at valid ⊢
    exact valid

/-! ## Each reference another is taken of -/

/-- What an act takes a part or a run of is a value of the state. -/
theorem parent_known {st : State σ} {act : Act σ} {ref : String} (formed : act.formedIn st = true)
    (parent : ref ∈ act.divides) : st.has (st.canon ref) = true := by
  have value : st.readsVal ref = true → st.has (st.canon ref) = true := has_of_isVal
  cases act with
  | slice name len r mode lo hi ty e =>
    obtain rfl := List.mem_singleton.1 parent
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact value formed.1.1.1.1.1.2
  | refPart name r path ty =>
    obtain rfl := List.mem_singleton.1 parent
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact value formed.1.1.1.1.2
  | entries name len map set ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    rcases List.mem_cons.1 parent with is | is
    · rw [is]
      exact has_of_isVal formed.1.1.1.1.1.1.2
    · rw [List.mem_singleton.1 is]
      exact has_of_isVal formed.1.1.1.1.1.2
  | formRange name len root path ty sel e =>
    cases sel with
    | interval mode lo hi p =>
      obtain rfl : p = some ref := Option.mem_toList.1 parent
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact value (List.all_eq_true.1 formed.1.1.2 ref (by simp [Capture.operands, Capture.positions, Capture.parent?]))
    | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])
  | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])

/-- What a path of steps reaches is no reference [REF-1]. -/
theorem path_plain (laws : StateLaws σ) : ∀ {path : SPath} {t u : σ.Ty}, pathTy σ t path = some u →
    (path ≠ [] ∨ σ.referent t = none) → σ.referent u = none
  | [], t, u, h, how => by
    have same : t = u := Option.some.inj h
    rw [← same]
    exact how.resolve_left fun no => no rfl
  | .field f :: path, t, u, h, _ => by
    obtain ⟨⟨i, t'⟩, found, h⟩ := Option.bind_eq_some_iff.1
      (show ((σ.field t f).bind fun (_, t) => pathTy σ t path) = some u from h)
    exact path_plain laws h (.inr (laws.part_plain t t' (.inl ⟨f, i, found⟩)))
  | .payload vn f :: path, t, u, h, _ => by
    obtain ⟨⟨i, t'⟩, found, h⟩ := Option.bind_eq_some_iff.1
      (show ((σ.payloadField t vn f).bind fun (_, t) => pathTy σ t path) = some u from h)
    exact path_plain laws h (.inr (laws.part_plain t t' (.inr (.inl ⟨vn, f, i, found⟩))))
  | .index _ :: path, t, u, h, _ => by
    obtain ⟨t', found, h⟩ := Option.bind_eq_some_iff.1
      (show ((σ.element t).bind fun t => pathTy σ t path) = some u from h)
    exact path_plain laws h (.inr (laws.part_plain t t' (.inr (.inr found))))

/-- For a range formed at a known root with a parent, the parent has a
reference type unless it already has a holder. -/
def RangeParents (st : State σ) (acts : List (Act σ)) : Prop :=
  ∀ first rest name len root path ty mode lo hi ref e,
    acts = first ++ .formRange name len root path ty (.interval mode lo hi (some ref)) e :: rest →
    (st.applyAll first).holdersOf ref = [] →
    ((valueTy (st.applyAll first) ref).bind σ.referent).isSome = true

/-- For a part, the address computation reads the parent's referent type.
For a slice of a run, formation checks the two types agree. For selected entries
it checks the types of the map and of the key set. -/
theorem parent_type (laws : StateLaws σ) {st : State σ} {first rest : List (Act σ)}
    {act : Act σ} {a b : ArrivalAt σ} {v : SValuation} {ref : String}
    (ranges : RangeParents st (first ++ act :: rest)) (formed : act.formedIn (st.applyAll first) = true)
    (took : ActTaken σ (st.applyAll first) v a b act) (parent : ref ∈ act.divides)
    (none_ : (st.applyAll first).holdersOf ref = []) :
    ((valueTy (st.applyAll first) ref).bind σ.referent).isSome = true := by
  cases act with
  | formRange name len root path ty sel e =>
    cases sel with
    | interval mode lo hi p =>
      obtain rfl : p = some ref := Option.mem_toList.1 parent
      exact ranges first rest name len root path ty mode lo hi ref e rfl none_
    | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])
  | entries name len map set ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have types := formed.1.2.2
    unfold State.entriesFormed at types
    obtain ⟨tc, _, types⟩ := (Option.any_eq_true ..).1 types
    obtain ⟨ofSet, ofMap⟩ := Bool.and_eq_true_iff.1 types
    rcases List.mem_cons.1 parent with is | is
    · obtain ⟨u, found, _⟩ := (Option.any_eq_true ..).1 ofMap
      rw [is]
      exact Option.isSome_iff_exists.2 ⟨u, found⟩
    · obtain ⟨u, found, _⟩ := (Option.any_eq_true ..).1 ofSet
      rw [List.mem_singleton.1 is]
      exact Option.isSome_iff_exists.2 ⟨u, found⟩
  | refPart name r path ty =>
    obtain rfl := List.mem_singleton.1 parent
    obtain ⟨_, _, _, _, _, _, place, _⟩ := took
    obtain ⟨_, u, _, found⟩ := FormsProof.through_read_held place
    exact Option.isSome_iff_exists.2 ⟨u, found⟩
  | slice name len r mode lo hi ty e =>
    obtain rfl := List.mem_singleton.1 parent
    simp only [Act.formedIn, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at formed
    obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ formed.1.1.2
    have ok := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t mem)).1
    unfold State.sliceFormed at ok
    split at ok
    · obtain ⟨u, found, eq⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 ok).2
      have same := laws.same_ty _ _ eq
      obtain ⟨_, _, at_, _⟩ := took
      unfold valueTy
      rw [found, ← same]
      unfold sliceAt at at_
      dsimp only at at_
      split at at_
      · next target _ _ _ h _ => rw [Option.bind_some, h]; rfl
      · cases at_
    · obtain ⟨u, found, _⟩ := (Option.any_eq_true ..).1 ok
      exact Option.isSome_iff_exists.2 ⟨u, found⟩
  | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])

/-- An act that makes a reference, but a read, gives it a new name. -/
theorem makes_new {st : State σ} {act : Act σ} {name : String} (formed : act.formedIn st = true)
    (is : argumentAct act = true) (makes : act.makesReference? = some name)
    (whole : ∀ root path, act = .read name root path → path = []) :
    act.givesReference = true ∧ st.has name = false ∧
      ((∃ root, act = .read name root []) ∨ (st.perform act).has name = true) := by
  cases act with
  | read n root path =>
    cases makes
    obtain rfl := whole root path rfl
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact ⟨rfl, (fresh_parts formed.1.1).1, .inl ⟨root, rfl⟩⟩
  | form n root path ty extent =>
    cases makes
    cases extent with
    | some _ => simp [argumentAct] at is
    | none =>
      obtain ⟨one, two, three⟩ := form_names formed (.inl ⟨root, path, ty, rfl⟩)
      exact ⟨one, two, .inr three⟩
  | formRange n len root path ty sel e =>
    cases makes
    obtain ⟨one, two, three⟩ := form_names formed (.inr (.inl ⟨len, root, path, ty, sel, e, rfl⟩))
    exact ⟨one, two, .inr three⟩
  | refPart n ref path ty =>
    cases makes
    obtain ⟨one, two, three⟩ := form_names formed (.inr (.inr (.inl ⟨ref, path, ty, rfl⟩)))
    exact ⟨one, two, .inr three⟩
  | slice n len ref mode lo hi ty e =>
    cases makes
    obtain ⟨one, two, three⟩ := form_names formed (.inr (.inr (.inr (.inl ⟨len, ref, mode, lo, hi, ty, e, rfl⟩))))
    exact ⟨one, two, .inr three⟩
  | entries n len map set ty e =>
    cases makes
    obtain ⟨one, two, three⟩ := form_names formed (.inr (.inr (.inr (.inr ⟨len, map, set, ty, e, rfl⟩))))
    exact ⟨one, two, .inr three⟩
  | _ => cases makes

/-- What an act takes a part or a run of is live where it is taken. -/
theorem parent_live (laws : StateLaws σ) {st : State σ} (w : WF st) {a0 : ArrivalAt σ} {inputs : SValuation → Prop} :
    ∀ (n : Nat) {first rest : List (Act σ)} {act : Act σ} {b c : ArrivalAt σ} {there after : SValuation → Prop}
      {ref : String}, first.length < n → RangeParents st (first ++ act :: rest) →
      st.actsFormed (first ++ act :: rest) = true →
      ArgumentActs (first ++ act :: rest) →
      st.temporariesKept [] (first ++ act :: rest) = true →
      (∀ root ver r p q, Act.write root [] .consumed ver ∈ first ++ act :: rest → referentBinding r = none →
        root ≠ r → a0.place root = some p → a0.place r = some q → p.root ≠ q.root) →
      ActsTaken σ st first a0 b inputs there →
      ActsTaken σ (st.applyAll first) [act] b c there after → ref ∈ act.divides →
      ∀ u, there u → CoversUnder σ (st.applyAll first) b u → LiveReference st a0 inputs first b there u ref
  | 0, _, _, _, _, _, _, _, _, short, _, _, _, _, _, _, _, _ => absurd short (Nat.not_lt_zero _)
  | n + 1, first, rest, act, b, c, there, after, ref, short, ranges, formed, evals, kept, apart, taken, step, parent => by
    intro u holds covers
    obtain ⟨formedFirst, tail⟩ := formed_append formed
    have wf := applyAll_wf laws w formedFirst
    obtain ⟨batch, fresh, took⟩ : ∃ batch : List (String × Option Held),
        (∀ n ∈ (st.applyAll first).nodes, batch.lookup n.name = none) ∧
          ActTaken σ (st.applyAll first) (u.supply batch) b c act := FormsProof.prepare_one step u holds covers
    have valid := parent_valid parent fresh took
    have idem : (st.applyAll first).canon ((st.applyAll first).canon ref) = (st.applyAll first).canon ref :=
      wf.canon (parent_known (formed_cons tail).1 parent)
    have byHolder : (st.applyAll first).holdersOf ref ≠ [] → LiveReference st a0 inputs first b there u ref :=
      fun holders => .held _ _ _ _ _ (holder_valid_of valid idem holders) holders
    obtain ⟨now, keptThere, each⟩ := kept_split first kept
    by_cases empty : (st.applyAll first).holdersOf ref = []
    case neg => exact byHolder empty
    have typed := parent_type laws ranges (formed_cons tail).1 took parent empty
    have asked : (st.applyAll first).holdersOf ref ≠ [] ∨ (st.applyAll first).canon ref ∈ now ∨
        ∃ x ∈ runsAfter st [] first, x.1 = (st.applyAll first).canon ref := by
      simp only [State.temporariesKept, Bool.and_eq_true] at keptThere
      have divided := List.all_eq_true.1 keptThere.1.1.2 ref parent
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at divided
      unfold valueTy at typed
      rw [typed] at divided
      simp only [Bool.true_eq_false, false_or] at divided
      rcases divided with (some_ | made) | run
      · refine .inl fun none_ => ?_
        rw [none_] at some_
        cases some_
      · exact .inr (.inl made)
      · obtain ⟨x, mem, same⟩ := List.any_eq_true.1 run
        exact .inr (.inr ⟨x, mem, beq_iff_eq.1 same⟩)
    rcases asked with holders | made | ⟨x, listed, same⟩
    · exact byHolder holders
    rotate_left
    · -- a run of an own binding, with only other bindings moved since
      have evalsFirst : ArgumentActs first := fun x mem => evals x (List.mem_append_left _ mem)
      obtain ⟨_, own, q, at_, within⟩ :=
        runs_within (runs := []) laws w formedFirst evalsFirst taken (fun _ _ _ _ h => nomatch h) u holds covers x listed
      rcases runs_split listed with ⟨none_, _⟩ | ⟨before, name, len, root, path, ty, sel, e, since, rfl, moves, is⟩
      · cases none_
      obtain ⟨b', mid, taken1, taken2⟩ := FormsProof.taken_split before taken
      obtain ⟨c', mid', step', taken3⟩ := FormsProof.taken_split [.formRange name len root path ty sel e] (ys := since) taken2
      obtain ⟨formed1, tail1⟩ := formed_append formedFirst
      obtain ⟨one, formed3⟩ := formed_cons tail1
      have w2 := RootTypes.perform_wf laws (applyAll_wf laws w formed1) one
      have evalsSince : ArgumentActs since := fun x mem => evalsFirst x (by simp [mem])
      obtain ⟨gives, new, has⟩ := form_names one (.inr (.inl ⟨len, root, path, ty, sel, e, rfl⟩))
      have named : (st.applyAll (before ++ .formRange name len root path ty sel e :: since)).canon ref = name := by
        rw [← same, ← is]
        exact w2.canon has
      obtain ⟨h, content⟩ := valid.content idem
      have places := operands_place evalsFirst formedFirst taken ⟨u, holds⟩
      have placesThere := (operands_place evalsSince formed3 taken3 ⟨u, holds⟩).symm.trans places
      have spare : Spared h c' since := by
        intro moved ver p mem there_
        obtain ⟨_, _, eq, ne⟩ := moves _ mem rfl
        cases eq
        exact (within h (by rw [same]; exact content)).spared (apart moved ver x.2 p q (by simp [mem]) own ne
          (by rw [← placesThere]; exact there_) (by rw [← places]; exact at_))
      refine .made before since (.formRange name len root path ty sel e) b' c' b mid mid' there u ref h taken1 step' gives
        (by rw [named]; exact new) (by rw [named]; exact has) (fun ref' isParent u' holds' covers' => ?_) content
        (taken_sparing evalsSince formed3 (fun _ _ _ => spare) taken3)
      have shape : (before ++ .formRange name len root path ty sel e :: since) ++ act :: rest =
          before ++ .formRange name len root path ty sel e :: (since ++ act :: rest) := by simp
      rw [shape] at formed evals kept ranges apart
      refine parent_live laws w n ?_ ranges formed evals kept apart taken1 step' isParent u' holds' covers'
      simp only [List.length_append, List.length_cons] at short
      omega
    rcases each _ made with ⟨none_, _⟩ | ⟨before, act', since, name, rfl, makes, still, is⟩
    · cases none_
    obtain ⟨b', mid, taken1, taken2⟩ := FormsProof.taken_split before taken
    obtain ⟨c', mid', step', taken3⟩ := FormsProof.taken_split [act'] (ys := since) taken2
    obtain ⟨formed1, tail1⟩ := formed_append formedFirst
    obtain ⟨one, formed3⟩ := formed_cons tail1
    have w1 := applyAll_wf laws w formed1
    have w2 := RootTypes.perform_wf laws w1 one
    have evalsAct : argumentAct act' = true := evals act' (by simp)
    have evalsSince : ArgumentActs since := fun x mem => evals x (by simp [mem])
    have later : st.applyAll (before ++ act' :: since) = ((st.applyAll before).perform act').applyAll since :=
      RootTypes.applyAll_append st before (act' :: since)
    have whole : ∀ root path, act' = .read name root path → path = [] := by
      intro root path eq
      subst act'
      apply Classical.byContradiction
      intro nonempty
      obtain ⟨t, u, _, reached, value⟩ := value_read laws w1 one
      have plain := path_plain laws reached (.inl nonempty)
      unfold valueTy at value typed
      have ty := (keeps_acts laws w2 formed3).nodes.tyOf u value
      rw [← later, is] at ty
      rw [ty, Option.bind_some, plain] at typed
      cases typed
    obtain ⟨gives, new, how⟩ := makes_new one evalsAct makes whole
    by_cases has : ((st.applyAll before).perform act').has name = true
    · have named : (st.applyAll (before ++ act' :: since)).canon ref = name := by
        rw [← is]
        exact w2.canon has
      obtain ⟨h, content⟩ := valid.content idem
      refine .made before since act' b' c' b mid mid' there u ref h taken1 step' gives (by rw [named]; exact new)
        (by rw [named]; exact has) (fun ref' isParent u' holds' covers' => ?_) content (taken_unended still taken3)
      have shape : (before ++ act' :: since) ++ act :: rest = before ++ act' :: (since ++ act :: rest) := by simp
      rw [shape] at formed evals kept ranges apart
      refine parent_live laws w n ?_ ranges formed evals kept apart taken1 step' isParent u' holds' covers'
      simp only [List.length_append, List.length_cons] at short
      omega
    · -- an older value a read names
      obtain ⟨root, rfl⟩ := how.resolve_right has
      apply byHolder
      obtain ⟨_, _, nodes, _⟩ := operands_keep laws w2 formed3 evalsSince
      obtain ⟨ver, isVer, held⟩ := (read_names laws w1 one).resolve_left has
      rw [is] at held
      have held' := held.later nodes
      rw [← later] at held'
      have rootVer : (st.applyAll (before ++ .read name root [] :: since)).rootVer root = some ver := by
        rw [later, unended_rootVer laws root w2 formed3 evalsSince still,
          (perform_quiet laws w1 _ one rfl).1.rootVer root]
        exact isVer
      have holder := heldBy_holder wf.wellFormed held' (StateProof.mem_of_lookup _ rootVer)
      intro none_
      rw [none_] at holder
      cases holder

end Kernel.DescribeProof.PassedLive
