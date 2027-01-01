module

import all Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.StateProof.Entry
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.DescribeStatements.Common

/-!
# What an entry's clauses read is there (part L8)

A function's entry state adds its requirements and the type invariants its
parameters carry. Each read of such a clause begins at a parameter or at a
named constant, and one through a reference at a reference parameter
(`entry_rooted`). The caller gave each parameter a value of its type and each
reference parameter a valid reference to one (`EntryMeets`), and each named
constant holds its value (`constants_stand`). So the reads are available
(`entry_available`), which is the field `ReadsThere.entry` (`reads_at_entry`).

A passed range also has to have no more elements than a `u64` counts
(`RangesCounted`), since the state names its length.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open StateProof ClauseRoots RelSubst ReadMapProof

variable {σ : StateSetting}

/-! ## Where the clauses' reads begin -/

/-- A name an entry clause reads: a parameter, or a named constant. -/
def EntryName (σ : StateSetting) (sig : EntrySig σ) (x : String) : Prop :=
  (∃ ty r, (x, ty, r) ∈ sig.params) ∨ (σ.constant x).isSome = true

/-- A name an entry clause reads through: a reference parameter. -/
def EntryReference (σ : StateSetting) (sig : EntrySig σ) (x : String) : Prop :=
  ∃ ty, (x, ty, true) ∈ sig.params

private theorem requirement_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {sig : EntrySig σ}
    (hf : sig.formed = true) {s : Stated}
    (h : statedFailure σ.toRelSetting { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) }
      .requirement s = none) : StatedRooted (EntryName σ sig) (EntryReference σ sig) s := by
  refine rooted_of_formed laws (fun x ty hx => ?_) h
  have const : (∃ c, σ.constant x = some (ty, c)) →
      EntryName σ sig x ∧ ((σ.referent ty).isSome = true → EntryReference σ sig x) := by
    rintro ⟨c, hc⟩
    refine ⟨Or.inr (by rw [hc]; rfl), fun href => ?_⟩
    rw [plain x ty c hc] at href
    cases href
  rcases rootTy_source hx with hx | hx
  · obtain ⟨kd, hk, hq⟩ := List.mem_flatMap.1 hx
    have hk' : kd = .parameter ∨ kd = .constant ∨ kd = .definition := by
      simpa [PlaceKind.row] using hk
    rcases hk' with rfl | rfl | rfl
    · have hq' : (x, ty) ∈ sig.params.map fun (x, ty, _) => (x, ty) := hq
      obtain ⟨⟨y, t, r⟩, hp, he⟩ := List.mem_map.1 hq'
      cases he
      refine ⟨Or.inl ⟨ty, r, hp⟩, fun href => ⟨ty, ?_⟩⟩
      have hr := ((params_apart hf).2.2 _ hp).2
      simp only at hr
      rw [href] at hr
      rw [hr]
      exact hp
    · exact const (rootTy_source.constant_of_ofKind hq)
    · simp [PlaceCtx.ofKind] at hq
  · exact const hx

/-- Each read of a clause a type carries begins at its binder or at a named
constant, and each through a reference at a binder of a reference's type. -/
theorem carried_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {s : Stated} {binder : String} {bt : σ.Ty}
    {ctx : PlaceCtx σ.toRelSetting}
    (h : statedFailure σ.toRelSetting { ctx with binder := some (binder, bt) } .typeInvariant s = none) :
    StatedRooted (fun y => y = binder ∨ (σ.constant y).isSome = true)
      (fun y => y = binder ∧ (σ.referent bt).isSome = true) s := by
  refine rooted_of_formed laws (fun y t hy => ?_) h
  rcases rootTy_source hy with hy | ⟨c, hc⟩
  · have hq : (y, t) = (binder, bt) := by simpa [PlaceKind.row, PlaceCtx.ofKind] using hy
    cases hq
    exact ⟨Or.inl rfl, fun href => ⟨rfl, href⟩⟩
  · refine ⟨Or.inr (by rw [hc]; rfl), fun href => ?_⟩
    rw [plain y t c hc] at href
    cases href

private theorem invariant_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {sig : EntrySig σ}
    (hf : sig.formed = true) {s : Stated} {binder x : String} {ty bt : σ.Ty} {r : Bool}
    (hp : (x, ty, r) ∈ sig.params) (carried : (if r then σ.referent ty else some ty) = some bt)
    {ctx : PlaceCtx σ.toRelSetting}
    (h : statedFailure σ.toRelSetting { ctx with binder := some (binder, bt) } .typeInvariant s = none) :
    StatedRooted (EntryName σ sig) (EntryReference σ sig)
      (s.substMany [(binder, if r then Term.deref (.name x) else .name x)]) := by
  have formed := carried_rooted laws plain h
  refine rooted_subst (fun y => ?_) s formed
  by_cases hy : y = binder
  · subst hy
    have hi : img [(y, if r then Term.deref (.name x) else .name x)] y =
        if r then Term.deref (.name x) else .name x := img_some (by simp [List.lookup])
    rw [hi]
    have named : EntryName σ sig x := Or.inl ⟨ty, r, hp⟩
    cases r with
    | true =>
      refine ⟨fun _ => ⟨fun z hz => ?_, Or.inr named⟩, fun _ z hz => by cases hz⟩
      cases hz
      exact ⟨by simp, ty, hp⟩
    | false =>
      refine ⟨fun _ => Or.inr named, fun hd => ?_⟩
      have hr := ((params_apart hf).2.2 _ hp).2
      have hb : ty = bt := by simpa using carried
      simp only at hr
      rw [hb, hd.2] at hr
      cases hr
  · have hi : img [(binder, if r then Term.deref (.name x) else .name x)] y = .name y := by
      refine img_none ?_
      have hb : (y == binder) = false := by simpa using hy
      simp [List.lookup, hb]
    rw [hi]
    exact ⟨fun ha => Or.inr (Or.inr (ha.resolve_left hy)), fun hd => absurd hd.1 hy⟩

/-- Each read of a clause the entry state adds begins at a parameter or a named
constant, and each through a reference at a reference parameter. -/
theorem entry_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {sig : EntrySig σ}
    (formed : sig.formed = true) :
    ∀ s ∈ entryClauses σ sig, StatedRooted (EntryName σ sig) (EntryReference σ sig) s := by
  have hf := formed
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, -⟩, hD⟩, -⟩, -⟩, -⟩, -⟩ := hf
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact requirement_rooted laws plain formed (Option.isNone_iff_eq_none.1 (hA s hs))
  · unfold entryInvariants at hs
    obtain ⟨⟨x, c, k⟩, hm, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
    have hk' : k = .requirement := beq_iff_eq.1 hk
    subst hk'
    have hc := hB (x, c, .requirement) hm
    simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at hc
    obtain ⟨⟨y, ty, r⟩, hy, hyx⟩ := hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hyx
    obtain ⟨hyx, hform⟩ := hyx
    rw [hyx] at hy
    have hnd : (sig.params.map (·.1)).Nodup := by
      have h' := hD
      try simp only [decide_eq_true_eq] at h'
      exact (List.nodup_append.1 h').1
    dsimp only
    rw [any_ref_eq sig.params x ty r hnd hy _ (fun _ _ _ => rfl)]
    have hform' : (if r then σ.referent ty else some ty).any (fun bt => carriedFormed σ
        { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } bt c) = true := hform
    cases hb : (if r then σ.referent ty else some ty) with
    | none =>
      rw [hb] at hform'
      cases hform'
    | some bt =>
      rw [hb] at hform'
      have hform'' : carriedFormed σ
          { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } bt c = true := hform'
      exact invariant_rooted laws plain formed hy hb (Option.isNone_iff_eq_none.1 hform'')

/-! ## A read of a root itself -/

theorem holds_root {f : RelFrame σ.toRelSetting} {x : String} (bound : f.bound = [])
    (here : (∃ e, f.lookup x = some e) ∨
      ∃ ty k, σ.constant x = some (ty, k) ∧ (f.now.get? ⟨.constant x, []⟩).isSome = true) :
    readHolds σ.toRelSetting f (.name x) = true := by
  cases hl : f.lookup x with
  | some e => simp [readHolds, readAt, bound, hl]
  | none =>
    rcases here with ⟨e, he⟩ | ⟨ty, k, hc, hs⟩
    · rw [hl] at he
      cases he
    · simp [readHolds, readAt, constRead, bound, hl, hc, hs]

/-! ## The reads of an entry's clauses -/

/-- A length below 2^64 is a value of its type. -/
theorem count_held (counts : ∀ z : Int, inRange 64 false z = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true) (laws : StateLaws σ) {n : Nat} (h : n < 2 ^ 64) :
    inTypeRange σ (.owned (.int 64 false (Int.ofNat n))) (σ.int 64 false) = true := by
  refine inTypeRange_of_typed laws (counts _ ?_)
  have hn : (0 : Int) ≤ (n : Int) ∧ (n : Int) < (2 : Int) ^ 64 := by omega
  simp only [inRange, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  exact hn

/-- A read through a valid reference that holds what a capture of its
referent's type gives is available. -/
theorem available_captured (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {f : RelFrame σ.toRelSetting} {u : ReadUse} {atEntry : Bool} (sel : u.selection = some atEntry)
    {e : RootEntry σ.toRelSetting} (root : f.lookup u.root = some e) (valid : σ.refValid f.history e.root = true)
    {rty : σ.Ty} (referent : σ.referent e.ty = some rty) {mode : Option RangeMode} {q : Place}
    (cap : captureTyped σ rty mode (if atEntry then f.entry else f.now) q e.held = true)
    (counted : e.held.counted) : u.available σ f := by
  cases held : e.held with
  | owned _ =>
    rw [held] at cap
    cases cap
  | ref p' ks =>
    rw [held] at cap
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at cap
    obtain ⟨⟨-, at_⟩, w, hw, ht⟩ := cap
    rw [beq_iff_eq.1 at_] at hw
    exact available_place laws sel root valid referent held hw (typed_of_typedHeld ht)
  | range b es ks =>
    rw [held] at cap counted
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at cap
    obtain ⟨⟨⟨-, apart⟩, -⟩, el, hel, each⟩ := cap
    refine available_range laws sel root valid referent held (placesApart_nodup apart) (fun p hp => (each p hp).1)
      ⟨el, hel, fun p hp => (each p hp).2⟩ (count_held counts laws counted)

/-- What a caller gives of each parameter, the first part of `EntryMeets`: a
value of its type, and of a reference parameter a valid reference to what its
referent's type says. -/
def ParametersGiven (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  ∀ x ty isRef, (x, ty, isRef) ∈ sig.params → ∃ p h, a.place x = some p ∧ a.store.get? p = some h ∧
    typedHeld σ h ty = true ∧
    (isRef = false → ∃ w, h = .owned w) ∧
    (isRef = true → σ.refValid a.history p.root = true ∧
      ∃ q rty, a.place (referentName x) = some q ∧ σ.referent ty = some rty ∧
        captureTyped σ rty (sig.ranges.lookup x) a.entry q h = true)

/-- What an entry's clauses read is available in the entry frame. -/
theorem entry_available (laws : StateLaws σ)
    (constants : ∀ (x : String) (ty : σ.Ty) (k : Option Int) , σ.constant x = some (ty, k) → σ.referent ty = none)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {sig : EntrySig σ} {a : ArrivalAt σ}
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (counted : ∀ p h, a.store.get? p = some h → h.counted) (formed : sig.formed = true)
    (same : a.entry = a.store) (given : ParametersGiven σ sig a) :
    ∀ u ∈ entryUses σ sig, u.available σ (entryFrame σ sig a) := by
  intro u hu
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨named, through⟩ := stated_uses (entry_rooted laws constants formed s hs) u hu
  cases sel : u.selection with
  | none =>
    unfold ReadUse.available
    rw [sel]
    refine ⟨holds_root rfl ?_, fun e he plain => ?_⟩
    rotate_left
    · -- What the frame binds is a parameter, which is a value where it is no
      -- reference parameter.
      unfold RelFrame.lookup at he
      obtain ⟨⟨y, ty, r⟩, hq, -, p, hp, hh, -, hty⟩ := entryFrame_name (List.mem_of_find?_eq_some he)
      have hp : a.place y = some p := hp
      have hty : e.ty = ty := hty
      have hr : (σ.referent ty).isSome = r := ((params_apart formed).2.2 _ hq).2
      rw [hty] at plain
      have own : r = false := by rw [← hr, plain]; rfl
      obtain ⟨p', h, hp', hh', -, owned, -⟩ := given _ _ _ hq
      cases hp.symm.trans hp'
      cases hh.symm.trans hh'
      exact owned own
    rcases named with ⟨ty, r, hp⟩ | hc
    · obtain ⟨p, h, hpl, hh, -⟩ := given _ _ _ hp
      exact Or.inl ⟨_, entryFrame_lookup formed hp hpl hh⟩
    · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hc
      exact Or.inr ⟨ty, k, hk, stand _ hc⟩
  | some atEntry =>
    obtain ⟨ty, hp⟩ := through (by rw [sel]; rfl)
    obtain ⟨p, h, hpl, hh, -, -, ref⟩ := given _ _ _ hp
    obtain ⟨valid, q, rty, -, hrty, cap⟩ := ref rfl
    have root := entryFrame_lookup formed hp hpl hh
    have stores : (if atEntry then (entryFrame σ sig a).entry else (entryFrame σ sig a).now) = a.entry := by
      cases atEntry
      · exact same.symm
      · rfl
    exact available_captured laws counts sel root valid hrty (by rw [stores]; exact cap) (counted _ _ hh)

/-! ## Named constants -/

/-- Every machine an execution reaches holds each value the code binds a named
constant to. -/
theorem constants_stand {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) {x : String} {w : Owned} (h : (x, w) ∈ Code.consts (P := P) c) :
    m.store.get? ⟨.constant x, []⟩ = some (.owned w) :=
  ((reaches_keeps_constants reach).1 x).trans (Machine.start_root?_of_mem h)

/-- A machine an execution lists is reached from its start. -/
theorem reaches_of_mem {C P : Type} [Code C P] {c : C} {env : Env} {ms : List (Machine P)}
    (ex : Execution c env ms) {m : Machine P} (h : m ∈ ms) : Reaches c env (Machine.start c) m := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 h)
  exact ReadyArrivalsProof.execution_reaches ex i m hi

/-- The field `ReadsThere.entry` of an execution whose ranges are counted. -/
theorem reads_at_entry_prefix {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ex : Execution (R.started src start received) env (m :: prior))
    (counted : ∀ n ∈ m :: prior, ∀ p h, n.store.get? p = some h → h.counted)
    {act : ActId} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (here : R.AtMachine src (m :: prior) act a) (formed : sig.formed = true) (same : a.entry = a.store)
    (meets : EntryMeets (R.setting src) sig a) :
    ∀ u ∈ entryUses (R.setting src) sig, u.available (R.setting src) (entryFrame (R.setting src) sig a) := by
  obtain ⟨n, hn, store, -, -⟩ := here
  have reach := reaches_of_mem ex hn
  refine entry_available laws (fun x ty k h => (reads.constants x ty k h).1) reads.counts (fun x hx => ?_)
    (fun p h hp => counted n hn p h (by rw [← store]; exact hp)) formed same meets.1
  obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨w, hw, -⟩ := (reads.constants x ty k hk).2
  rw [store, constants_stand reach hw]
  rfl

/-- The field `ReadsThere.entry` of an execution whose ranges are counted. -/
theorem reads_at_entry {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ex : Execution (R.started src start received) env (m :: prior))
    (counted : RangesCounted (P := SourcePt) (R.started src start received) env)
    {act : ActId} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (here : R.AtMachine src (m :: prior) act a) (formed : sig.formed = true) (same : a.entry = a.store)
    (meets : EntryMeets (R.setting src) sig a) :
    ∀ u ∈ entryUses (R.setting src) sig, u.available (R.setting src) (entryFrame (R.setting src) sig a) :=
  reads_at_entry_prefix reads laws ex (fun n hn => counted n (reaches_of_mem ex hn)) here formed same meets

end ClauseReads
end Kernel
