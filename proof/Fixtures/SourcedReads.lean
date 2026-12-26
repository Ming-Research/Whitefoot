import Whitefoot.CoverCheck
import Whitefoot.StateStatements

/-!
# Deciding where a read's reference points

The premises part L8's statements take of a read in a frame, each decided by a
`Bool` function that is true only where the premise holds: the read is
available (`ReadUse.available`), the reference it reads through holds what the
state records of it (`FrameSources`), and the stores hold the named constants
as the setting folds them (`ConstantsInStore`). `lake exe runs` decides them at
the invariants a run passes, and the probes of the state at hand-built frames.
-/

namespace SourcedReads

open Kernel

variable {σ : StateSetting}

/-- `underBinders` over the finitely many tuples of its ranges. -/
def under (τ : RelSetting) (P : RelFrame τ → Bool) : RelFrame τ → List Binder → Bool
  | f, [] => P f
  | f, b :: bs =>
    match evalInt τ f b.lo, evalInt τ f b.hi with
    | some lo, some hi =>
      (List.range (hi - lo).toNat).all fun i => under τ P (f.bind b.var (lo + Int.ofNat i)) bs
    | _, _ => true

theorem under_sound {τ : RelSetting} {P : RelFrame τ → Bool} {Q : RelFrame τ → Prop}
    (h : ∀ f, P f = true → Q f) :
    ∀ (bs : List Binder) (f : RelFrame τ), under τ P f bs = true → underBinders τ Q f bs
  | [], f, hp => h f hp
  | b :: bs, f, hp => by
    intro lo hi h1 h2 z h3 h4
    simp only [under, h1, h2, List.all_eq_true, List.mem_range] at hp
    have hz := hp (z - lo).toNat (by omega)
    have he : lo + Int.ofNat (z - lo).toNat = z := by
      have : Int.ofNat (z - lo).toNat = z - lo := Int.toNat_of_nonneg (by omega)
      omega
    rw [he] at hz
    exact under_sound h bs _ hz

/-- What a held value must be to be read through. -/
def heldRead (σ : StateSetting) (s : Store) (w : Owned) (ty : σ.Ty) : Held → Bool
  | .ref _ _ => typedHeld σ (.owned w) ty
  | .range b es _ => decide es.Nodup && es.all (fun p => b.covers p) &&
      (σ.element ty).any (fun el => es.all fun p => (ownedAt s p).any fun w => typedHeld σ (.owned w) el) &&
      inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false)
  | _ => false

/-- Whether a read is available in a frame. -/
def available (σ : StateSetting) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Bool :=
  match u.selection with
  | none => readHolds σ.toRelSetting f (.name u.root) &&
      (match f.lookup u.root with
       | some e => (σ.referent e.ty).isSome || (match e.held with | .owned _ => true | _ => false)
       | none => true)
  | some atEntry =>
    let s := if atEntry then f.entry else f.now
    match f.lookup u.root with
    | none => false
    | some e =>
      match σ.referent e.ty, captureContents s e.held with
      | some ty, some w =>
        σ.refValid f.history e.root && heldRead σ s w ty e.held &&
        under σ.toRelSetting (fun env =>
          let path := u.term.observation fun t =>
            ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing
          (observePath σ (fun _ => none) path [] ty (some w)
            (match e.held with | .range .. => true | _ => false)).all
              (fun p => p.support || p.typed)) f u.scope
      | _, _ => false

theorem available_sound {f : RelFrame σ.toRelSetting} {u : ReadUse} (h : available σ f u = true) :
    u.available σ f := by
  unfold available at h
  unfold ReadUse.available
  cases hs : u.selection with
  | none =>
    simp only [hs, Bool.and_eq_true] at h
    refine ⟨h.1, fun e he hr => ?_⟩
    have h2 := h.2
    simp only [he, hr, Option.isSome_none, Bool.false_or] at h2
    cases hh : e.held with
    | owned w => exact ⟨w, rfl⟩
    | _ => simp [hh] at h2
  | some atEntry =>
    simp only [hs] at h
    cases he : f.lookup u.root with
    | none => simp [he] at h
    | some e =>
      cases hr : σ.referent e.ty with
      | none => simp [he, hr] at h
      | some ty =>
        cases hc : captureContents (if atEntry = true then f.entry else f.now) e.held with
        | none => simp [he, hr, hc] at h
        | some w =>
          simp only [he, hr, hc, Bool.and_eq_true] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          refine ⟨e, ty, w, rfl, h1, hr, hc, ?_, under_sound (fun _ hf => hf) _ _ h3⟩
          cases hh : e.held with
          | ref q k => simpa [hh, heldRead] using h2
          | range b es k =>
            simp only [hh, heldRead, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h2
            obtain ⟨⟨⟨a1, a2⟩, el, a3, a4⟩, a5⟩ := h2
            exact ⟨a1, a2, ⟨el, a3, a4⟩, a5⟩
          | _ => simp [hh, heldRead] at h2

/-- The version a read's reference has in a state, where the state records what
that version refers to and in which of the two stores it is read. -/
def recorded (st : State σ) (u : ReadUse) : Option (Bool × String) :=
  match u.selection, (st.names.lookup u.root).bind st.rootVer with
  | some atEntry, some ver => if st.readsTarget ver then some (atEntry, ver) else none
  | _, _ => none

/-- Whether the reference a read goes through holds in a frame what the one
target the state selects for it names. -/
def sourced (σ : StateSetting) (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Bool :=
  match recorded st u with
  | none => true
  | some (atEntry, ver) =>
    match f.lookup u.root with
    | none => false
    | some e =>
      match σ.referent e.ty, (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) with
      | some ty, [t] => targetAt σ st v (if atEntry then f.entry else f.now) t e.held ty
      | _, _ => false

theorem sourced_sound {st : State σ} {v : SValuation} {f : RelFrame σ.toRelSetting} {u : ReadUse}
    (h : sourced σ st v f u = true) (atEntry : Bool) (hs : u.selection = some atEntry) (r ver : String)
    (hn : st.names.lookup u.root = some r) (hv : st.rootVer r = some ver) (ht : st.readsTarget ver = true) :
    ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
      SelectedSource σ st v (if atEntry then f.entry else f.now) ver e.held ty := by
  have hrec : recorded st u = some (atEntry, ver) := by
    simp [recorded, hs, hn, hv, ht]
  simp only [sourced, hrec] at h
  split at h
  · cases h
  · next e he =>
    split at h
    · next ty t hr hf => exact ⟨e, ty, he, hr, t, hf, h⟩
    · cases h

/-- Whether each formal's referent has a place. -/
def formalsPlaced (st : State σ) (v : SValuation) : Bool :=
  st.roots.all fun r => !(st.formal? r.1).isSome || (v.place r.1).isSome

/-- The reads of a list with no source in a frame: one not available there, or
one whose reference does not hold what the state records. -/
def unsourced (σ : StateSetting) (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting)
    (us : List ReadUse) : List ReadUse :=
  us.filter fun u => !(available σ f u && sourced σ st v f u)

theorem frameSources_of_unsourced {st : State σ} {v : SValuation} {f : RelFrame σ.toRelSetting}
    {us : List ReadUse} (hp : formalsPlaced st v = true) (h : (unsourced σ st v f us).isEmpty = true) :
    FrameSources σ st v f us := by
  refine ⟨fun r hr hf => ?_, fun u hu => ?_⟩
  · have := List.all_eq_true.1 hp r hr
    simpa [hf] using this
  · have hnone : (available σ f u && sourced σ st v f u) = true := by
      cases hb : (available σ f u && sourced σ st v f u) with
      | true => rfl
      | false =>
        have hm : u ∈ unsourced σ st v f us := by
          simp only [unsourced, List.mem_filter]
          exact ⟨hu, by rw [hb]; rfl⟩
        rw [List.isEmpty_iff.1 h] at hm
        cases hm
    rw [Bool.and_eq_true] at hnone
    exact ⟨available_sound hnone.1, sourced_sound hnone.2⟩

/-- Whether the stores hold each named constant as the setting folds it. A
constant with no root in either store is held by neither. -/
def constantsFold (τ : RelSetting) (entry now : Store) : Bool :=
  (entry.roots ++ now.roots).all fun (r, _) =>
    match r with
    | .constant x =>
      match τ.constant x with
      | none => true
      | some (_, k) =>
        sameHeld (entry.get? ⟨r, []⟩) (now.get? ⟨r, []⟩) &&
          (match k, now.get? ⟨r, []⟩ with
           | some z, some h => (match h with | .owned (.int _ _ z') => z == z' | _ => false)
           | _, _ => true)
    | _ => true

theorem root?_none {s : Store} {r : Root} (h : ∀ p ∈ s.roots, p.1 ≠ r) : s.root? r = none := by
  unfold Store.root?
  rw [List.find?_eq_none.2 fun p hp => by simpa using h p hp]
  rfl

theorem constantsFold_sound {τ : RelSetting} {f : RelFrame τ} (h : constantsFold τ f.entry f.now = true) :
    ConstantsInStore τ f := by
  intro x ty k hc
  by_cases hm : ∃ p ∈ f.entry.roots ++ f.now.roots, p.1 = .constant x
  · obtain ⟨⟨r, held⟩, hp, hr⟩ := hm
    have hr' : r = .constant x := hr
    subst hr'
    have hq := List.all_eq_true.1 h _ hp
    simp only [hc, Bool.and_eq_true] at hq
    refine ⟨sameHeld_eq hq.1, fun z h' hk hg => ?_⟩
    have h2 := hq.2
    simp only [hk, hg] at h2
    split at h2
    · next b s z' => exact ⟨b, s, by rw [eq_of_beq h2]⟩
    · cases h2
  · have hn : ∀ p ∈ f.entry.roots ++ f.now.roots, p.1 ≠ .constant x := fun p hp he => hm ⟨p, hp, he⟩
    have h1 : f.entry.get? ⟨.constant x, []⟩ = none :=
      root?_none (s := f.entry) fun p hp => hn p (List.mem_append_left _ hp)
    have h2 : f.now.get? ⟨.constant x, []⟩ = none :=
      root?_none (s := f.now) fun p hp => hn p (List.mem_append_right _ hp)
    exact ⟨by rw [h1, h2], fun z h' _ hg => by rw [h2] at hg; cases hg⟩

end SourcedReads
