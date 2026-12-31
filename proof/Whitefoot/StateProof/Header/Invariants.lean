module

public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Invariant
public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.ValuesFor

/-!
# A loop's invariants at its header: `HeaderInvariantsCovered` (#1746)

A sound derivation derives each invariant in the batch of the input the loop
is entered from, and the header's state reads what that batch read: so each
invariant holds in the header's point frame, and publishing it over the
header's values keeps the arrival covered [STATE-5].

- `stated_name_read` pairs a name a clause reads with a read of a root it
  makes, which is what `DerivesSound` asks to hold a value.
- `Batch` says what an arrival's input gives: its batch's state covers the
  arrival, derives every obligation of the invariants, its reads of roots
  hold values, and its references point where that state records
  (`inputBatch`).
- `SameReads` says that a state gives each name the invariants read the root,
  and each root the type, that the entering state gives it, and the counted
  binder what the store holds at the binder's place. Each batch's state
  (`inputBatch`) and the header's (`headerValues_same`) do, so the point
  frames of the two read each name alike (`meets`). A name whose root the
  entering state does not have is a constant in both: the base batch read it.
- The two frames give the counted binder one content at two places, `b + 1`'s
  or the lower endpoint's and the binder's own. No clause tells them apart,
  because the content is an integer, which selects no referent (`Meets`).
  `reroot` gives the batch's frame the header's places where a content is
  owned. The batch's state describes it too, since `Models` does not read
  them, and no read changes (`readAt_alike`), so the references keep their
  sources (`frameSources_reroot`).
- `invariants_hold` is the step from the batch to the header's frame, and
  `headerInvariantsCovered` publishes the invariants through `valuesFor`.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderInvariants

open Growing Extend HeaderBinder
open Iterations (formal?_known)

/-! ## The names a clause reads and its reads of roots -/

theorem rootName_cases {t : Term} {y : String} (h : t.rootName? = some y) :
    t = .name y ∨ t = .entry (.name y) ∨ t = .deref (.name y) ∨ t = .deref (.entry (.name y)) := by
  unfold Term.rootName? at h
  split at h
  · rw [Option.some.inj h]
    exact Or.inl rfl
  · rw [Option.some.inj h]
    exact Or.inr (Or.inl rfl)
  · rw [Option.some.inj h]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [Option.some.inj h]
    exact Or.inr (Or.inr (Or.inr rfl))
  · cases h

theorem rootName_root {t : Term} {y : String} (h : t.rootName? = some y) : t.root? = some y := by
  rcases rootName_cases h with rfl | rfl | rfl | rfl <;> rfl

theorem rootName_occ {t : Term} {y : String} (h : t.rootName? = some y) : ∀ z ∈ Frames.occ t, z = y := by
  intro z hz
  rcases rootName_cases h with rfl | rfl | rfl | rfl <;> exact List.mem_singleton.1 hz

theorem term_name_read {t : Term} {y : String} (h : y ∈ Frames.occ t) : ∃ r ∈ t.reads, r.rootName? = some y := by
  obtain ⟨r, hr, hy⟩ := Frames.occ_root t false y h
  refine ⟨r, hr, ?_⟩
  rcases hy with hy | hy <;> rw [hy] <;> rfl

theorem root_occ : ∀ {t : Term} {y : String}, t.root? = some y → y ∈ Frames.occ t
  | .name _, _, h => List.mem_singleton.2 (Option.some.inj h).symm
  | .entry t, _, h => root_occ (t := t) h
  | .field t _, _, h => root_occ (t := t) h
  | .payload t _ _, _, h => root_occ (t := t) h
  | .deref t, _, h => root_occ (t := t) h
  | .index t _, _, h => List.mem_append_left _ (root_occ (t := t) h)
  | .measure t _, _, h => root_occ (t := t) h
  | .lit .., _, h => by simp [Term.root?] at h
  | .flt .., _, h => by simp [Term.root?] at h
  | .row .., _, h => by simp [Term.root?] at h
  | .add .., _, h => by simp [Term.root?] at h
  | .sub .., _, h => by simp [Term.root?] at h
  | .mul .., _, h => by simp [Term.root?] at h

/-- A name a read of a term is rooted at is one the term holds. -/
theorem read_occ {t r : Term} {y : String} (hr : r ∈ t.reads) (hy : r.root? = some y) : y ∈ Frames.occ t :=
  occ_normAt t false y (occ_formedReads (t.normAt false) r hr y (root_occ hy))

theorem term_names_read {t : Term} {y : String} (h : y ∈ t.names) : ∃ r ∈ t.reads, r.rootName? = some y := by
  obtain ⟨r, hr, hy⟩ := Frames.mem_names_iff.1 h
  exact term_name_read (read_occ hr hy)

theorem term_read_name {t r : Term} {y : String} (hr : r ∈ t.reads) (hy : r.rootName? = some y) : y ∈ t.names :=
  Frames.mem_names_iff.2 ⟨r, hr, rootName_root hy⟩

/-- Each read of a relation is one of a term all of whose reads it makes. -/
theorem rel_read_term : ∀ (r : Rel) (s : Term), s ∈ r.reads → ∃ t : Term, s ∈ t.reads ∧ ∀ u ∈ t.reads, u ∈ r.reads
  | .truth1 _ a, s, hs => rel_read_term a s hs
  | .truth2 _ a b, s, hs => by
    simp only [Rel.reads, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · obtain ⟨t, h1, h2⟩ := rel_read_term a s hs
      exact ⟨t, h1, fun u hu => Or.inl (h2 u hu)⟩
    · obtain ⟨t, h1, h2⟩ := rel_read_term b s hs
      exact ⟨t, h1, fun u hu => Or.inr (h2 u hu)⟩
  | .cmp _ a b, s, hs => by
    simp only [Rel.reads, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact ⟨a, hs, fun _ hu => Or.inl hu⟩
    · exact ⟨b, hs, fun _ hu => Or.inr hu⟩
  | .paired a b, s, hs => by
    simp only [Rel.reads, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact ⟨a, hs, fun _ hu => Or.inl hu⟩
    · exact ⟨b, hs, fun _ hu => Or.inr hu⟩
  | .defined _ a b, s, hs => by
    simp only [Rel.reads, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact ⟨a, hs, fun _ hu => Or.inl hu⟩
    · exact ⟨b, hs, fun _ hu => Or.inr hu⟩
  | .isV t _ _, _, hs => ⟨t, hs, fun _ hu => hu⟩
  | .unchanged t, s, hs => by
    simp only [Rel.reads, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact ⟨t, hs, fun _ hu => Or.inl hu⟩
    · exact ⟨.entry t, hs, fun _ hu => Or.inr hu⟩
  | .bare t, _, hs => ⟨t, hs, fun _ hu => hu⟩

theorem rel_names_read {r : Rel} {y : String} (h : y ∈ r.names) : ∃ t ∈ r.reads, t.rootName? = some y := by
  simp only [Rel.names, List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨s, hs, hy⟩ := h
  obtain ⟨t, h1, h2⟩ := rel_read_term r s hs
  obtain ⟨u, hu, h3⟩ := term_name_read (read_occ h1 hy)
  exact ⟨u, h2 u hu, h3⟩

theorem rel_read_name {r : Rel} {t : Term} {y : String} (ht : t ∈ r.reads) (hy : t.rootName? = some y) :
    y ∈ r.names := by
  simp only [Rel.names, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨t, ht, rootName_root hy⟩

theorem mem_rootReadsOf {bound : List String} {ts : List Term} {t : Term} :
    t ∈ rootReadsOf bound ts ↔ t ∈ ts ∧ ∃ y, t.rootName? = some y ∧ y ∉ bound := by
  unfold rootReadsOf
  rw [List.mem_filter]
  cases t.rootName? <;> simp

/-- A read of a root no binder of a clause binds is among its reads of
roots. -/
theorem scopedRoots_of_free {leaf : List Term} {t : Term} {y : String} (ht : t.rootName? = some y) :
    ∀ (bs : List Binder) (bound : List String), y ∉ bound → y ∉ bs.map (·.var) →
      (t ∈ leaf ∨ ∃ b ∈ bs, t ∈ b.lo.reads ++ b.hi.reads) → t ∈ scopedRoots bound leaf bs
  | [], bound, hb, _, h => by
    rcases h with h | ⟨b, hb', _⟩
    · exact mem_rootReadsOf.2 ⟨h, y, ht, hb⟩
    · cases hb'
  | b :: bs, bound, hb, hv, h => by
    rw [List.map_cons, List.mem_cons, not_or] at hv
    show t ∈ rootReadsOf bound (b.lo.reads ++ b.hi.reads) ++ scopedRoots (b.var :: bound) leaf bs
    have hb2 : y ∉ b.var :: bound := fun hm => (List.mem_cons.1 hm).elim hv.1 hb
    rcases h with h | ⟨c, hc, h⟩
    · exact List.mem_append_right _ (scopedRoots_of_free ht bs _ hb2 hv.2 (Or.inl h))
    · rcases List.mem_cons.1 hc with hc | hc
      · rw [hc] at h
        exact List.mem_append_left _ (mem_rootReadsOf.2 ⟨h, y, ht, hb⟩)
      · exact List.mem_append_right _ (scopedRoots_of_free ht bs _ hb2 hv.2 (Or.inr ⟨c, hc, h⟩))

/-- A clause reads each of its names at a root. -/
theorem stated_name_read {s : Stated} {y : String} (h : y ∈ s.names) : ∃ t ∈ s.rootReads, t.rootName? = some y := by
  cases s with
  | rel r =>
    obtain ⟨t, ht, hy⟩ := rel_names_read h
    exact ⟨t, mem_rootReadsOf.2 ⟨ht, y, hy, List.not_mem_nil⟩, hy⟩
  | range c =>
    have h' := List.mem_filter.1 h
    have hv : y ∉ c.binders.map (·.var) := by
      intro hm
      have h2 : (!(c.binders.map (·.var)).contains y) = true := h'.2
      rw [List.contains_iff_mem.2 hm] at h2
      cases h2
    have done : ∀ t : Term, t.rootName? = some y →
        (t ∈ c.guards.flatMap Rel.reads ++ c.concl.flatMap Rel.reads ∨
          ∃ b ∈ c.binders, t ∈ b.lo.reads ++ b.hi.reads) →
        ∃ t ∈ Stated.rootReads (.range c), t.rootName? = some y := fun t hy ht =>
      ⟨t, scopedRoots_of_free hy c.binders [] List.not_mem_nil hv ht, hy⟩
    rcases List.mem_append.1 (List.mem_eraseDups.1 h'.1) with h1 | h1
    · rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 h1
        rcases List.mem_append.1 h1 with h1 | h1
        · obtain ⟨t, ht, hy⟩ := term_names_read h1
          exact done t hy (Or.inr ⟨b, hb, List.mem_append_left _ ht⟩)
        · obtain ⟨t, ht, hy⟩ := term_names_read h1
          exact done t hy (Or.inr ⟨b, hb, List.mem_append_right _ ht⟩)
      · obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 h1
        obtain ⟨t, ht, hy⟩ := rel_names_read h1
        exact done t hy (Or.inl (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, ht⟩)))
    · obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 h1
      obtain ⟨t, ht, hy⟩ := rel_names_read h1
      exact done t hy (Or.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, ht⟩)))

/-! ## Two frames that read a name alike -/

section Frames

variable {τ : RelSetting}

theorem lookup_name {f : RelFrame τ} {y : String} {e : RootEntry τ} (h : f.lookup y = some e) : e.name = y := by
  unfold RelFrame.lookup at h
  simpa using List.find?_some h

theorem entry_eq {e e' : RootEntry τ} (h1 : e'.name = e.name) (h2 : e'.root = e.root) (h3 : e'.held = e.held)
    (h4 : e'.ty = e.ty) : e' = e := by
  obtain ⟨n, r, hd, ty⟩ := e
  obtain ⟨n', r', hd', ty'⟩ := e'
  obtain rfl : n' = n := h1
  obtain rfl : r' = r := h2
  obtain rfl : hd' = hd := h3
  obtain rfl : ty' = ty := h4
  rfl

/-- Two frames read a name alike: neither gives it a root, or both give it
one of the same content and type, at one place unless the content is owned.
An owned content selects no referent, which alone reads the place. -/
def Meets (f g : RelFrame τ) (y : String) : Prop :=
  (f.lookup y = none ∧ g.lookup y = none) ∨
    ∃ e e', f.lookup y = some e ∧ g.lookup y = some e' ∧ e'.held = e.held ∧ e'.ty = e.ty ∧
      (e'.root = e.root ∨ ∃ w, e.held = .owned w)

/-- An owned root at the place `g` gives its name; any other as it is. -/
def rootAs (g : RelFrame τ) (e : RootEntry τ) : RootEntry τ :=
  match e.held with
  | .owned _ => { e with root := ((g.lookup e.name).map (·.root)).getD e.root }
  | _ => e

theorem rootAs_same (g : RelFrame τ) (e : RootEntry τ) :
    (rootAs g e).name = e.name ∧ (rootAs g e).held = e.held ∧ (rootAs g e).ty = e.ty ∧
      ((rootAs g e).root = e.root ∨ ∃ w, e.held = .owned w) := by
  obtain ⟨n, r, h, ty⟩ := e
  cases h with
  | owned w => exact ⟨rfl, rfl, rfl, Or.inr ⟨w, rfl⟩⟩
  | _ => exact ⟨rfl, rfl, rfl, Or.inl rfl⟩

/-- A frame with each owned root at the place `g` gives its name. -/
def reroot (g f : RelFrame τ) : RelFrame τ := { f with roots := f.roots.map (rootAs g) }

theorem reroot_lookup (g f : RelFrame τ) (y : String) : (reroot g f).lookup y = (f.lookup y).map (rootAs g) := by
  show (f.roots.map (rootAs g)).find? (·.name == y) = (f.roots.find? (·.name == y)).map (rootAs g)
  rw [List.find?_map]
  have he : ((fun x : RootEntry τ => x.name == y) ∘ rootAs g) = fun x => x.name == y := by
    funext e
    show ((rootAs g e).name == y) = (e.name == y)
    rw [(rootAs_same g e).1]
  rw [he]

/-- Where two frames read a name alike, the first at the second's places
gives it the second's root. -/
theorem reroot_meets {g f : RelFrame τ} {y : String} (h : Meets f g y) : (reroot g f).lookup y = g.lookup y := by
  rw [reroot_lookup]
  rcases h with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3, h4, h5⟩
  · rw [h1, h2] <;> rfl
  · obtain ⟨s1, s2, s3, s4⟩ := rootAs_same g e
    have hr : (rootAs g e).root = e'.root := by
      rcases h5 with h5 | ⟨w, hw⟩
      · rcases s4 with s4 | ⟨w, hw⟩
        · exact s4.trans h5.symm
        · simp only [rootAs, hw]
          rw [lookup_name h1, h2] <;> rfl
      · simp only [rootAs, hw]
        rw [lookup_name h1, h2] <;> rfl
    rw [h1, h2]
    exact congrArg some (entry_eq (s1.trans ((lookup_name h1).trans (lookup_name h2).symm)) hr
      (s2.trans h3.symm) (s3.trans h4.symm))

theorem readAt_name_some {f : RelFrame τ} (hb : f.bound = []) {y : String} {e : RootEntry τ}
    (h : f.lookup y = some e) (a : Bool) :
    readAt τ f a (.name y) = some (.held e.root e.held, e.ty, false) := by
  simp [readAt, hb, h]

theorem readAt_name_none {f : RelFrame τ} (hb : f.bound = []) {y : String} (h : f.lookup y = none)
    (hc : τ.constant y = none) (a : Bool) : readAt τ f a (.name y) = none := by
  simp [readAt, hb, h, constRead, hc]

/-- A read of a root reaches nothing where the frame has no root of the name
and the name is no constant. -/
theorem readHolds_absent {f : RelFrame τ} (hb : f.bound = []) {t : Term} {y : String} (ht : t.rootName? = some y)
    (h : f.lookup y = none) (hc : τ.constant y = none) : readHolds τ f t = false := by
  have hr := readAt_name_none hb h hc
  rcases rootName_cases ht with rfl | rfl | rfl | rfl
  · have he : evalVal τ f (.name y) = none := by simp [evalVal, hb, h, constRead, hc]
    unfold readHolds
    rw [hr false, he] <;> rfl
  · unfold readHolds
    rw [rel_readAt_entry, Frames.evalVal_entry_name, hr true] <;> rfl
  · unfold readHolds
    rw [rel_evalVal_deref, rel_readAt_deref, hr false] <;> rfl
  · unfold readHolds
    rw [rel_evalVal_deref, rel_readAt_deref, rel_readAt_entry, hr true] <;> rfl

theorem stepDeref_owned (f : RelFrame τ) (a : Bool) (r : Root) (w : Owned) (ty : τ.Ty) (e : Bool) :
    stepDeref τ f a (.held r (.owned w), ty, e) = none := by
  cases hr : τ.referent ty <;> simp [stepDeref, hr, derefStep]

/-! ### Moving an owned root changes no read

An owned content selects no referent, and only a referent selection reads
where a root is. -/

/-- Two reads so far are alike: the same, or one owned content at two roots. -/
def AlikeRead (a b : ReadSoFar τ) : Prop :=
  a = b ∨ ∃ r r' w ty e, a = (.held r (.owned w), ty, e) ∧ b = (.held r' (.owned w), ty, e)

def AlikeReads : Option (ReadSoFar τ) → Option (ReadSoFar τ) → Prop
  | none, none => True
  | some a, some b => AlikeRead a b
  | _, _ => False

theorem alikeReads_refl (o : Option (ReadSoFar τ)) : AlikeReads o o := by
  cases o with
  | none => trivial
  | some a => exact Or.inl rfl

/-- A step that reads an owned content alike at every root keeps two reads
alike. -/
theorem AlikeReads.bind {a b : Option (ReadSoFar τ)} (h : AlikeReads a b)
    (step : ReadSoFar τ → Option (ReadSoFar τ))
    (hs : ∀ r r' w ty e, AlikeReads (step (.held r (.owned w), ty, e)) (step (.held r' (.owned w), ty, e))) :
    AlikeReads (a.bind step) (b.bind step) := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some b => exact h.elim
  | some a =>
    cases b with
    | none => exact h.elim
    | some b =>
      rcases h with rfl | ⟨r, r', w, ty, e, rfl, rfl⟩
      · exact alikeReads_refl _
      · exact hs r r' w ty e

theorem AlikeReads.value {a b : Option (ReadSoFar τ)} (h : AlikeReads a b) : relValueOf a = relValueOf b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact h.elim
  | some a =>
    cases b with
    | none => exact h.elim
    | some b =>
      rcases h with rfl | ⟨r, r', w, ty, e, rfl, rfl⟩
      · rfl
      · rfl

theorem AlikeReads.measure {a b : Option (ReadSoFar τ)} (h : AlikeReads a b) (m : String) :
    relMeasureOf τ m a = relMeasureOf τ m b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact h.elim
  | some a =>
    cases b with
    | none => exact h.elim
    | some b =>
      rcases h with rfl | ⟨r, r', w, ty, e, rfl, rfl⟩
      · rfl
      · rfl

theorem alike_field (fl : String) (r r' : Root) (w : Owned) (ty : τ.Ty) (e : Bool) :
    AlikeReads (stepField τ fl (.held r (.owned w), ty, e)) (stepField τ fl (.held r' (.owned w), ty, e)) :=
  alikeReads_refl _

theorem alike_payload (v fl : String) (r r' : Root) (w : Owned) (ty : τ.Ty) (e : Bool) :
    AlikeReads (stepPayload τ v fl (.held r (.owned w), ty, e))
      (stepPayload τ v fl (.held r' (.owned w), ty, e)) :=
  alikeReads_refl _

theorem alike_index (z : Int) (r r' : Root) (w : Owned) (ty : τ.Ty) (e : Bool) :
    AlikeReads (stepIndex τ z (.held r (.owned w), ty, e)) (stepIndex τ z (.held r' (.owned w), ty, e)) :=
  alikeReads_refl _

theorem alike_deref (f : RelFrame τ) (a : Bool) (r r' : Root) (w : Owned) (ty : τ.Ty) (e : Bool) :
    AlikeReads (stepDeref τ f a (.held r (.owned w), ty, e)) (stepDeref τ f a (.held r' (.owned w), ty, e)) := by
  rw [stepDeref_owned, stepDeref_owned]
  trivial

/-- Two lists of roots read a name alike in a frame: neither has it, or both
give it one content and type, at one root unless the content is owned. -/
def RootsAlike (f : RelFrame τ) (rs : List (RootEntry τ)) : Prop :=
  ∀ y, Meets f { f with roots := rs } y

theorem RootsAlike.tyOf {f : RelFrame τ} {rs : List (RootEntry τ)} (h : RootsAlike f rs) :
    f.tyOf = ({ f with roots := rs } : RelFrame τ).tyOf := by
  funext x
  cases hb : List.lookup x f.bound with
  | some z => simp only [RelFrame.tyOf, hb]
  | none =>
    rcases h x with ⟨h1, h2⟩ | ⟨e, e', h1, h2, _, h4, _⟩
    · simp only [RelFrame.tyOf, hb, h1, h2]
    · simp only [RelFrame.tyOf, hb, h1, h2, h4]

theorem readAt_name_alike {f : RelFrame τ} {rs : List (RootEntry τ)} (h : RootsAlike f rs) (a : Bool)
    (x : String) : AlikeReads (readAt τ f a (.name x)) (readAt τ { f with roots := rs } a (.name x)) := by
  cases hb : List.lookup x f.bound with
  | some z =>
    simp only [readAt, hb]
    trivial
  | none =>
    rcases h x with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3, h4, h5⟩
    · simp only [readAt, hb, h1, h2]
      exact alikeReads_refl _
    · simp only [readAt, hb, h1, h2]
      rcases h5 with h5 | ⟨w, hw⟩
      · rw [h3, h4, h5]
        exact alikeReads_refl _
      · rw [h3, h4, hw]
        exact Or.inr ⟨_, _, _, _, _, rfl, rfl⟩

theorem AlikeReads.flag {a b : Option (ReadSoFar τ)} (h : AlikeReads a b) (z : Bool) :
    AlikeReads (a.map (relFlag z)) (b.map (relFlag z)) := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some b => exact h.elim
  | some a =>
    cases b with
    | none => exact h.elim
    | some b =>
      rcases h with rfl | ⟨r, r', w, ty, e, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, r', w, ty, z, rfl, rfl⟩

mutual
theorem readAt_alike {f : RelFrame τ} {rs : List (RootEntry τ)} (h : RootsAlike f rs) :
    ∀ (t : Term) (a : Bool), AlikeReads (readAt τ f a t) (readAt τ { f with roots := rs } a t)
  | .name x, a => readAt_name_alike h a x
  | .entry t, _ => by
    rw [rel_readAt_entry, rel_readAt_entry]
    exact (readAt_alike h t true).flag true
  | .field t fl, a => by
    rw [rel_readAt_field, rel_readAt_field]
    exact (readAt_alike h t a).bind _ (alike_field fl)
  | .payload t v fl, a => by
    rw [rel_readAt_payload, rel_readAt_payload]
    exact (readAt_alike h t a).bind _ (alike_payload v fl)
  | .deref t, a => by
    rw [rel_readAt_deref, rel_readAt_deref]
    exact (readAt_alike h t a).bind (stepDeref τ f a) (alike_deref f a)
  | .index t i, a => by
    have hi := evalVal_alike h i
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none =>
      rw [rel_readAt_index_none τ f hz, rel_readAt_index_none τ _ (by rw [← hi]; exact hz)]
      trivial
    | some z =>
      rw [rel_readAt_index_some τ f hz, rel_readAt_index_some τ _ (by rw [← hi]; exact hz)]
      exact (readAt_alike h t a).bind _ (alike_index z)
  | .lit .., _ => by
    simp only [rel_readAt_lit]
    trivial
  | .flt .., _ => by
    simp only [rel_readAt_flt]
    trivial
  | .measure .., _ => by
    simp only [rel_readAt_measure]
    trivial
  | .row .., _ => by
    simp only [rel_readAt_row]
    trivial
  | .add .., _ => by
    simp only [rel_readAt_add]
    trivial
  | .sub .., _ => by
    simp only [rel_readAt_sub]
    trivial
  | .mul .., _ => by
    simp only [rel_readAt_mul]
    trivial

theorem evalVal_alike {f : RelFrame τ} {rs : List (RootEntry τ)} (h : RootsAlike f rs) :
    ∀ (t : Term), evalVal τ f t = evalVal τ { f with roots := rs } t
  | .lit .. => rfl
  | .flt .. => rfl
  | .name x => by
    cases hb : List.lookup x f.bound with
    | some z => simp only [evalVal, hb]
    | none =>
      rcases h x with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3, _, _⟩
      · simp only [evalVal, hb, h1, h2] <;> rfl
      · simp only [evalVal, hb, h1, h2, h3]
  | .entry t => evalVal_entry_alike h t
  | .field t fl => by
    rw [rel_evalVal_field, rel_evalVal_field, rel_readAt_field, rel_readAt_field]
    exact ((readAt_alike h t false).bind _ (alike_field fl)).value
  | .payload t v fl => by
    rw [rel_evalVal_payload, rel_evalVal_payload, rel_readAt_payload, rel_readAt_payload]
    exact ((readAt_alike h t false).bind _ (alike_payload v fl)).value
  | .deref t => by
    rw [rel_evalVal_deref, rel_evalVal_deref, rel_readAt_deref, rel_readAt_deref]
    exact ((readAt_alike h t false).bind (stepDeref τ f false) (alike_deref f false)).value
  | .index t i => by
    have hi := evalVal_alike h i
    rw [rel_evalVal_index, rel_evalVal_index]
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz, rel_readAt_index_none τ _ (by rw [← hi]; exact hz)]
    | some z =>
      rw [rel_readAt_index_some τ f hz, rel_readAt_index_some τ _ (by rw [← hi]; exact hz)]
      exact ((readAt_alike h t false).bind _ (alike_index z)).value
  | .measure t m => by
    rw [rel_evalVal_measure, rel_evalVal_measure]
    exact (readAt_alike h t false).measure m
  | .row r tys args => by
    have hv := evalVals_alike h args
    have ht := h.tyOf
    simp only [evalVal, hv, ht]
  | .add x y => by
    have hx := evalVal_alike h x
    have hy := evalVal_alike h y
    simp only [evalVal, hx, hy]
  | .sub x y => by
    have hx := evalVal_alike h x
    have hy := evalVal_alike h y
    simp only [evalVal, hx, hy]
  | .mul x y => by
    have hx := evalVal_alike h x
    have hy := evalVal_alike h y
    simp only [evalVal, hx, hy]

theorem evalVal_entry_alike {f : RelFrame τ} {rs : List (RootEntry τ)} (h : RootsAlike f rs) :
    ∀ (t : Term), evalVal τ f (.entry t) = evalVal τ { f with roots := rs } (.entry t)
  | .entry t => by
    rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
    exact evalVal_entry_alike h t
  | .measure t m => by
    rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure]
    exact (readAt_alike h t true).measure m
  | .name x => by
    rw [Frames.evalVal_entry_name, Frames.evalVal_entry_name]
    exact (readAt_name_alike h true x).value
  | .field t fl => by
    rw [rel_evalVal_entry_field, rel_evalVal_entry_field, rel_readAt_field, rel_readAt_field]
    exact ((readAt_alike h t true).bind _ (alike_field fl)).value
  | .payload t v fl => by
    rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload, rel_readAt_payload, rel_readAt_payload]
    exact ((readAt_alike h t true).bind _ (alike_payload v fl)).value
  | .deref t => by
    rw [rel_evalVal_entry_deref, rel_evalVal_entry_deref, rel_readAt_deref, rel_readAt_deref]
    exact ((readAt_alike h t true).bind (stepDeref τ f true) (alike_deref f true)).value
  | .index t i => by
    have hi := evalVal_alike h i
    rw [rel_evalVal_entry_index, rel_evalVal_entry_index]
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz, rel_readAt_index_none τ _ (by rw [← hi]; exact hz)]
    | some z =>
      rw [rel_readAt_index_some τ f hz, rel_readAt_index_some τ _ (by rw [← hi]; exact hz)]
      exact ((readAt_alike h t true).bind _ (alike_index z)).value
  | .lit .. => by simp only [rel_evalVal_entry_lit]
  | .flt .. => by simp only [rel_evalVal_entry_flt]
  | .row .. => by simp only [rel_evalVal_entry_row]
  | .add .. => by simp only [rel_evalVal_entry_add]
  | .sub .. => by simp only [rel_evalVal_entry_sub]
  | .mul .. => by simp only [rel_evalVal_entry_mul]

theorem evalVals_alike {f : RelFrame τ} {rs : List (RootEntry τ)} (h : RootsAlike f rs) :
    ∀ (ts : Terms), evalVals τ f ts = evalVals τ { f with roots := rs } ts
  | .nil => rfl
  | .cons t rest => by
    have ht := evalVal_alike h t
    have hr := evalVals_alike h rest
    simp only [evalVals, ht, hr]
end

theorem reroot_alike (g f : RelFrame τ) : RootsAlike f (reroot g f).roots := by
  intro y
  have hl : ({ f with roots := (reroot g f).roots } : RelFrame τ).lookup y = (f.lookup y).map (rootAs g) :=
    reroot_lookup g f y
  cases h : f.lookup y with
  | none => exact Or.inl ⟨h, by rw [hl, h] <;> rfl⟩
  | some e =>
    obtain ⟨_, s2, s3, s4⟩ := rootAs_same g e
    exact Or.inr ⟨e, rootAs g e, h, by rw [hl, h] <;> rfl, s2, s3, s4⟩

/-- A read of a root that reaches what a frame holds does so with the owned
roots moved. -/
theorem readHolds_reroot {g f : RelFrame τ} {t : Term} (h : readHolds τ f t = true) :
    readHolds τ (reroot g f) t = true := by
  have hr : AlikeReads (readAt τ f false t) (readAt τ (reroot g f) false t) := readAt_alike (reroot_alike g f) t false
  have hv : evalVal τ f t = evalVal τ (reroot g f) t := evalVal_alike (reroot_alike g f) t
  unfold readHolds at h ⊢
  generalize readAt τ f false t = a at h hr
  generalize readAt τ (reroot g f) false t = b at hr ⊢
  cases a with
  | none =>
    cases b with
    | none =>
      dsimp only at h ⊢
      rw [← hv]
      exact h
    | some b => exact hr.elim
  | some a =>
    cases b with
    | none => exact hr.elim
    | some b =>
      rcases hr with rfl | ⟨r, r', w, ty, e, rfl, rfl⟩
      · rw [← hv]
        exact h
      · rfl

/-- What holds under a prefix of binders in a frame holds with the owned
roots moved. -/
theorem underBinders_alike {rs : List (RootEntry τ)} {P Q : RelFrame τ → Prop}
    (hPQ : ∀ f : RelFrame τ, RootsAlike f rs → P f → Q { f with roots := rs }) :
    ∀ (bs : List Binder) (f : RelFrame τ), RootsAlike f rs →
      underBinders τ P f bs → underBinders τ Q { f with roots := rs } bs
  | [], f, h, H => hPQ f h H
  | b :: bs, f, h, H => by
    simp only [underBinders] at H ⊢
    intro lo hi hlo hhi z h1 h2
    have e : ∀ t, evalInt τ f t = evalInt τ { f with roots := rs } t := fun t => by
      unfold evalInt
      rw [evalVal_alike h t]
    exact underBinders_alike hPQ bs (f.bind b.var z) h
      (H lo hi ((e b.lo).trans hlo) ((e b.hi).trans hhi) z h1 h2)

end Frames

variable {σ : StateSetting}

/-- A read available in a frame is available with the owned roots moved. -/
theorem available_reroot {g f : RelFrame σ.toRelSetting} {u : ReadUse} (H : u.available σ f) :
    u.available σ (reroot g f) := by
  have ha := reroot_alike g f
  unfold ReadUse.available at H ⊢
  cases hs : u.selection with
  | none =>
    simp only [hs] at H ⊢
    refine ⟨readHolds_reroot H.1, fun e he hr => ?_⟩
    rw [reroot_lookup] at he
    obtain ⟨e0, he0, rfl⟩ := rel_map_some he
    obtain ⟨_, s2, s3, _⟩ := rootAs_same g e0
    rw [s2]
    rw [s3] at hr
    exact H.2 e0 he0 hr
  | some b =>
    simp only [hs] at H ⊢
    obtain ⟨e, ty, w, he, hv, hty, hcap, hsh, hub⟩ := H
    obtain ⟨_, s2, s3, s4⟩ := rootAs_same g e
    have hroot : (rootAs g e).root = e.root := by
      rcases s4 with s4 | ⟨w', hw'⟩
      · exact s4
      · rw [hw'] at hsh
        exact hsh.elim
    refine ⟨rootAs g e, ty, w, by rw [reroot_lookup, he] <;> rfl, by rw [hroot]; exact hv, by rw [s3]; exact hty,
      by rw [s2]; exact hcap, by rw [s2]; exact hsh, ?_⟩
    rw [s2]
    refine underBinders_alike ?_ u.scope f ha hub
    intro k hk hp
    have he : ∀ t, evalInt σ.toRelSetting { k with roots := f.roots.map (rootAs g) } t =
        evalInt σ.toRelSetting k t := fun t =>
      congrArg (fun x => Option.bind x Val.asInt) (evalVal_alike hk t).symm
    have he' : ∀ t, evalInt σ.toRelSetting { k with roots := (reroot g f).roots } t =
        evalInt σ.toRelSetting k t := he
    first
      | (simp only [he]; exact hp)
      | (simp only [he']; exact hp)
      | (dsimp only at hp ⊢; simp only [he, he']; exact hp)

/-- The sources of a batch of reads stay with the owned roots moved. -/
theorem frameSources_reroot {st : State σ} {v : SValuation} {g f : RelFrame σ.toRelSetting} {us : List ReadUse}
    (h : FrameSources σ st v f us) : FrameSources σ st v (reroot g f) us := by
  refine ⟨h.1, fun u hu => ⟨available_reroot (h.2 u hu).1, fun atEntry hsel r ver h1 h2 h3 => ?_⟩⟩
  obtain ⟨e, ty, he, hty, hsrc⟩ := (h.2 u hu).2 atEntry hsel r ver h1 h2 h3
  obtain ⟨_, s2, s3, _⟩ := rootAs_same g e
  exact ⟨rootAs g e, ty, by rw [reroot_lookup, he] <;> rfl, by rw [s3]; exact hty, by rw [s2]; exact hsrc⟩

/-- A state describes a frame wherever its roots are. -/
theorem models_reroot {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation} (g : RelFrame σ.toRelSetting)
    (h : ModelsUnder σ st f v) : ModelsUnder σ st (reroot g f) v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold ModelsUnder
  refine ⟨h1, h2, fun e he => ?_, fun e he => ?_, fun x r ver hd n1 n2 n3 => ?_, h6, h7⟩
  · have he' : e ∈ f.roots.map (rootAs g) := he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he'
    obtain ⟨s1, s2, s3, _⟩ := rootAs_same g e0
    rw [s1, s2, s3]
    exact h3 e0 he0
  · have he' : e ∈ f.roots.map (rootAs g) := he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he'
    obtain ⟨_, s2, s3, _⟩ := rootAs_same g e0
    rw [s2, s3]
    exact h4 e0 he0
  · obtain ⟨e, he, hn⟩ := h5 x r ver hd n1 n2 n3
    exact ⟨rootAs g e, List.mem_map.2 ⟨e, he, rfl⟩, (rootAs_same g e).1.trans hn⟩

/-! ## What a point frame gives a name -/

theorem point_lookup {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    {y r ver : String} {ty : σ.Ty} (hn : st.names.lookup y = some r) (hv : st.rootVer r = some ver)
    (ht : st.tyOf ver = some ty) :
    ∃ p, a.place r = some p ∧ (∀ hd, a.store.get? p = some hd → typedHeld σ hd ty = true) ∧
      (pointFrame σ st v a).lookup y =
        (a.store.get? p).map fun hd => ({ name := y, root := p.root, held := hd, ty } : RootEntry σ.toRelSetting) := by
  obtain ⟨p, hp, hs, htp⟩ := plain_agrees hc (formal?_of_name hn) hv
  refine ⟨p, hp, fun hd h => htp hd ty h ht, ?_⟩
  have hvp : v.place r = some p := by
    rw [hc.2.1]
    exact hp
  cases hg : a.store.get? p with
  | none =>
    have hcn : contentIn (evalAll σ v st) ver = none := hs.symm.trans hg
    exact pointFrame_lookup_none (by simp [pointEntry, hn, hv, hvp, hcn])
  | some hd =>
    have hcn : contentIn (evalAll σ v st) ver = some hd := hs.symm.trans hg
    exact pointFrame_lookup_of hn (by simp [pointEntry, hn, hv, hvp, hcn, ht])

theorem point_none {st : State σ} {a : ArrivalAt σ} {v : SValuation} {y : String}
    (h : st.names.lookup y = none ∨ ∃ r, st.names.lookup y = some r ∧ st.rootVer r = none) :
    (pointFrame σ st v a).lookup y = none := by
  refine pointFrame_lookup_none ?_
  rcases h with h | ⟨r, h1, h2⟩
  · simp [pointEntry, h]
  · simp [pointEntry, h1, h2]

theorem root_typed {st : State σ} (w : WF st) {r ver : String} (hv : st.rootVer r = some ver) :
    ∃ ty, st.tyOf ver = some ty := by
  obtain ⟨n, _, hn, _⟩ := isVer_iff.1 (w.rootsVer (r, ver) (mem_of_lookup _ hv))
  exact ⟨_, tyOf_of_node? hn⟩

/-- A name apart from the constants whose root has a version is none. -/
theorem rootVer_none {st : State σ} {xs : List String} (ha : st.bindingsApart xs = true) {y r : String}
    (hy : y ∈ xs) (hn : st.names.lookup y = some r) (hk : σ.constant y ≠ none) : st.rootVer r = none := by
  cases hv : st.rootVer r with
  | none => rfl
  | some ver => exact absurd (constant_none_of_bindingsApart ha y (name_mem_valueReads hy hn hv)) hk

/-! ## The state a batch is derived in -/

theorem withBinder_rootVer (st : State σ) (h : HeaderInfo) (root : Option String) (r : String) :
    (st.withBinder h root).rootVer r = st.rootVer r := by
  unfold State.withBinder
  split <;> rfl

theorem withBinder_tyOf (st : State σ) (h : HeaderInfo) (root : Option String) (x : String) :
    (st.withBinder h root).tyOf x = st.tyOf x := by
  unfold State.withBinder
  split <;> rfl

theorem withBinder_name (st : State σ) {h : HeaderInfo} {b : Counted} {r : String} (hc : h.counted = some b) :
    (st.withBinder h (some r)).names.lookup b.name = some r := by
  unfold State.withBinder
  rw [hc]
  show List.lookup b.name ((b.name, r) :: st.names.filter (·.1 != b.name)) = some r
  rw [List.lookup_cons, beq_self_eq_true]

theorem withBinder_names (st : State σ) {h : HeaderInfo} (root : Option String) {y : String}
    (hy : ∀ b, h.counted = some b → y ≠ b.name) :
    (st.withBinder h root).names.lookup y = st.names.lookup y := by
  unfold State.withBinder
  cases hc : h.counted with
  | none => cases root <;> rfl
  | some b =>
    cases root with
    | none => rfl
    | some r =>
      show List.lookup y ((b.name, r) :: st.names.filter (·.1 != b.name)) = st.names.lookup y
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 (hy b hc)]
      exact lookup_filter_ne b.name y (hy b hc) st.names

/-- The binder's name reading a root that is no formal's leaves an arrival
covered. -/
theorem withBinder_covers {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v) (h : HeaderInfo) {root : Option String}
    (hr : ∀ r, root = some r → st.formal? r = none) : CoversUnder σ (st.withBinder h root) a v := by
  unfold State.withBinder
  cases h.counted with
  | none => cases root <;> exact hc
  | some b =>
    cases root with
    | none => exact hc
    | some r =>
      have hk : ∀ e ∈ st.known, e.1 ≠ r := by
        intro e he hx
        have h1 := hr r rfl
        rw [formal?_known hw] at h1
        exact lookup_ne_none st.known (x := r) (b := e.2) (by rw [← hx]; exact he) h1
      have hw' := (bindName_wf (wellFormed_iff.1 hw) b.name hk).2.wellFormed
      refine coversUnder_grow hw hw' (fun _ h => h) rfl (fun q hq => ?_) (fun f hf => Or.inl hf) hc
      obtain ⟨p, hp, hag⟩ := hc.2.2.2.1 q hq
      refine ⟨p, hp, rootAgreement_grow v hw hw' (fun _ h => h) (fun _ h => h) ?_ hq hag⟩
      rw [formal?_known hw', formal?_known hw]

/-- The names a loop's invariants read. -/
abbrev clauseNames (h : HeaderInfo) : List String := (h.stated.flatMap Stated.names).eraseDups

/-- A state reads the invariants' names as the entering state does: each name
but the counted binder's has the root it has there, each root that has a
version there has one of the same type, and the binder's name reads, at the
endpoints' type, what the store holds at the binder's place. -/
structure SameReads (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) (a : ArrivalAt σ)
    (st : State σ) : Prop where
  names : ∀ y ∈ clauseNames h, (∀ b, h.counted = some b → y ≠ b.name) →
    st.names.lookup y = entering.names.lookup y
  typed : ∀ r ev ty, entering.rootVer r = some ev → entering.tyOf ev = some ty →
    ∃ ver, st.rootVer r = some ver ∧ st.tyOf ver = some ty
  binder : ∀ b rl ru vl vu tl, h.counted = some b → CountedOk entering nexts h b rl ru vl vu tl →
    ∃ r ver p q, st.names.lookup b.name = some r ∧ st.rootVer r = some ver ∧ st.tyOf ver = some tl ∧
      a.place r = some p ∧ a.place b.root = some q ∧ a.store.get? p = a.store.get? q

theorem sameReads_withBinder {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a : ArrivalAt σ}
    {st : State σ} {root : Option String}
    (hn : ∀ y ∈ clauseNames h, (∀ b, h.counted = some b → y ≠ b.name) →
      st.names.lookup y = entering.names.lookup y)
    (ht : ∀ r ev ty, entering.rootVer r = some ev → entering.tyOf ev = some ty →
      ∃ ver, st.rootVer r = some ver ∧ st.tyOf ver = some ty)
    (hb : ∀ b rl ru vl vu tl, h.counted = some b → CountedOk entering nexts h b rl ru vl vu tl →
      ∃ r ver p q, root = some r ∧ st.rootVer r = some ver ∧ st.tyOf ver = some tl ∧
        a.place r = some p ∧ a.place b.root = some q ∧ a.store.get? p = a.store.get? q) :
    SameReads entering h nexts a (st.withBinder h root) := by
  refine ⟨fun y hy hne => (withBinder_names st root hne).trans (hn y hy hne), fun r ev ty h1 h2 => ?_,
    fun b rl ru vl vu tl hc cok => ?_⟩
  · obtain ⟨ver, h3, h4⟩ := ht r ev ty h1 h2
    exact ⟨ver, (withBinder_rootVer st h root r).trans h3, (withBinder_tyOf st h root ver).trans h4⟩
  · obtain ⟨r, ver, p, q, h1, h2, h3, h4⟩ := hb b rl ru vl vu tl hc cok
    subst h1
    exact ⟨r, ver, p, q, withBinder_name st hc, (withBinder_rootVer st h _ r).trans h2,
      (withBinder_tyOf st h _ ver).trans h3, h4⟩

/-- What the formation check says of the names the invariants read: in each
batch's state they are apart from the constants, and each next-header input
gives each but the binder's the root the entering state gives it. -/
theorem formed_names {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hf : h.formedIn entering nexts = true) :
    (baseBatchState entering h).bindingsApart (clauseNames h) = true ∧
      ∀ s ∈ nexts, (nextBatchState s h).bindingsApart (clauseNames h) = true ∧
        ∀ y ∈ clauseNames h, (∀ b, h.counted = some b → y ≠ b.name) →
          s.names.lookup y = entering.names.lookup y := by
  unfold HeaderInfo.formedIn at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, c5⟩, c6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, c13⟩, _⟩ := hf
  refine ⟨c5, fun s hs => ⟨?_, fun y hy hne => ?_⟩⟩
  · have h1 := List.all_eq_true.1 c6 s hs
    simp only [Bool.and_eq_true] at h1
    exact h1.1.2
  · have h1 := List.all_eq_true.1 (List.all_eq_true.1 c13 s hs) y (List.mem_filter.2 ⟨List.mem_eraseDups.2 ?_, ?_⟩)
    · exact beq_iff_eq.1 h1
    · obtain ⟨c, hc, hyc⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hy)
      obtain ⟨i, hi, hic⟩ := List.mem_map.1 hc
      exact List.mem_flatMap.2 ⟨i, hi, by rw [hic]; exact hyc⟩
    · cases hc : h.counted with
      | none => rfl
      | some b =>
        show (b.name != y) = true
        exact bne_iff_ne.2 fun he => hne b hc he.symm

theorem owedFrom_holds {k : PlaceKind} {s : Stated} :
    ∀ (l : List Stated) (i : Nat), s ∈ l → ∃ j, Obligation.holds k j s none ∈ owedFrom k i l
  | [], _, h => by cases h
  | s' :: l, i, h => by
    have he : owedFrom k i (s' :: l) =
        s'.owedSelections.map (ScopedRead.obligation k i) ++ [.holds k i s' none] ++ owedFrom k (i + 1) l := rfl
    rw [he]
    rcases List.mem_cons.1 h with h | h
    · refine ⟨i, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
      rw [h]
      exact List.mem_cons_self
    · obtain ⟨j, hj⟩ := owedFrom_holds l (i + 1) h
      exact ⟨j, List.mem_append_right _ hj⟩

/-- A header no batch rejects derives each obligation of its invariants in
each batch's state. -/
theorem batch_derived {derives : State σ → Obligation → Bool} {h : HeaderInfo}
    {entering : State σ} {nexts : List (State σ)} (hr : headerRejection derives h entering nexts = none) :
    ∀ s ∈ baseBatchState entering h :: nexts.map (fun s => nextBatchState s h), ∀ o ∈ h.batch,
      derives s o = true := by
  unfold headerRejection at hr
  dsimp only at hr
  intro s hs o ho
  have h1 : rejectAt (stateDerivation σ derives) s h.name h.batch = none := List.findSome?_eq_none_iff.1 hr s hs
  unfold rejectAt at h1
  have h2 : firstUnderived (stateDerivation σ derives) s h.batch = none := Option.map_eq_none_iff.1 h1
  have h3 : ¬ (!derives s o) = true := List.find?_eq_none.1 h2 o ho
  simpa using h3

/-- What an arrival's input gives the invariants: the state `st` its batch is
derived in covers the arrival, derives each obligation, each clause's
reads of roots hold values in its point frame, and each reference the clauses
read through points where that state records. -/
structure Batch (derives : State σ → Obligation → Bool) (entering : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (a : ArrivalAt σ) (st : State σ) (v : SValuation) : Prop where
  covers : CoversUnder σ st a v
  derived : ∀ o ∈ h.batch, derives st o = true
  reads : ∀ s ∈ h.stated, ∀ t ∈ s.rootReads, readHolds σ.toRelSetting (pointFrame σ st v a) t = true
  sources : ReadSources σ st v a (h.stated.flatMap Stated.readUses)
  apart : st.bindingsApart (clauseNames h) = true
  same : SameReads entering h nexts a st

theorem base_covers {entering : State σ} (hw : entering.WellFormed = true) (h : HeaderInfo) {a : ArrivalAt σ}
    {v : SValuation} (hc : CoversUnder σ entering a v) : CoversUnder σ (baseBatchState entering h) a v := by
  refine withBinder_covers hw hc h fun r hr => ?_
  obtain ⟨b, _, hx⟩ := Option.bind_eq_some_iff.1 hr
  exact formal?_of_name hx

theorem inputBatch {derives : State σ → Obligation → Bool} {entering : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {input : State σ} {a : ArrivalAt σ} {v : SValuation}
    (ha : ArrivesAtHeader σ entering h nexts input a v)
    (hr : headerRejection derives h entering nexts = none) :
    ∃ st, Batch derives entering h nexts a st v := by
  obtain ⟨hl, hw, hnexts, hf, _, harr⟩ := ha
  have hder := batch_derived hr
  obtain ⟨n1, n2⟩ := formed_names hf
  cases harr with
  | base a v hc _ hb _ _ hreads _ hsrc =>
    have hcb := base_covers hw h hc
    refine ⟨baseBatchState entering h, hcb, hder _ List.mem_cons_self, fun s hs t ht => ?_, hsrc, n1, ?_⟩
    · exact List.all_eq_true.1 (hreads v hcb) t (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, ht⟩))
    · refine sameReads_withBinder (fun _ _ _ => rfl) (fun r ev ty h1 h2 => ⟨ev, h1, h2⟩)
        fun b rl ru vl vu tl hc' cok => ?_
      obtain ⟨p, q, hp, hq, hpq⟩ := hb b hc'
      have hq' : a.place rl = some q := by simpa [cok.nameLower] using hq
      exact ⟨rl, vl, q, p, by rw [hc']; exact cok.nameLower, cok.verLower, cok.tyLower, hq', hp, hpq.symm⟩
  | next previous prev a input u v _ hst hc _ _ hb _ _ _ hreads _ hsrc =>
    have hcb : CoversUnder σ (nextBatchState input h) a v := by
      refine withBinder_covers (hnexts input hst) hc h fun r hr => ?_
      obtain ⟨b, hb', hx⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨_, _, _, _, _, cok⟩ := countedOk_of hl hf hb'
      rw [← hx]
      exact (cok.next input hst).1
    refine ⟨nextBatchState input h, hcb, hder _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨input, hst, rfl⟩)),
      fun s hs t ht => ?_, hsrc, (n2 input hst).1, ?_⟩
    · exact List.all_eq_true.1 (hreads v hcb) t
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, ht⟩)))
    · refine sameReads_withBinder (n2 input hst).2 (fun r ev ty h1 h2 => ?_) fun b rl ru vl vu tl hc' cok => ?_
      · obtain ⟨ver, t1, t2, h3, h4, h5, h6⟩ :=
          (HeaderSummary.headerFormed_of hf).incoming input hst r ev (mem_of_lookup _ h1)
        obtain rfl := Option.some.inj (h2.symm.trans h4)
        exact ⟨ver, h3, by rw [hl.same_ty _ _ h6]; exact h5⟩
      · obtain ⟨p, q, hp, hq, hpq⟩ := hb b hc'
        have hq' : a.place b.next = some q := by simpa using hq
        obtain ⟨_, ver, h1, h2⟩ := cok.next input hst
        exact ⟨b.next, ver, q, p, by rw [hc']; rfl, h1, h2, hq', hp, hpq.symm⟩

/-- A name whose reads hold values in a frame that gives it no root is a
constant. -/
theorem reads_constant {h : HeaderInfo} {f : RelFrame σ.toRelSetting} (hb : f.bound = [])
    (hr : ∀ s ∈ h.stated, ∀ t ∈ s.rootReads, readHolds σ.toRelSetting f t = true) {y : String}
    (hy : y ∈ clauseNames h) (hl : f.lookup y = none) : σ.constant y ≠ none := by
  intro hc
  obtain ⟨s, hs, hys⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hy)
  obtain ⟨t, ht, hty⟩ := stated_name_read hys
  have h1 := hr s hs t ht
  rw [readHolds_absent hb hty hl hc] at h1
  cases h1

/-- A name the invariants read, no counted binder's, whose root the entering
state does not have is a constant: the base batch read it. -/
theorem headerArrival_constant {entering : State σ} (hw : entering.WellFormed = true) {h : HeaderInfo}
    {nexts : List (State σ)} {input : State σ} {a : ArrivalAt σ} {v : SValuation}
    (ha : HeaderArrival σ entering h nexts input a v) : ∀ y ∈ clauseNames h,
      (∀ b, h.counted = some b → y ≠ b.name) → ∀ r, entering.names.lookup y = some r →
        entering.rootVer r = none → σ.constant y ≠ none := by
  induction ha with
  | base a v hc _ _ _ _ hreads _ _ =>
    intro y hy hne r hn hv
    have hcb := base_covers hw h hc
    refine reads_constant (f := pointFrame σ (baseBatchState entering h) v a) rfl (fun s hs t ht =>
      List.all_eq_true.1 (hreads v hcb) t (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, ht⟩))) hy ?_
    exact point_none (Or.inr ⟨r, (withBinder_names entering _ hne).trans hn,
      (withBinder_rootVer entering h _ r).trans hv⟩)
  | next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-! ## The header's state reads what each batch read -/

theorem binder_cases (h : HeaderInfo) (y : String) :
    (∀ b, h.counted = some b → y ≠ b.name) ∨ ∃ b, h.counted = some b ∧ y = b.name := by
  cases h.counted with
  | none => exact Or.inl fun _ he => by cases he
  | some b =>
    by_cases hy : y = b.name
    · exact Or.inr ⟨b, rfl, hy⟩
    · refine Or.inl fun c hc => ?_
      rw [← Option.some.inj hc]
      exact hy

/-- The names and roots of the header's state with a counted binder. -/
theorem headerValues_roots {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives)
    {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ} {a : ArrivalAt σ}
    {v : SValuation} (ha : ArrivesAtHeader σ entering h nexts input a v) {b : Counted} (hc : h.counted = some b)
    {rl ru vl vu : String} {tl : σ.Ty} (cok : CountedOk entering nexts h b rl ru vl vu tl) :
    (∀ y, y ≠ b.name → (headerValues σ derives entering h).names.lookup y = entering.names.lookup y) ∧
      (∀ r, r ≠ b.root →
        (headerValues σ derives entering h).rootVer r = (headerSummaries entering h).rootVer r) ∧
      (headerValues σ derives entering h).names.lookup b.name = some b.root ∧
      (headerValues σ derives entering h).rootVer b.root = some b.ver ∧
      (headerValues σ derives entering h).tyOf b.ver = some tl ∧ ∃ p, a.place b.root = some p := by
  obtain ⟨hl, hw, hwn, hf, hlist, harr⟩ := id ha
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)
  have wfH := (headerValues_wf hl derives (wellFormed_iff.1 hw) (headerOk_of hf)).2
  obtain ⟨w1, hc1, _⟩ := headerSummaries_covered headerExtends headerIterationsKept headerSummariesAgree ha
  obtain ⟨_, _, pl, pu, p, bl, sl, zl, bu, su, zu, bz, sz, z, hpl, hpu, hp, hgl, hgu, _⟩ :=
    headerCounts hd hl hw hwn hf hlist hc cok harr
  obtain ⟨s, m, lo, hi, svl, svu, terms, hR, _, hB, _⟩ :=
    headerValues_counted hl derives hw hf hc cok hc1 hpl hpu hgl hgu
  have hk : Kept (headerSummaries entering h) s := hR.kept
  refine ⟨fun y hy => ?_, fun r hr => ?_, ?_, ?_, ?_, p, hp⟩
  · rw [hB.names, List.lookup_cons, beq_eq_false_iff_ne.2 hy]
    show List.lookup y (s.names.filter (·.1 != b.name)) = _
    rw [lookup_filter_ne b.name y hy, hk.names, hm.rooted.names]
  · unfold State.rootVer
    rw [hB.roots, List.lookup_cons, beq_eq_false_iff_ne.2 hr]
    show List.lookup r (s.roots.filter (·.1 != b.root)) = _
    rw [lookup_filter_ne b.root r hr, hk.roots]
  · rw [hB.names, List.lookup_cons, beq_self_eq_true]
  · unfold State.rootVer
    rw [hB.roots, List.lookup_cons, beq_self_eq_true]
  · have hn : (⟨b.ver, .ver (.value b.value), tl⟩ : SNode σ) ∈ (headerValues σ derives entering h).nodes := by
      rw [hB.nodes]
      exact List.mem_cons_self
    exact tyOf_of_mem wfH.nodup hn

theorem headerValues_same {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives)
    {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ} {a : ArrivalAt σ}
    {v : SValuation} (ha : ArrivesAtHeader σ entering h nexts input a v) :
    SameReads entering h nexts a (headerValues σ derives entering h) := by
  obtain ⟨hl, hw, _, hf, _⟩ := id ha
  have w0 := wellFormed_iff.1 hw
  have hm := headerSummaries_made hl w0 (headerOk_of hf)
  have hadds := (headerValues_wf hl derives w0 (headerOk_of hf)).1
  refine ⟨fun y _ hne => ?_, fun r ev ty hv ht => ?_, fun b rl ru vl vu tl hc cok => ?_⟩
  · cases hc : h.counted with
    | none =>
      have he : headerValues σ derives entering h = headerSummaries entering h := by
        unfold headerValues
        dsimp only
        rw [hc]
      rw [he, hm.rooted.names]
    | some b =>
      obtain ⟨_, _, _, _, _, cok⟩ := countedOk_of hl hf hc
      exact (headerValues_roots hd ha hc cok).1 y (hne b hc)
  · obtain ⟨sv, h1, h2⟩ := summaries_typed hl hw hf hv ht
    have h3 := hadds.kept.tyOf _ h2
    cases hc : h.counted with
    | none =>
      have he : headerValues σ derives entering h = headerSummaries entering h := by
        unfold headerValues
        dsimp only
        rw [hc]
      exact ⟨sv, by rw [he]; exact h1, h3⟩
    | some b =>
      obtain ⟨_, _, _, _, tl, cok⟩ := countedOk_of hl hf hc
      obtain ⟨_, k2, _, k4, k5, _⟩ := headerValues_roots hd ha hc cok
      by_cases hr : r = b.root
      · subst hr
        rw [cok.root ty (type_of_version w0 hv ht)]
        exact ⟨b.ver, k4, k5⟩
      · exact ⟨sv, (k2 r hr).trans h1, h3⟩
  · obtain ⟨_, _, k3, k4, k5, p, hp⟩ := headerValues_roots hd ha hc cok
    exact ⟨b.root, b.ver, p, p, k3, k4, k5, hp, hp, rfl⟩

/-- Two states that read the invariants' names as the entering state does,
and cover one arrival, give point frames that read each name alike. -/
theorem meets (hl : StateLaws σ) {entering : State σ} (hw : entering.WellFormed = true) {h : HeaderInfo}
    {nexts : List (State σ)} (hf : h.formedIn entering nexts = true) {a : ArrivalAt σ} {s t : State σ}
    {v w : SValuation} (hs : CoversUnder σ s a v) (ht : CoversUnder σ t a w)
    (ks : SameReads entering h nexts a s) (kt : SameReads entering h nexts a t)
    (as1 : s.bindingsApart (clauseNames h) = true) (as2 : t.bindingsApart (clauseNames h) = true) {y : String}
    (hy : y ∈ clauseNames h) (hconst : (∀ b, h.counted = some b → y ≠ b.name) → ∀ r,
      entering.names.lookup y = some r → entering.rootVer r = none → σ.constant y ≠ none) :
    Meets (pointFrame σ s v a) (pointFrame σ t w a) y := by
  rcases binder_cases h y with hb | ⟨b, hc, hyb⟩
  · have n1 := ks.names y hy hb
    have n2 := kt.names y hy hb
    cases hn : entering.names.lookup y with
    | none =>
      rw [hn] at n1 n2
      exact Or.inl ⟨point_none (Or.inl n1), point_none (Or.inl n2)⟩
    | some r =>
      rw [hn] at n1 n2
      cases hv : entering.rootVer r with
      | none =>
        have hk := hconst hb r hn hv
        exact Or.inl ⟨point_none (Or.inr ⟨r, n1, rootVer_none as1 hy n1 hk⟩),
          point_none (Or.inr ⟨r, n2, rootVer_none as2 hy n2 hk⟩)⟩
      | some ev =>
        obtain ⟨ty, hty⟩ := root_typed (wellFormed_iff.1 hw) hv
        obtain ⟨v1, q1, q2⟩ := ks.typed r ev ty hv hty
        obtain ⟨v2, q3, q4⟩ := kt.typed r ev ty hv hty
        obtain ⟨p, hp, _, l1⟩ := point_lookup hs n1 q1 q2
        obtain ⟨p', hp', _, l2⟩ := point_lookup ht n2 q3 q4
        obtain rfl := Option.some.inj (hp.symm.trans hp')
        cases hg : a.store.get? p with
        | none =>
          rw [hg] at l1 l2
          exact Or.inl ⟨l1, l2⟩
        | some hd =>
          rw [hg] at l1 l2
          exact Or.inr ⟨_, _, l1, l2, rfl, rfl, Or.inl rfl⟩
  · subst hyb
    obtain ⟨rl, ru, vl, vu, tl, cok⟩ := countedOk_of hl hf hc
    obtain ⟨r1, v1, p1, q, n1, q1, q2, hp1, hq, g1⟩ := ks.binder b rl ru vl vu tl hc cok
    obtain ⟨r2, v2, p2, q', n2, q3, q4, hp2, hq', g2⟩ := kt.binder b rl ru vl vu tl hc cok
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    obtain ⟨p, hp, ty1, l1⟩ := point_lookup hs n1 q1 q2
    obtain rfl := Option.some.inj (hp1.symm.trans hp)
    obtain ⟨p', hp', _, l2⟩ := point_lookup ht n2 q3 q4
    obtain rfl := Option.some.inj (hp2.symm.trans hp')
    rw [g2] at l2
    rw [g1] at l1 ty1
    cases hg : a.store.get? q with
    | none =>
      rw [hg] at l1 l2
      exact Or.inl ⟨l1, l2⟩
    | some hd =>
      rw [hg] at l1 l2
      obtain ⟨bits, sg, z, hz⟩ := int_of_range cok.range (ty1 hd hg)
      exact Or.inr ⟨_, _, l1, l2, rfl, rfl, Or.inr ⟨_, hz⟩⟩

/-- At every arrival at the header, the names its invariants read hold values
under the header's state, and each invariant holds in the header's point
frame. -/
theorem invariants_hold {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives)
    {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v w : SValuation} (ha : ArrivesAtHeader σ entering h nexts input a v)
    (hapart : (headerValues σ derives entering h).bindingsApart (clauseNames h) = true)
    (hr : headerRejection derives h entering nexts = none)
    (hc : CoversUnder σ (headerValues σ derives entering h) a w) :
    HeldAt σ (headerValues σ derives entering h) a (clauseNames h) ∧
      ∀ s ∈ h.stated, s.scoped = true →
        Holds σ.toRelSetting (pointFrame σ (headerValues σ derives entering h) w a) s := by
  obtain ⟨hl, hw, _, hf, _, harr⟩ := id ha
  obtain ⟨st, B⟩ := inputBatch ha hr
  have wfH := (headerValues_wf hl derives (wellFormed_iff.1 hw) (headerOk_of hf)).2
  have hM : ∀ y ∈ clauseNames h, Meets (pointFrame σ st v a) (pointFrame σ (headerValues σ derives entering h) w a) y :=
    fun y hy => meets hl hw hf B.covers hc B.same (headerValues_same hd ha) B.apart hapart hy
      (headerArrival_constant hw harr y hy)
  refine ⟨?_, fun s hs hsc => ?_⟩
  · unfold HeldAt heldAt
    rw [List.all_eq_true]
    intro x hx
    cases hn : (headerValues σ derives entering h).names.lookup x with
    | none => rfl
    | some r =>
      dsimp only
      cases hv : (headerValues σ derives entering h).rootVer r with
      | none => cases a.place r <;> rfl
      | some ver =>
        obtain ⟨ty, hty⟩ := root_typed wfH hv
        obtain ⟨p, hp, _, hlk⟩ := point_lookup hc hn hv hty
        rw [hp]
        dsimp only
        cases hg : a.store.get? p with
        | some hd => rfl
        | none =>
          exfalso
          rw [hg] at hlk
          have hlk' : (pointFrame σ (headerValues σ derives entering h) w a).lookup x = none := hlk
          have hno : (pointFrame σ st v a).lookup x = none := by
            rcases hM x hx with ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩
            · exact h1
            · rw [hlk'] at h2
              cases h2
          exact reads_constant rfl B.reads hx hno
            (constant_none_of_bindingsApart hapart x (name_mem_valueReads hx hn hv))
  · have hin : ∀ y ∈ s.names, y ∈ clauseNames h := fun y hy =>
      List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, hy⟩)
    obtain ⟨j, hj⟩ := owedFrom_holds (k := .headerInvariant) h.stated 0 hs
    have hreads : frameReads σ (reroot (pointFrame σ (headerValues σ derives entering h) w a) (pointFrame σ st v a))
        (Obligation.holds .headerInvariant j s none).rootReads = true := by
      refine List.all_eq_true.2 fun t ht => ?_
      exact readHolds_reroot (B.reads s hs t ht)
    have hhold : Holds σ.toRelSetting
        (reroot (pointFrame σ (headerValues σ derives entering h) w a) (pointFrame σ st v a)) s :=
      hd st (.holds .headerInvariant j s none) _ v (B.derived _ hj)
        (models_reroot _ (coversUnder_models B.covers)) hreads
        (frameSources_reroot (frameSources_of_covers B.covers fun u hu =>
          B.sources u (List.mem_flatMap.2 ⟨s, hs, hu⟩)))
        (constantsInStore_stores (headerArrival_folds harr) rfl rfl)
    exact (holds_roots _ (pointFrame σ (headerValues σ derives entering h) w a).roots s
      (statedAgree_of_names _ _ s hsc fun y hy => reroot_meets (hM y (hin y hy)))).1 hhold

end HeaderInvariants
end StateProof

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderInvariants

/-- Keep the supplied invariant inputs and the selected single values
before the header is extended by measure facts. -/
theorem StateProof.header_invariant_inputs :
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (input : State σ) (a : ArrivalAt σ) (v w : SValuation)
    (out : SValuation → Prop),
    DerivesSound σ derives → ArrivesAtHeader σ entering h nexts input a v →
    (headerValues σ derives entering h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true →
    headerRejection derives h entering nexts = none →
    ReadsAvailable σ (headerValues σ derives entering h) a h.stated (FromHeader entering input h a out) →
    FromHeader entering input h a out w →
    CoversUnder σ (headerValues σ derives entering h) a w →
    let st := headerValues σ derives entering h
    let pair := st.valuesFor (clauseNames h) (fun _ => none) (some (h.stated.flatMap Stated.readUses))
    let after := w.supply (pair.2.batch σ (pointFrame σ st w a))
    CoversUnder σ (header σ derives entering h) a after ∧ KeepsHeaderValues σ entering h w after ∧
      KeepsInputs st w after ∧
      (∀ u ∈ h.stated.flatMap Stated.readUses, ∀ b y,
        u.selection = some b → u.mapped pair.2 = some y → pair.2.length u.root = none →
        PointValues.SelectedBases st w u.root → ∃ x ty, Holds1 (header σ derives entering h) after y x ty ∧ typedHeld σ (.owned x) ty = true) := by
  intro σ derives entering h nexts input a v w out hd ha hapart hr hav hfrom hc
  obtain ⟨hl, hw, _, hf, _⟩ := id ha
  have w0 := wellFormed_iff.1 hw
  have hm := headerSummaries_made hl w0 (headerOk_of hf)
  obtain ⟨hadds, wfH⟩ := headerValues_wf hl derives w0 (headerOk_of hf)
  obtain ⟨hheld, hhold⟩ := invariants_hold hd ha hapart hr hc
  have hsrc := hav.2 w hfrom hc
  have hQ := valuesFor_inv hl wfH (clauseNames h) (fun _ => none) (some (h.stated.flatMap Stated.readUses))
  generalize hv : (headerValues σ derives entering h).valuesFor (clauseNames h) (fun _ => none)
    (some (h.stated.flatMap Stated.readUses)) = r at hQ
  obtain ⟨t, m⟩ := r
  have hlook : ∀ x, (headerValues σ derives entering h).has x = true →
      (m.batch σ (pointFrame σ (headerValues σ derives entering h) w a)).lookup x = none :=
    fun x hx => batch_fresh _ hQ.new hx
  have hfresh : ∀ n ∈ (headerValues σ derives entering h).nodes,
      (m.batch σ (pointFrame σ (headerValues σ derives entering h) w a)).lookup n.name = none :=
    fun n hn => hlook _ (has_of_mem hn)
  obtain ⟨hc1, hown⟩ := prepare_inputs m hc hfresh
  obtain ⟨hct, _, _, hagree, selected⟩ := PointValues.covered_with_selections hl wfH.wellFormed (fun _ _ h => by cases h) hc1 hheld
    (Piece11.readSources_supply _ hfresh (fun _ hu => hu) hsrc) hv hown
  have hstep : ∀ s ∈ h.stated, ∀ body, s.checkedValues σ m [] = some body →
      Holds σ.toRelSetting (frameOf σ t (evalAll σ (w.supply (m.batch σ
        (pointFrame σ (headerValues σ derives entering h) w a))) t) a.entry a.store a.history) body := by
    intro s hs body hb
    obtain ⟨ctx, k, hsf⟩ := hav.1 s hs
    refine (readMapMeans σ ctx k m s body [] _ _ hl (Or.inl hsf) hb
      (hagree s body [] (fun u hu => List.mem_flatMap.2 ⟨s, hs, hu⟩) hb)).1 ?_
    rw [pointFrame_supply w _ a _ hfresh]
    exact hhold s hs (scoped_of_checked hb)
  have hadd := addClauses_covers (src := .header) (by decide) (fun i => s!"{h.name} invariant {i}") h.stated hstep t
    ⟨rfl, hct⟩
  have hkept : ∀ x, (headerSummaries entering h).has x = true → (headerValues σ derives entering h).has x = true :=
    fun _ hx => hadds.kept.has hx
  have nodes : (header σ derives entering h).nodes = t.nodes ∧
      CoversUnder σ (header σ derives entering h) a
        (w.supply (m.batch σ (pointFrame σ (headerValues σ derives entering h) w a))) := by
    unfold header
    dsimp only
    rw [ite_eq_left (List.all_eq_true.2 (batch_derived hr _ List.mem_cons_self))]
    have hv' : (headerValues σ derives entering h).valuesFor
        ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
        (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses)) = (t, m) := hv
    rw [hv']
    exact hadd
  dsimp only
  rw [hv]
  refine ⟨nodes.2, ?_, ?_, ?_⟩
  · unfold KeepsHeaderValues
    refine ⟨evalAll_supply w entering _ fun n hn => hlook _ (hkept _ (hm.rooted.adds.kept.has (has_of_mem hn))),
      evalAll_supply w _ _ fun n hn => hlook _ (hkept _ (has_of_mem hn)), fun x hx => ?_⟩
    simp [SValuation.supply, hlook x (hkept x hx)]

  · intro n _
    rw [evalAll_supply w _ _ hfresh]
  · intro u hu b y sel mapped len bases
    have supplied := bases
    unfold PointValues.SelectedBases at supplied
    obtain ⟨x, ty, held, typed⟩ := selected u hu b y sel mapped len (by
      unfold PointValues.SelectedBases
      rw [evalAll_supply w _ _ hfresh]
      exact supplied)
    refine ⟨x, ty, ⟨?_, ?_⟩, typed⟩
    · rw [nodes.1]
      exact held.node
    · rw [evalAll_of_nodes _ nodes.1]
      exact held.content

/-- STATE-5's invariants: the header's state with the invariants covers each
arrival its values cover. -/
theorem headerInvariantsCovered : HeaderInvariantsCovered := by
  intro σ derives entering h nexts input a v w out hd ha hapart hr hav hfrom hc
  have result := StateProof.header_invariant_inputs σ derives entering h nexts input a v w out
    hd ha hapart hr hav hfrom hc
  exact ⟨_, result.1, result.2.1⟩

end Kernel
