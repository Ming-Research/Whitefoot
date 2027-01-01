module

public import Whitefoot.ObligationProblem.ValuesProof
public import Whitefoot.ObligationProblem.CountReads
public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.ValuesFor

/-!
# A read through a reference parameter that has a value

`heldType` follows a read below the referent of a reference that leads to one
place, or to a range of elements. In a frame whose reads are sourced
(`CountedSources`) that place holds a value of the referent's type, each element
of the range one of the element type, and each field, and each element at an offset
inside the length, is a value of its own type there (`heldType_held`). So what
`heldFacts` states of such a read holds (`heldFacts_true`).

Where a clause reads a range only by its length, nothing is known of its
elements (`Backed`). The questions made from such a clause read none
(`CountReads.lean`), so each clause that is known here comes with that its
uses are kept (`Known`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open StateProof ReadMapProof PointReads

variable {σ : StateSetting}

/-! ## The tuples of binders -/

section Tuples

variable {τ : RelSetting}

theorem eachTuple_and {P Q : RelFrame τ → Prop} : ∀ (bs : List Binder) (f : RelFrame τ), eachTuple τ P f bs →
    eachTuple τ Q f bs → eachTuple τ (fun g => P g ∧ Q g) f bs
  | [], _, h, h' => ⟨h, h'⟩
  | _ :: bs, _, ⟨lo, hi, h1, h2, h3⟩, ⟨lo', hi', h1', h2', h3'⟩ => by
    rw [h1] at h1'
    rw [h2] at h2'
    cases h1'
    cases h2'
    exact ⟨lo, hi, h1, h2, fun z h4 h5 => eachTuple_and bs _ (h3 z h4 h5) (h3' z h4 h5)⟩

/-- The frame of a tuple is the frame it is taken in but for the variables. -/
theorem eachTuple_frame : ∀ (bs : List Binder) (f : RelFrame τ), eachTuple τ (fun _ => True) f bs →
    eachTuple τ (fun g => g = { f with bound := g.bound } ∧
      ∀ x, (bs.any fun b => b.var == x) = false → List.lookup x g.bound = List.lookup x f.bound) f bs
  | [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | b :: bs, f, ⟨lo, hi, h1, h2, h3⟩ =>
    ⟨lo, hi, h1, h2, fun z h4 h5 => eachTuple_mono (fun g hg => ⟨hg.1, fun x hx => by
      rw [List.any_cons, Bool.or_eq_false_iff] at hx
      have hne : (x == b.var) = false :=
        beq_eq_false_iff_ne.2 fun he => beq_eq_false_iff_ne.1 hx.1 he.symm
      refine (hg.2 x hx.2).trans ?_
      show List.lookup x ((b.var, z) :: f.bound) = _
      rw [List.lookup_cons, hne]⟩) bs _ (eachTuple_frame bs _ (h3 z h4 h5))⟩

theorem underBinders_all {P : RelFrame τ → Prop} (h : ∀ g, P g) : ∀ (bs : List Binder) (f : RelFrame τ),
    underBinders τ P f bs
  | [], f => h f
  | _ :: bs, _ => fun _ _ _ _ _ _ _ => underBinders_all h bs _

/-- What holds at each tuple of some binders at which guards hold. -/
def InScope (f : RelFrame τ) (bs : List Binder) (gs : List Rel) (P : RelFrame τ → Prop) : Prop :=
  eachTuple τ (fun g => (∀ x ∈ gs, evalRel τ g x = some true) → P g) f bs

theorem InScope.mono {f : RelFrame τ} {bs : List Binder} {gs : List Rel} {P Q : RelFrame τ → Prop}
    (h : InScope f bs gs P) (hpq : ∀ g, P g → Q g) : InScope f bs gs Q :=
  eachTuple_mono (P := fun g => (∀ x ∈ gs, evalRel τ g x = some true) → P g)
    (Q := fun g => (∀ x ∈ gs, evalRel τ g x = some true) → Q g) (fun g hg hx => hpq g (hg hx)) _ _ h

theorem InScope.and {f : RelFrame τ} {bs : List Binder} {gs : List Rel} {P Q : RelFrame τ → Prop}
    (h : InScope f bs gs P) (h' : InScope f bs gs Q) : InScope f bs gs fun g => P g ∧ Q g :=
  eachTuple_mono (fun _ hg hx => ⟨hg.1 hx, hg.2 hx⟩) _ _ (eachTuple_and _ _ h h')

theorem InScope.of_all {f : RelFrame τ} {bs : List Binder} {gs : List Rel} {P : RelFrame τ → Prop}
    (hb : eachTuple τ (fun _ => True) f bs) (h : ∀ g, P g) : InScope f bs gs P :=
  eachTuple_mono (Q := fun g => (∀ x ∈ gs, evalRel τ g x = some true) → P g) (fun g _ _ => h g) _ _ hb

theorem inScope_true {f : RelFrame τ} {bs : List Binder} {gs : List Rel} {r : Rel}
    (h : StatedOwed τ f (inScope bs gs r)) : InScope f bs gs fun g => evalRel τ g r = some true := by
  unfold inScope at h
  split at h
  · next he =>
    rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact fun _ => h
  · exact eachTuple_mono (fun g hg hx => hg r (List.mem_singleton.2 rfl) hx) _ _ h

theorem knownAt_owed {f : RelFrame τ} {bs : List Binder} {gs rs : List Rel}
    (h : InScope f bs gs fun g => ∀ r ∈ rs, evalRel τ g r = some true) :
    ∀ s ∈ knownAt bs gs rs, StatedOwed τ f s := by
  intro s hs
  unfold knownAt at hs
  split at hs
  · next he =>
    rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact h (fun _ hx => by cases hx) r hr
  · split at hs
    · cases hs
    · rw [List.mem_singleton.1 hs]
      exact eachTuple_mono (fun g hg r hr hx => hg hx r hr) _ _ h

end Tuples

/-! ## The reads of the added questions -/

theorem typedHeld_of (laws : StateLaws σ) {w : Owned} {ty : σ.Ty} (h : σ.typed w ty = true) :
    typedHeld σ (.owned w) ty = true := by
  unfold typedHeld
  rw [Bool.and_eq_true]
  refine ⟨?_, h⟩
  unfold inTypeRange
  cases hr : σ.range ty with
  | some q =>
    obtain ⟨lo, hi⟩ := q
    obtain ⟨b, s, z, rfl, h1, h2⟩ := laws.ranges w ty lo hi h hr
    simp [h1, h2]
  | none =>
    cases hv : σ.variants ty with
    | none => rfl
    | some vs =>
      obtain ⟨hp, t, ps, rfl, h1⟩ := laws.variants w ty vs h hv
      cases vs with
      | nil => rfl
      | cons x xs => simpa using h1

theorem typedHeld_typed {w : Owned} {ty : σ.Ty} (h : typedHeld σ (.owned w) ty = true) : σ.typed w ty = true := by
  unfold typedHeld at h
  exact (Bool.and_eq_true_iff.1 h).2

/-- A term's steps from a value of a type list only what is typed: a measure
is an integer, a part the read ends at is a value of its own type, and each part
on the way is a support. -/
theorem read_typed (laws : StateLaws σ) : ∀ (o : ObservationPath), (∀ s ∈ o, TermStep s = true) →
    ∀ (base : Path) (ty : σ.Ty) (w : Option Owned), (∀ x, w = some x → σ.typed x ty = true) →
      w.isSome = true →
      (observePath σ (fun _ => none) o base ty w false).all (fun p => p.support || p.typed) = true
  | [], _, base, ty, w, hw, hs => by
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hs
    have h1 := typedHeld_of laws (hw x rfl)
    simp [observePath, h1]
  | s :: o, hs, base, ty, w, hw, hsome => by
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hsome
    have hx := hw x rfl
    have h0 := hs s List.mem_cons_self
    -- what lies at a part a step reaches is there, and a value of its type
    have below : ∀ (pt : Path) (el : σ.Ty) (b : Path), s.part σ x ty = some (pt, el) →
        (observePath σ (fun _ => none) o b el ((some x).bind fun a => a.at? pt) false).all
          (fun p => p.support || p.typed) = true := fun pt el b hp =>
      read_typed laws o (fun y hy => hs y (List.mem_cons_of_mem _ hy)) b el _
        (fun y hy => part_typed laws hx hp hy) (laws.part_present ty el x s pt hx hp)
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none _ _ _ _ _ _ _ hf]
        rfl
      | some e =>
        obtain ⟨k, el⟩ := e
        rw [step_field _ _ _ _ _ _ _ _ _ hf]
        exact below [k] el _ (by simp only [ObservationStep.part, hf, Option.map_some])
    | payload v f =>
      rw [step_payload, List.all_cons, Bool.and_eq_true]
      refine ⟨rfl, ?_⟩
      split
      · next vs k el hvs hf =>
        split
        · next hc =>
          refine below [k] el _ ?_
          simp only [ObservationStep.part, hvs, hf]
          exact ite_eq_left hc
        · rfl
      · rfl
    | index z =>
      rw [Frozen.index_form, List.all_append, List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨List.all_eq_true.2 fun p hp => ?_, rfl, ?_⟩
      · simp only [(Frozen.wordsAt_words base ty (some x) z false p hp).2.1, Bool.true_or]
      · unfold Frozen.belowAt
        split
        · next k el hk he =>
          have hslot : σ.slot ty x z = some k := by
            unfold Frozen.elementSlot at hk
            rw [he] at hk
            exact hk
          exact below (σ.toRelSetting.slotPath ty k) el _ (by simp only [ObservationStep.part, he, hslot])
        · rfl
    | measure m' =>
      rw [step_measure, List.all_append, Bool.and_eq_true]
      refine ⟨List.all_eq_true.2 fun p hp => ?_, by simp⟩
      simp only [(Frozen.layoutWords_words base ty (some x) _ false p hp).2.1, Bool.true_or]
    | missing =>
      rw [observe_missing]
      rfl
    | every => cases h0
    | group _ => cases h0

/-- An observation that begins with no field and no payload. -/
def RunStart : ObservationPath → Prop
  | .field _ :: _ | .payload _ _ :: _ => False
  | _ => True

theorem RunStart.append {o : ObservationPath} (h : RunStart o) (hne : o ≠ []) (x : ObservationPath) :
    RunStart (o ++ x) := by
  cases o with
  | nil => exact absurd rfl hne
  | cons s o => cases s <;> first | exact h | trivial

theorem observation_ne {pos : Term → ObservationStep} {t : Term} (h : ∀ u, t = .deref u → False) :
    t.observation pos ≠ [] := by
  cases t with
  | deref u => exact fun _ => h u rfl
  | _ => simp [Term.observation]

/-- A term that enters a range begins at an element of it or at its length. -/
theorem enters_start {pos : Term → ObservationStep} (hpos : ∀ i, RunStart [pos i]) :
    ∀ t : Term, entersRun t = true → RunStart (t.observation pos)
  | .field t f, h => by
    unfold entersRun at h
    split at h
    · cases h
    · next hne =>
      exact (enters_start hpos t h).append (observation_ne fun u hu => hne u hu) [.field f]
  | .payload t v f, h => by
    unfold entersRun at h
    split at h
    · cases h
    · next hne =>
      exact (enters_start hpos t h).append (observation_ne fun u hu => hne u hu) [.payload v f]
  | .index t i, h => by
    unfold entersRun at h
    have ih := enters_start hpos t h
    show RunStart (t.observation pos ++ [pos i])
    by_cases hn : t.observation pos = []
    · rw [hn]
      exact hpos i
    · exact ih.append hn _
  | .measure t m, h => by
    unfold entersRun at h
    have ih := enters_start hpos t h
    show RunStart (t.observation pos ++ [.measure m])
    by_cases hn : t.observation pos = []
    · rw [hn]
      trivial
    · exact ih.append hn _
  | .deref _, _ => trivial
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name _, _ => trivial
  | .entry _, _ => trivial
  | .row .., _ => trivial
  | .add .., _ => trivial
  | .sub .., _ => trivial
  | .mul .., _ => trivial

/-- The same of the steps from a range whose elements hold values of the
element type. -/
theorem run_typed (laws : StateLaws σ) {S : Store} {es : List Place} {ty : σ.Ty} (he : ElementsHeld σ S ty es)
    (o : ObservationPath) (hs : ∀ s ∈ o, TermStep s = true) (hr : RunStart o) :
    (observePath σ (fun _ => none) o [] ty (some (projectRange S es)) true).all
      (fun p => p.support || p.typed) = true := by
  obtain ⟨el, hel, hh⟩ := he
  have typed : ∀ i x, (projectRange S es).at? [i] = some x → typedHeld σ (.owned x) el = true := by
    intro i x hx
    rw [projectRange_at] at hx
    obtain ⟨p, hp, hx⟩ := rel_bind_some hx
    rw [List.append_nil] at hx
    have hx' : ownedAt S p = some x := hx
    obtain ⟨w, hw, ht⟩ := hh p (List.mem_of_getElem? hp)
    rw [hw] at hx'
    cases hx'
    exact ht
  cases o with
  | nil =>
    have h0 : observePath σ (fun _ => none) [] [] ty (some (projectRange S es)) true =
        (List.range (projectRange S es).partCount).map fun i =>
          { path := [] ++ [i], value := (projectRange S es).at? [i],
            typed := ((projectRange S es).at? [i]).all fun x => typedHeld σ (.owned x) el } := by
      rw [observePath] <;> first | exact hel | rfl
    rw [h0]
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, Bool.or_eq_true]
    refine fun i _ => Or.inr ?_
    cases hx : (projectRange S es).at? [i] with
    | none => rfl
    | some x => exact typed i x hx
  | cons s o =>
    cases s with
    | field _ => exact False.elim hr
    | payload _ _ => exact False.elim hr
    | every => cases hs _ List.mem_cons_self
    | group _ => cases hs _ List.mem_cons_self
    | missing =>
      rw [observe_missing]
      rfl
    | measure m =>
      rw [step_length]
      rfl
    | index z =>
      rw [Frozen.index_form, List.all_append, List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨List.all_eq_true.2 fun p hp => ?_, rfl, ?_⟩
      · simp only [(Frozen.wordsAt_words [] ty (some (projectRange S es)) z true p hp).2.1, Bool.true_or]
      · unfold Frozen.belowAt
        split
        · next k el' hk he' =>
          rw [hel] at he'
          cases he'
          have hslot : (if 0 ≤ z ∧ z.toNat < (projectRange S es).partCount then some z.toNat else none) = some k := by
            unfold Frozen.elementSlot at hk
            rw [hel] at hk
            exact hk
          split at hslot
          · next hz =>
            cases hslot
            rw [projectRange_count] at hz
            obtain ⟨w, hw, _⟩ := hh (es[z.toNat]'hz.2) (List.getElem_mem hz.2)
            have hat : (projectRange S es).at? [z.toNat] = some w := by
              rw [projectRange_at, List.getElem?_eq_getElem hz.2, Option.bind_some, List.append_nil]
              exact hw
            refine read_typed laws o (fun y hy => hs y (List.mem_cons_of_mem _ hy)) _ el _
              (fun x hx => typedHeld_typed (typed _ x hx)) ?_
            show ((projectRange S es).at? [z.toNat]).isSome = true
            rw [hat]
            rfl
          · cases hslot
        · rfl

section Frame

variable {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation} {us : List ReadUse}

/-- Some read of the clauses finds what a parameter leads to at a version in
the frame: more is there than its length. -/
def Backed (f : RelFrame σ.toRelSetting) (us : List ReadUse) (x : String) (a : Bool) : Prop :=
  ∃ u ∈ us, u.root = x ∧ u.selection = some a ∧ u.available σ f

theorem heldReferent_use {run : Bool} {x : String} {a : Bool} {ty : σ.Ty} (h : heldReferent run st us x a = some ty) :
    ∃ u ∈ us, u.root = x ∧ u.selection = some a := by
  unfold heldReferent at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨u, hu, hux⟩ := List.any_eq_true.1 hc.2
    rw [Bool.and_eq_true] at hux
    exact ⟨u, hu, beq_iff_eq.1 hux.1, beq_iff_eq.1 hux.2⟩
  · cases h

/-- A reference `heldReferent` finds leads in the frame to a value of the
type, or to elements that hold values of its element type, and is sourced. A
range is asked to be backed: a clause may read no more than its length. -/
theorem heldReferent_held (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {run : Bool} {x : String}
    {a : Bool} {ty : σ.Ty} (h : heldReferent run st us x a = some ty) (real : run = true → Backed f us x a) :
    Backed f us x a ∧ ∃ e w, f.lookup x = some e ∧ σ.refValid f.history e.root = true ∧ σ.referent e.ty = some ty ∧
      captureContents (if a then f.entry else f.now) e.held = some w ∧
      (match e.held with
       | .ref _ _ => run = false ∧ typedHeld σ (.owned w) ty = true
       | .range b es _ => run = true ∧ es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
          ElementsHeld σ (if a then f.entry else f.now) ty es ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False) ∧
      ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver → st.readsTarget ver = true →
        ∃ e ty, f.lookup x = some e ∧ σ.referent e.ty = some ty ∧
          SelectedSource σ st v (if a then f.entry else f.now) ver e.held ty := by
  unfold heldReferent at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨u, hu, hux⟩ := List.any_eq_true.1 hc.2
    rw [Bool.and_eq_true] at hux
    have hroot : u.root = x := beq_iff_eq.1 hux.1
    have hsel : u.selection = some a := beq_iff_eq.1 hux.2
    split at h
    · next ver hver =>
      split at h
      · next hrt =>
        rw [Bool.and_eq_true] at hrt
        obtain ⟨r, hr, hrv⟩ := rel_bind_some hver
        have hs' := (hsrc.2 u hu).2 a hsel
        rw [hroot] at hs'
        obtain ⟨e, _, h1, _, tg, hft, hat⟩ := hs' r ver hr hrv hrt.1
        -- the reference holds a range just where its target is a run
        have htg : tg ∈ (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) := by
          rw [hft]
          exact List.mem_singleton.2 rfl
        have hrun : tg.capture.isRun = run :=
          beq_iff_eq.1 (List.all_eq_true.1 hrt.2 tg (List.mem_filter.1 htg).1)
        obtain ⟨_, _, _, _, _, _, _, hS⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
          (tyOf := st.tyOf) hat (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
        have hkind := kind_of_source hS
        have backed : Backed f us x a := by
          rcases (hsrc.2 u hu).1 with av | ⟨⟨_, e', _, b, es, ks, _, _, found, _, _, _, held, _⟩, _⟩
          · exact ⟨u, hu, hroot, hsel, av⟩
          · rw [hroot, h1] at found
            have same : e = e' := Option.some.inj found
            exact real (hrun.symm.trans (hkind.2 ⟨b, es, ks, same ▸ held⟩))
        obtain ⟨u', _, hroot', hsel', hav⟩ := id backed
        unfold ReadUse.available at hav
        rw [hsel'] at hav
        obtain ⟨e', ty1, w, h1', h2, h3, h4, h5, _⟩ := hav
        rw [hroot', h1] at h1'
        have same : e = e' := Option.some.inj h1'
        subst same
        -- the type the state gives the reference is the frame's
        have hety : st.tyOf ver = some e.ty := by
          have hmem : e ∈ f.roots := List.mem_of_find?_eq_some h1
          have hname : e.name = x := by simpa using List.find?_some h1
          obtain ⟨r', ver', g1, g2, _, g4⟩ := hm.2.2.1 e hmem
          rw [hname, hr] at g1
          cases g1
          have g2' : st.rootVer r = some ver' := g2
          rw [hrv] at g2'
          cases g2'
          exact g4
        rw [hety] at h
        have hty : ty1 = ty := Option.some.inj (h3.symm.trans h)
        subst hty
        refine ⟨backed, e, w, h1, h2, h3, h4, ?_, hs'⟩
        cases hh : e.held with
        | owned _ =>
          rw [hh] at h5
          exact h5.elim
        | ref p ks =>
          rw [hh] at h5 hkind
          refine ⟨?_, h5⟩
          rw [← hrun]
          cases hr' : tg.capture.isRun with
          | false => rfl
          | true =>
            obtain ⟨_, _, _, hc'⟩ := hkind.1 hr'
            cases hc'
        | range b es ks =>
          rw [hh] at h5 hkind
          exact ⟨hrun.symm.trans (hkind.2 ⟨b, es, ks, rfl⟩), h5⟩
      · cases h
    · cases h
  · cases h

/-- `heldReferent_held` of one place. -/
theorem plainReferent_held (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {x : String} {a : Bool}
    {ty : σ.Ty} (h : heldReferent false st us x a = some ty) :
    Backed f us x a ∧ ∃ e w p ks, f.lookup x = some e ∧ σ.refValid f.history e.root = true ∧ σ.referent e.ty = some ty ∧
      e.held = .ref p ks ∧ ownedAt (if a then f.entry else f.now) p = some w ∧
      typedHeld σ (.owned w) ty = true := by
  obtain ⟨back, e, w, h1, h2, h3, h4, h5, _⟩ := heldReferent_held hm hsrc h fun no => by cases no
  cases hh : e.held with
  | owned _ =>
    rw [hh] at h5
    exact h5.elim
  | ref p ks =>
    rw [hh] at h4 h5
    exact ⟨back, e, w, p, ks, h1, h2, h3, hh, h4, h5.2⟩
  | range b es ks =>
    rw [hh] at h5
    cases h5.1

/-- `heldReferent_held` of a range. -/
theorem runReferent_held (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {x : String} {a : Bool}
    {ty : σ.Ty} (h : heldReferent true st us x a = some ty) (back : Backed f us x a) :
    ∃ e b es ks, f.lookup x = some e ∧ σ.refValid f.history e.root = true ∧ σ.referent e.ty = some ty ∧
      e.held = .range b es ks ∧ ElementsHeld σ (if a then f.entry else f.now) ty es := by
  obtain ⟨_, e, w, h1, h2, h3, _, h5, _⟩ := heldReferent_held hm hsrc h fun _ => back
  cases hh : e.held with
  | owned _ =>
    rw [hh] at h5
    exact h5.elim
  | ref p ks =>
    rw [hh] at h5
    cases h5.1
  | range b es ks =>
    rw [hh] at h5
    exact ⟨e, b, es, ks, h1, h2, h3, hh, h5.2.2.2.1⟩

/-- A read that begins where an available one does is available, where a range
admits it. -/
theorem available_along (laws : StateLaws σ) {b u : ReadUse} (hroot : b.root = u.root)
    (hsel : b.selection = u.selection) (hent : entersRun u.term = true) (h : b.available σ f) : u.available σ f := by
  unfold ReadUse.available at h ⊢
  rw [hroot, hsel] at h
  cases hs : u.selection with
  | none =>
    rw [hs] at h
    exact h
  | some a =>
    rw [hs] at h
    obtain ⟨e, ty, w, h1, h2, h3, h4, h5, _⟩ := h
    have steps : ∀ g : RelFrame σ.toRelSetting, ∀ s ∈ u.term.observation (fun i =>
        ((evalInt σ.toRelSetting g i).map ObservationStep.index).getD .missing), TermStep s = true :=
      fun g => Frozen.obs_steps _ (fun i => by
        show TermStep (((evalInt σ.toRelSetting g i).map ObservationStep.index).getD .missing) = true
        cases evalInt σ.toRelSetting g i <;> rfl) u.term
    refine ⟨e, ty, w, h1, h2, h3, h4, h5, ?_⟩
    cases hh : e.held with
    | owned _ =>
      rw [hh] at h5
      exact h5.elim
    | ref p ks =>
      rw [hh] at h5
      exact underBinders_all (fun g => read_typed laws _ (steps g) [] ty (some w)
        (fun x hx => by cases hx; exact typedHeld_typed h5) rfl) _ _
    | range b es ks =>
      rw [hh] at h4 h5
      cases h4
      exact underBinders_all (fun g => run_typed laws h5.2.2.1 _ (steps g) (enters_start (fun i => by
        show RunStart [((evalInt σ.toRelSetting g i).map ObservationStep.index).getD .missing]
        cases evalInt σ.toRelSetting g i <;> trivial) u.term hent)) _ _

/-- A read that enters a reference `heldReferent` finds is available, and its
reference points where the state records. -/
theorem backed_ok (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {u : ReadUse}
    {a : Bool} (hsel : u.selection = some a) {run : Bool} {ty : σ.Ty} (hty : heldReferent run st us u.root a = some ty)
    (hent : run = true → entersRun u.term = true) (back : Backed f us u.root a) :
    u.available σ f ∧ ∀ atEntry, u.selection = some atEntry → ∀ r ver,
      st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
      ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
        SelectedSource σ st v (if atEntry then f.entry else f.now) ver e.held ty := by
  obtain ⟨_, e, w, h1, h2, h3, h4, h5, h6⟩ := heldReferent_held hm hsrc hty fun _ => back
  have steps : ∀ g : RelFrame σ.toRelSetting, ∀ s ∈ u.term.observation (fun i =>
      ((evalInt σ.toRelSetting g i).map ObservationStep.index).getD .missing), TermStep s = true :=
    fun g => Frozen.obs_steps _ (fun i => by
      show TermStep (((evalInt σ.toRelSetting g i).map ObservationStep.index).getD .missing) = true
      cases evalInt σ.toRelSetting g i <;> rfl) u.term
  refine ⟨?_, fun a' ha' => ?_⟩
  · unfold ReadUse.available
    rw [hsel]
    refine ⟨e, ty, w, h1, h2, h3, h4, ?_, ?_⟩
    · cases hh : e.held with
      | owned _ =>
        rw [hh] at h5
        exact h5.elim
      | ref p ks =>
        rw [hh] at h5
        exact h5.2
      | range b es ks =>
        rw [hh] at h5
        exact h5.2
    · cases hh : e.held with
      | owned _ =>
        rw [hh] at h5
        exact h5.elim
      | ref p ks =>
        rw [hh] at h5
        exact underBinders_all (fun g => read_typed laws _ (steps g) [] ty (some w)
          (fun x hx => by cases hx; exact typedHeld_typed h5.2) rfl) _ _
      | range b es ks =>
        rw [hh] at h4 h5
        cases h4
        exact underBinders_all (fun g => run_typed laws h5.2.2.2.1 _ (steps g) (enters_start (fun i => by
          show RunStart [((evalInt σ.toRelSetting g i).map ObservationStep.index).getD .missing]
          cases evalInt σ.toRelSetting g i <;> trivial) u.term (hent h5.1))) _ _
  · rw [hsel] at ha'
    cases ha'
    exact h6

theorem sourced_leads {u : ReadUse} (h : sourced st us u = true) : (∃ b ∈ us, u = b) ∨
    (entersRun u.term = true ∧ ∃ b ∈ us, b.root = u.root ∧ b.selection = u.selection) ∨
    ∃ a run ty, u.selection = some a ∧ heldReferent run st us u.root a = some ty ∧
      (run = true → entersRun u.term = true) := by
  unfold sourced at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨b, hb, hs⟩ := List.any_eq_true.1 h
    exact Or.inl ⟨b, hb, readUse_same_eq u b hs⟩
  · rw [Bool.and_eq_true] at h
    obtain ⟨b, hb, hs⟩ := List.any_eq_true.1 h.2
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hs
    exact Or.inr (Or.inl ⟨h.1, b, hb, hs.1, hs.2⟩)
  · split at h
    · next a hsel =>
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 h
        exact Or.inr (Or.inr ⟨a, false, ty, hsel, hty, fun h => by cases h⟩)
      · rw [Bool.and_eq_true] at h
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 h.2
        exact Or.inr (Or.inr ⟨a, true, ty, hsel, hty, fun _ => h.1⟩)
    · cases h

/-- A sourced read is available, and its reference points where the state
records. -/
theorem sourced_ok (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us) {u : ReadUse}
    (h : sourced st us u = true) : FrameSources σ st v f [u] := by
  refine ⟨hsrc.1, fun u' hu' => ?_⟩
  rw [List.mem_singleton.1 hu']
  rcases sourced_leads h with ⟨b, hb, rfl⟩ | ⟨ent, b, hb, hroot, hsb⟩ | ⟨a, run, ty, hsel, hty, hent⟩
  · exact hsrc.2 _ hb
  · obtain ⟨av, source⟩ := hsrc.2 b hb
    rw [hroot, hsb] at source
    exact ⟨available_along laws hroot hsb ent av, source⟩
  · obtain ⟨b, hb, hroot, hsb⟩ := heldReferent_use hty
    exact backed_ok laws hm hsrc.counted hsel hty hent ⟨b, hb, hroot, hsb, (hsrc.2 b hb).1⟩

/-- A sourced read whose use is kept is available or is a count, and its
reference points where the state records. -/
theorem sourced_counted (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {u : ReadUse} (h : sourced st us u = true) (kept : UseKept (Backed f us) u) : CountedSources σ st v f [u] := by
  refine ⟨hsrc.1, fun u' hu' => ?_⟩
  rw [List.mem_singleton.1 hu']
  rcases sourced_leads h with ⟨b, hb, rfl⟩ | ⟨ent, b, hb, hroot, hsb⟩ | ⟨a, run, ty, hsel, hty, hent⟩
  · exact hsrc.2 _ hb
  · obtain ⟨there, source⟩ := hsrc.2 b hb
    rw [hroot, hsb] at source
    rcases there with av | ⟨⟨a, e, tb, c, es, ks, hsa, _, found, rest⟩, valid⟩
    · exact ⟨Or.inl (available_along laws hroot hsb ent av), source⟩
    · have hsel : u.selection = some a := hsb.symm.trans hsa
      by_cases back : Backed f us u.root a
      · obtain ⟨b', _, hroot', hsel', av⟩ := back
        exact ⟨Or.inl (available_along laws hroot' (hsel'.trans hsel.symm) ent av), source⟩
      · have direct := (kept a hsel).resolve_left back
        rw [hroot] at found valid
        exact ⟨Or.inr ⟨⟨a, e, tb, c, es, ks, hsel, direct, found, rest⟩, valid⟩, source⟩
  · obtain ⟨b, hb, hroot, hsb⟩ := heldReferent_use hty
    by_cases back : Backed f us u.root a
    · have ok := backed_ok laws hm hsrc hsel hty hent back
      exact ⟨Or.inl ok.1, ok.2⟩
    · have direct := (kept a hsel).resolve_left back
      rcases (hsrc.2 b hb).1 with av | ⟨⟨_, e, tb, c, es, ks, _, _, found, rest⟩, valid⟩
      · exact absurd ⟨b, hb, hroot, hsb, av⟩ back
      · have source := (hsrc.2 b hb).2
        rw [hroot] at found source valid
        refine ⟨Or.inr ⟨⟨a, e, tb, c, es, ks, hsel, direct, found, rest⟩, valid⟩, fun a' ha' => ?_⟩
        rw [hsel] at ha'
        exact source a' (hsb.trans ha')

/-- What the clauses' own reads select is kept: a count reads no element. -/
theorem sources_kept (hsrc : CountedSources σ st v f us) : ∀ u ∈ us, UseKept (Backed f us) u := by
  intro u hu a ha
  rcases (hsrc.2 u hu).1 with av | ⟨⟨b, _, _, _, _, _, hb, direct, _⟩, _⟩
  · exact Or.inl ⟨u, hu, rfl, ha, av⟩
  · rw [ha] at hb
    cases hb
    exact Or.inr direct

/-! ## Values below the referent -/

/-- A read that reaches a place that holds a value of its type. -/
def PlaceHeld (f : RelFrame σ.toRelSetting) (t : Term) (ty : σ.Ty) : Prop :=
  evalVal σ.toRelSetting f t = relValueOf (readAt σ.toRelSetting f false t) ∧
    ∃ s q e w, readAt σ.toRelSetting f false t = some (.place s q, ty, e) ∧ ownedAt s q = some w ∧
      σ.typed w ty = true

theorem PlaceHeld.val {t : Term} {ty : σ.Ty} (h : PlaceHeld f t ty) :
    ∃ w, evalVal σ.toRelSetting f t = some (Val.ofOwned w) ∧ σ.typed w ty = true := by
  obtain ⟨hv, s, q, e, w, hr, ho, ht⟩ := h
  refine ⟨w, ?_, ht⟩
  rw [hv, hr]
  exact valueOf_of ((Frozen.place_value s q).trans ho)

theorem PlaceHeld.measure {t : Term} {ty : σ.Ty} (laws : StateLaws σ) (h : PlaceHeld f t ty) {m : String}
    (hm : σ.hasMeasure ty m = true) : ∃ z, evalVal σ.toRelSetting f (.measure t m) = some (.int z) := by
  obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := h
  obtain ⟨z, hz, _⟩ := laws.measure_present ty m w ht hm
  refine ⟨z, ?_⟩
  have h1 : (Cursor.place s q).measure σ.toRelSetting ty m = some z := by
    show (Cursor.place s q).value?.bind (σ.measure ty m) = some z
    rw [Frozen.place_value, ho]
    exact hz
  simp only [evalVal, hr, h1, Option.map_some]

theorem paired_true {t : Term} {x : Val} (h : evalVal σ.toRelSetting f t = some x) :
    evalRel σ.toRelSetting f (.paired t t) = some true := by
  cases x with
  | int z => simp [evalRel, h]
  | other w => simp [evalRel, h, same_refl w]

/-- A term that has a value of a type with variants holds one of them. -/
theorem variant_held (laws : StateLaws σ) {t : Term} {ty : σ.Ty} (h : PlaceHeld f t ty) {v : String}
    {vs : List String} (hvs : σ.variants ty = some (v :: vs)) :
    evalRel σ.toRelSetting f (vs.foldl (fun r w => .truth2 .bor r (.isV t false w)) (.isV t false v)) = some true := by
  obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := h
  obtain ⟨hp, tg, ps, rfl, hlt⟩ := laws.variants w ty (v :: vs) ht hvs
  have hval : (Cursor.place s q).value? = some (.agg hp tg ps) := (Frozen.place_value s q).trans ho
  have hrow : t.isRow = false := by
    cases t with
    | row _ _ _ => simp [readAt] at hr
    | _ => rfl
  have hatom : ∀ u k, indexIn u (v :: vs) = some k → evalRel σ.toRelSetting f (.isV t false u) = some (tg == k) := by
    intro u k hk
    rw [RelSubst.evalRel_isV _ t false u hrow]
    simp only [hr, Option.bind_some, RelSubst.isVOf, hvs, hval, hk, Owned.tag?, Bool.false_eq_true, ↓reduceIte]
  have hsome : ∀ u ∈ v :: vs, ∃ c, evalRel σ.toRelSetting f (.isV t false u) = some c := by
    intro u hu
    obtain ⟨k, hk⟩ := indexIn_of_mem (v :: vs) u hu
    exact ⟨_, hatom u k hk⟩
  obtain ⟨c0, hc0⟩ := hsome v List.mem_cons_self
  obtain ⟨c, hc, hb0, hws⟩ := evalRel_foldl_bor (fun u => Rel.isV t false u) vs _ c0 hc0
    (fun u hu => hsome u (List.mem_cons_of_mem _ hu))
  have htrue : evalRel σ.toRelSetting f (.isV t false (v :: vs)[tg]) = some true := by
    rw [hatom _ tg (indexIn_getElem (v :: vs) (laws.variants_distinct ty _ hvs) tg hlt), beq_self_eq_true]
  have hct : c = true := by
    rcases List.mem_cons.1 (List.getElem_mem hlt) with heq | hin
    · rw [heq, hc0] at htrue
      cases htrue
      exact hb0 rfl
    · exact hws _ hin htrue
  rw [hct] at hc
  exact hc

/-- What a term that has a value of a type states of it holds. -/
theorem heldRels_true (laws : StateLaws σ) {t : Term} {ty : σ.Ty} (h : PlaceHeld f t ty) :
    ∀ r ∈ heldRels σ ty t, evalRel σ.toRelSetting f r = some true := by
  obtain ⟨w, hv, ht⟩ := h.val
  intro r hr
  cases hrange : σ.range ty with
  | some q =>
    obtain ⟨lo, hi⟩ := q
    simp only [heldRels, hrange] at hr
    obtain ⟨b, s, z, rfl, h1, h2⟩ := laws.ranges w ty lo hi ht hrange
    have hv' : evalVal σ.toRelSetting f t = some (.int z) := hv
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [evalRel, evalVal, hv', Cmp.eval, h1]
    · rw [List.mem_singleton.1 hr]
      simp [evalRel, evalVal, hv', Cmp.eval, h2]
  | none =>
    cases hvs : σ.variants ty with
    | some vs =>
      cases vs with
      | nil =>
        simp only [heldRels, hrange, hvs] at hr
        cases hr
      | cons v vs =>
        simp only [heldRels, hrange, hvs] at hr
        rw [List.mem_singleton.1 hr]
        exact variant_held laws h hvs
    | none =>
      simp only [heldRels, hrange, hvs] at hr
      rw [List.mem_singleton.1 hr]
      exact paired_true hv

/-- The part a step selects below a place lies at the place below it. -/
theorem place_part {s : Store} {q : Place} {w w' : Owned} {pre : Path} {k : Nat} (ho : ownedAt s q = some w)
    (ha : w.at? (pre ++ [k]) = some w') :
    (Cursor.place s q).part k pre = some (.place s ⟨q.root, q.path ++ (pre ++ [k])⟩) ∧
      ownedAt s ⟨q.root, q.path ++ (pre ++ [k])⟩ = some w' := by
  have h : ownedAt s ⟨q.root, q.path ++ (pre ++ [k])⟩ = some w' := by
    rw [ownedAt_suffix, ho]
    exact ha
  refine ⟨?_, h⟩
  show (if (s.get? ⟨q.root, q.path ++ (pre ++ [k])⟩).isSome = true then
    some (Cursor.place s ⟨q.root, q.path ++ (pre ++ [k])⟩) else none) = _
  exact ite_eq_left (Frozen.get_of_owned h)

/-- The literal a type fixes for `len` is the length of each value of it. -/
theorem fixedLen_val (laws : StateLaws σ) {ty : σ.Ty} {l : Term} (h : fixedLen σ ty (.name baseProbe) = some l)
    {w : Owned} {n : Int} (hn : σ.measure ty "len" w = some n) (f : RelFrame σ.toRelSetting) :
    evalVal σ.toRelSetting f l = some (.int n) := by
  unfold fixedLen at h
  obtain ⟨rel, hrel, hq⟩ := List.exists_of_findSome?_eq_some h
  let g : RelFrame σ.toRelSetting :=
    { f with roots := [⟨baseProbe, .constant "", .owned w, ty⟩], bound := [(lenProbe, n)] }
  have h1 : evalRel σ.toRelSetting g rel = some true := by
    refine laws.literal_measures ty "len" (.name baseProbe) (.name lenProbe) g w n ?_ hn ?_ rel hrel
    · simp [evalVal, g, RelFrame.lookup, lenProbe, baseProbe, List.lookup]
    · simp [evalVal, g]
  split at hq
  · next y b sg z =>
    split at hq
    · next hy =>
      cases hq
      have hy' : y = lenProbe := by simpa using hy
      subst hy'
      have h2 : n = z := by simpa [evalRel, evalVal, g, Cmp.eval] using h1
      subst h2
      simp only [evalVal]
    · cases hq
  · cases hq

theorem lenBelow_held (laws : StateLaws σ) {t : Term} {ty el : σ.Ty} (h : PlaceHeld f t ty)
    (he : σ.element ty = some el) : ∀ r ∈ (lenBelow σ ty t).1, evalRel σ.toRelSetting f r = some true := by
  unfold lenBelow
  split
  · intro r hr
    simp at hr
  · intro r hr
    rw [List.mem_singleton.1 hr]
    obtain ⟨z, hz⟩ := h.measure laws (laws.element_len ty el he)
    exact paired_true hz

theorem lenBelow_val (laws : StateLaws σ) {t : Term} {ty : σ.Ty} {s : Store} {q : Place} {e : Bool} {w : Owned}
    {n : Int} (hr : readAt σ.toRelSetting f false t = some (.place s q, ty, e)) (ho : ownedAt s q = some w)
    (hn : σ.measure ty "len" w = some n) : evalVal σ.toRelSetting f (lenBelow σ ty t).2 = some (.int n) := by
  unfold lenBelow
  split
  · next l hl => exact fixedLen_val laws hl hn f
  · have h1 : (Cursor.place s q).measure σ.toRelSetting ty "len" = some n := by
      show (Cursor.place s q).value?.bind (σ.measure ty "len") = some n
      rw [Frozen.place_value, ho]
      exact hn
    simp only [evalVal, hr, h1, Option.map_some]

/-- A clause that holds with its reads defined, whose uses are kept. -/
def Known (L : String → Bool → Prop) (f : RelFrame σ.toRelSetting) (s : Stated) : Prop :=
  StatedOwed σ.toRelSetting f s ∧ StatedKept L s

/-- What a sound question derives is so, where the uses of the question and of
what it is asked from are kept. -/
def AskSound (L : String → Bool → Prop) (f : RelFrame σ.toRelSetting) (ask : List Stated → Stated → Bool) : Prop :=
  ∀ hs s, (∀ h ∈ hs, Known L f h) → StatedKept L s → ask hs s = true → StatedOwed σ.toRelSetting f s

/-- What a question of one relation derives from others, under binders at whose
tuples guards hold. -/
theorem AskSound.scoped {L : String → Bool → Prop} {ask : List Stated → Stated → Bool} (hask : AskSound L f ask)
    {bs : List Binder} {gs : List Rel} (scope : ScopeKept L bs gs) {rs : List Rel} {r : Rel}
    (known : InScope f bs gs fun g => ∀ r ∈ rs, evalRel σ.toRelSetting g r = some true)
    (kept : ∀ r ∈ rs, RelKept L r) (goal : RelKept L r) (h : ask (knownAt bs gs rs) (inScope bs gs r) = true) :
    InScope f bs gs fun g => evalRel σ.toRelSetting g r = some true :=
  inScope_true (hask _ _ (fun s hs => ⟨knownAt_owed known s hs, knownAt_kept scope kept s hs⟩)
    (inScope_kept scope goal) h)

/-- The integer a derived lower bound is of. -/
theorem below_int {i : Term} (h : evalRel σ.toRelSetting f (.cmp .le (.lit 64 false 0) i) = some true) :
    ∃ z, evalVal σ.toRelSetting f i = some (.int z) ∧ 0 ≤ z := by
  cases hv : evalVal σ.toRelSetting f i with
  | none => simp [evalRel, evalVal, hv] at h
  | some u =>
    cases u with
    | int z => exact ⟨z, rfl, by simpa [evalRel, evalVal, hv, Cmp.eval] using h⟩
    | other _ => simp [evalRel, evalVal, hv] at h

/-- The one place a reference `heldReferent` finds leads to, in the frame of a tuple
none of whose variables is the reference's name. -/
theorem deref_held (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {x : String} {a : Bool} {ty : σ.Ty}
    (h : heldReferent false st us x a = some ty) {g : RelFrame σ.toRelSetting} (hg : g = { f with bound := g.bound })
    (hb : List.lookup x g.bound = none) :
    ∃ s q e w, readAt σ.toRelSetting g false (.deref (if a then .entry (.name x) else .name x)) =
      some (.place s q, ty, e) ∧ ownedAt s q = some w ∧ σ.typed w ty = true := by
  obtain ⟨_, e, w, p, ks, h1, h2, h3, h4, h5, h6⟩ := plainReferent_held hm hsrc h
  have h1' : g.lookup x = some e := (lookup_bound hg x).trans h1
  have h2' : σ.refValid g.history e.root = true := by
    rw [hg]
    exact h2
  have h5' : ownedAt (if a then g.entry else g.now) p = some w := by
    rw [hg]
    exact h5
  have hn : ∀ b, readAt σ.toRelSetting g b (.name x) = some (.held e.root e.held, e.ty, false) := by
    intro b
    simp only [readAt, hb, h1']
  have ht : σ.typed w ty = true := typedHeld_typed h6
  refine ⟨if a then g.entry else g.now, p, a, w, ?_, h5', ht⟩
  cases a with
  | false =>
    show readAt σ.toRelSetting g false (.deref (.name x)) = _
    rw [rel_readAt_deref, hn, Option.bind_some, rel_stepDeref_valid h3 h2', h4] <;> rfl
  | true =>
    show readAt σ.toRelSetting g false (.deref (.entry (.name x))) = _
    rw [rel_readAt_deref, rel_readAt_entry, hn, Option.map_some, Option.bind_some]
    show stepDeref σ.toRelSetting g false (.held e.root e.held, e.ty, true) = _
    rw [rel_stepDeref_valid h3 h2', h4] <;> rfl

/-- The elements a range leads to, in the frame of a tuple none of whose
variables is the reference's name. -/
theorem run_deref_held (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {x : String} {a : Bool}
    {ty : σ.Ty} (h : heldReferent true st us x a = some ty) (back : Backed f us x a) {g : RelFrame σ.toRelSetting}
    (hg : g = { f with bound := g.bound }) (hb : List.lookup x g.bound = none) :
    ∃ s b es ks e, readAt σ.toRelSetting g false (.deref (if a then .entry (.name x) else .name x)) =
      some (.through s (.range b es ks), ty, e) ∧ ElementsHeld σ s ty es := by
  obtain ⟨e, b, es, ks, h1, h2, h3, h4, h5⟩ := runReferent_held hm hsrc h back
  have h1' : g.lookup x = some e := (lookup_bound hg x).trans h1
  have h2' : σ.refValid g.history e.root = true := by
    rw [hg]
    exact h2
  have h5' : ElementsHeld σ (if a then g.entry else g.now) ty es := by
    rw [hg]
    exact h5
  have hn : ∀ b, readAt σ.toRelSetting g b (.name x) = some (.held e.root e.held, e.ty, false) := by
    intro b
    simp only [readAt, hb, h1']
  refine ⟨if a then g.entry else g.now, b, es, ks, a, ?_, h5'⟩
  cases a with
  | false =>
    show readAt σ.toRelSetting g false (.deref (.name x)) = _
    rw [rel_readAt_deref, hn, Option.bind_some, rel_stepDeref_valid h3 h2', h4] <;> rfl
  | true =>
    show readAt σ.toRelSetting g false (.deref (.entry (.name x))) = _
    rw [rel_readAt_deref, rel_readAt_entry, hn, Option.map_some, Option.bind_some]
    show stepDeref σ.toRelSetting g false (.held e.root e.held, e.ty, true) = _
    rw [rel_stepDeref_valid h3 h2', h4] <;> rfl

theorem runType_held (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) {bs : List Binder}
    {gs : List Rel} (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs) {t : Term} {ty : σ.Ty}
    (solid : Solid (Backed f us) t.norm) (h : runType st us bs t = some ty) :
    InScope f bs gs fun g => ∃ s b es ks e,
      readAt σ.toRelSetting g false t = some (.through s (.range b es ks), ty, e) ∧ ElementsHeld σ s ty es := by
  have base : ∀ {x : String} {a : Bool}, Backed f us x a →
      (if bs.any (·.var == x) then none else heldReferent true st us x a) = some ty →
      InScope f bs gs fun g => ∃ s b es ks e,
        readAt σ.toRelSetting g false (.deref (if a then .entry (.name x) else .name x)) =
          some (.through s (.range b es ks), ty, e) ∧ ElementsHeld σ s ty es := by
    intro x a back h
    split at h
    · cases h
    · next hx =>
      refine eachTuple_mono (fun g hg _ => run_deref_held hm hsrc h back hg.1 ?_) _ _ (eachTuple_frame bs f hbs)
      rw [hg.2 x (by simpa using hx), hm.2.1]
      rfl
  unfold runType at h
  split at h
  · exact base (a := false)
      (by simpa only [Solid] using (show Solid (Backed f us) (.deref (.name _)) from solid)) h
  · exact base (a := true)
      (by simpa only [Solid] using (show Solid (Backed f us) (.deref (.entry (.name _))) from solid)) h
  · cases h

/-- A term `heldType` gives a type is no direct count. -/
theorem solid_of_held {L : String → Bool → Prop} {ask : List Stated → Stated → Bool} {bs : List Binder}
    {gs : List Rel} {t : Term} {ty : σ.Ty} (h : heldType st us ask bs gs t = some ty) (kept : TermKept L t) :
    Solid L t.norm := by
  rcases termKept_iff.1 kept with hd | hs
  · obtain ⟨⟨x, a⟩, hd⟩ := Option.isSome_iff_exists.1 hd
    have shape := direct_shape hd
    cases t with
    | deref | field | payload | index => simp [Term.norm, Term.normAt] at shape
    | _ => simp [heldType] at h
  · exact hs

/-- A term whose measure is kept reads kept parts where `heldType` gives it a
type: what a range's length measures is no one place. -/
theorem solid_of_measured (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} {bs : List Binder} {gs : List Rel} {t : Term} {m : String} {ty : σ.Ty}
    (h : heldType st us ask bs gs t = some ty) (kept : TermKept (Backed f us) (.measure t m)) :
    Solid (Backed f us) t.norm := by
  rcases (show Tame (Backed f us) (.measure t.norm m) from termKept_iff.1 kept) with hd | hs
  · obtain ⟨⟨x, a⟩, hd⟩ := Option.isSome_iff_exists.1 hd
    injection direct_shape hd with e _
    -- only a selection through a name has a type and that form
    cases t with
    | deref u =>
      unfold heldType at h
      split at h
      · split at h
        · cases h
        · show Solid (Backed f us) (.deref (.name _))
          simpa only [Solid] using (plainReferent_held hm hsrc h).1
      · split at h
        · cases h
        · show Solid (Backed f us) (.deref (.entry (.name _)))
          simpa only [Solid] using (plainReferent_held hm hsrc h).1
      · cases h
    | field | payload | index => simp [Term.norm, Term.normAt] at e
    | _ => simp [heldType] at h
  · simpa only [Solid] using hs

/-- A read `heldType` gives a type reaches a place that holds a value of it, at
each tuple. -/
theorem heldType_held (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound (Backed f us) f ask) {bs : List Binder} {gs : List Rel}
    (scope : ScopeKept (Backed f us) bs gs) (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs) :
    ∀ (t : Term) (ty : σ.Ty), Solid (Backed f us) t.norm → heldType st us ask bs gs t = some ty →
      InScope f bs gs fun g => PlaceHeld g t ty
  | .deref t, ty, _, h => by
    unfold heldType at h
    have base : ∀ {x : String} {a : Bool}, (if bs.any (·.var == x) then none else heldReferent false st us x a) = some ty →
        InScope f bs gs fun g => ∃ s q e w,
          readAt σ.toRelSetting g false (.deref (if a then .entry (.name x) else .name x)) = some (.place s q, ty, e) ∧
            ownedAt s q = some w ∧ σ.typed w ty = true := by
      intro x a h
      split at h
      · cases h
      · next hx =>
        refine eachTuple_mono (fun g hg _ => deref_held hm hsrc h hg.1 ?_) _ _ (eachTuple_frame bs f hbs)
        rw [hg.2 x (by simpa using hx), hm.2.1]
        rfl
    split at h
    · exact (base (a := false) h).mono fun g hg => ⟨rel_evalVal_deref _ g _, hg⟩
    · exact (base (a := true) h).mono fun g hg => ⟨rel_evalVal_deref _ g _, hg⟩
    · cases h
  | .field t fl, ty, hs, h => by
    have solid : Solid (Backed f us) t.norm := by
      simpa only [Solid] using (show Solid (Backed f us) (.field t.norm fl) from hs)
    unfold heldType at h
    obtain ⟨ty0, h0, h⟩ := rel_bind_some h
    obtain ⟨⟨k, el⟩, hf, hel⟩ := rel_map_some h
    have hel' : el = ty := hel
    subst hel'
    refine (heldType_held laws hm hsrc hask scope hbs t ty0 solid h0).mono fun g hg => ?_
    obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := hg
    refine ⟨rel_evalVal_field _ g t fl, ?_⟩
    have hp : (ObservationStep.field fl).part σ w ty0 = some ([k], el) := by
      simp only [ObservationStep.part, hf, Option.map_some]
    obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty0 el w (.field fl) [k] ht hp)
    obtain ⟨h2, h3⟩ := place_part (pre := []) ho ha
    refine ⟨s, _, e, w', ?_, h3, part_typed laws ht hp ha⟩
    rw [rel_readAt_field, hr, Option.bind_some]
    simp only [stepField, hf, h2, Option.map_some]
  | .payload t vn fl, ty, hs, h => by
    have solid : Solid (Backed f us) t.norm := by
      simpa only [Solid] using (show Solid (Backed f us) (.payload t.norm vn fl) from hs)
    have kept : TermKept (Backed f us) t := termKept_iff.2 (Or.inr solid)
    have named : RelKept (Backed f us) (.isV t false vn) := kept
    unfold heldType at h
    obtain ⟨ty0, h0, h⟩ := rel_bind_some h
    split at h
    · next hc =>
      obtain ⟨⟨k, el⟩, hf, hel⟩ := rel_map_some h
      have hel' : el = ty := hel
      subst hel'
      have hrow : t.isRow = false := by
        cases t <;> first | rfl | (unfold heldType at h0; cases h0)
      have H := heldType_held laws hm hsrc hask scope hbs t ty0 solid h0
      refine (H.and (hask.scoped scope (H.mono fun g hg => heldRels_true laws hg) (heldRels_kept kept)
        named hc)).mono fun g hg => ?_
      obtain ⟨⟨_, s, q, e, w, hr, ho, ht⟩, hv⟩ := hg
      have hval : (Cursor.place s q).value? = some w := (Frozen.place_value s q).trans ho
      have hop : variantOperand σ.toRelSetting g t = some (ty0, w) := by
        unfold variantOperand
        rw [hrow, hr]
        show (Cursor.place s q).value?.map _ = _
        rw [hval]
        rfl
      have hv' : holdsVariant σ.toRelSetting false vn (ty0, w) = some true := by
        have h1 : (variantOperand σ.toRelSetting g t).bind (holdsVariant σ.toRelSetting false vn) = some true := hv
        rw [hop] at h1
        exact h1
      -- the value holds the variant named
      obtain ⟨vs, n, hvs, hn, htag⟩ : ∃ vs n, σ.variants ty0 = some vs ∧ indexIn vn vs = some n ∧ w.tag? = some n := by
        unfold holdsVariant at hv'
        dsimp only at hv'
        split at hv'
        · next vs hvs =>
          split at hv'
          · next n tag hn htag =>
            have h2 : tag = n := by simpa using hv'
            exact ⟨vs, n, hvs, hn, h2 ▸ htag⟩
          · cases hv'
        · cases hv'
      refine ⟨rel_evalVal_payload _ g t vn fl, ?_⟩
      have hp : (ObservationStep.payload vn fl).part σ w ty0 = some ([k], el) := by
        simp [ObservationStep.part, hvs, hf, hn, htag]
      obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty0 el w (.payload vn fl) [k] ht hp)
      obtain ⟨h2, h3⟩ := place_part (pre := []) ho ha
      refine ⟨s, _, e, w', ?_, h3, part_typed laws ht hp ha⟩
      rw [rel_readAt_payload, hr, Option.bind_some]
      have hvs' : σ.toRelSetting.variants ty0 = some vs := hvs
      have hf' : σ.toRelSetting.payloadField ty0 vn fl = some (k, el) := hf
      simp [stepPayload, hvs', hval, hn, htag, hf', h2]
    · cases h
  | .index t i, ty, hs, h => by
    have hs' : Solid (Backed f us) t.norm ∧ Tame (Backed f us) i.norm := by
      have parts : Solid (Backed f us) (.index t.norm i.norm) := hs
      simp only [Solid] at parts
      exact parts
    obtain ⟨solid, tame⟩ := hs'
    have ki : TermKept (Backed f us) i := termKept_iff.2 tame
    have zero : RelKept (Backed f us) (.cmp .le (.lit 64 false 0) i) := cmp_kept (lit_kept _ _ _) ki
    unfold heldType at h
    dsimp only at h
    have hks : InScope f bs gs fun g => ∀ r ∈ ((heldType st us ask bs gs i).map fun e => heldRels σ e i).getD [],
        evalRel σ.toRelSetting g r = some true := by
      cases hi : heldType st us ask bs gs i with
      | none =>
        refine InScope.of_all hbs fun g r hr => ?_
        simp at hr
      | some e =>
        exact (heldType_held laws hm hsrc hask scope hbs i e (solid_of_held hi ki) hi).mono fun g hg =>
          heldRels_true laws hg
    have kks : ∀ r ∈ ((heldType st us ask bs gs i).map fun e => heldRels σ e i).getD [], RelKept (Backed f us) r := by
      cases heldType st us ask bs gs i with
      | none => exact fun r hr => by simp at hr
      | some e => exact heldRels_kept ki
    split at h
    · next ty0 h0 =>
      obtain ⟨el, he, h⟩ := rel_bind_some h
      split at h
      · next hc =>
        have hel : el = ty := Option.some.inj h
        subst hel
        unfold insideLen at hc
        rw [Bool.and_eq_true] at hc
        have H := runType_held (gs := gs) hm hsrc hbs solid h0
        have kl : TermKept (Backed f us) (.measure t "len") := measure_kept solid "len"
        -- a range has a length, the number of its elements
        have len : ∀ {g : RelFrame σ.toRelSetting} {s : Store} {b : RunBase} {es ks : List Place} {e : Bool},
            readAt σ.toRelSetting g false t = some (.through s (.range b es ks), ty0, e) →
              evalVal σ.toRelSetting g (.measure t "len") = some (.int es.length) := by
          intro g s b es ks e hr
          rw [rel_evalVal_measure, hr]
          rfl
        have a1 := hask.scoped scope hks kks zero hc.1
        have a2 := hask.scoped scope ((H.and hks).mono fun g hg r hr =>
          (List.mem_append.1 hr).elim (fun hr => by
            obtain ⟨_, _, _, _, _, hr', _⟩ := hg.1
            rw [List.mem_singleton.1 hr]
            exact paired_true (len hr')) (hg.2 r))
          (fun r hr => (List.mem_append.1 hr).elim (fun hr => by
            rw [List.mem_singleton.1 hr]
            exact paired_kept kl kl) (kks r)) (cmp_kept ki kl) hc.2
        refine ((H.and a1).and a2).mono fun g hg => ?_
        obtain ⟨⟨⟨s, b, es, ks, e, hr, el', he', held⟩, a1⟩, a2⟩ := hg
        rw [he] at he'
        cases he'
        obtain ⟨z, hz, hz0⟩ := below_int a1
        have hl := len hr
        have hzn : z < es.length := by simpa [evalRel, hz, hl, Cmp.eval] using a2
        have hlt : z.toNat < es.length := by omega
        obtain ⟨w, hw, ht⟩ := held (es[z.toNat]'hlt) (List.getElem_mem hlt)
        refine ⟨rel_evalVal_index _ g t i, s, es[z.toNat]'hlt, e, w, ?_, hw, typedHeld_typed ht⟩
        have hi : (evalVal σ.toRelSetting g i).bind Val.asInt = some z := by
          rw [hz]
          rfl
        rw [rel_readAt_index_some _ _ hi, hr, Option.bind_some]
        have hd : derefStep (.range b es ks) (.index z.toNat) = some (.inl (es[z.toNat]'hlt)) := by
          simp only [derefStep, List.getElem?_eq_getElem hlt, Option.map_some]
        simp only [stepIndex, he, hd, hz0, Frozen.get_of_owned hw, decide_true, Bool.and_self, ite_true]
      · cases h
    · obtain ⟨ty0, h0, h⟩ := rel_bind_some h
      obtain ⟨el, he, h⟩ := rel_bind_some h
      split at h
      · next hc =>
        have hel : el = ty := Option.some.inj h
        subst hel
        unfold insideLen at hc
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        obtain ⟨whole, hc⟩ := hc
        have H := heldType_held laws hm hsrc hask scope hbs t ty0 solid h0
        have kl := lenBelow_kept (ty := ty0) solid
        have a1 := hask.scoped scope hks kks zero hc.1
        have a2 := hask.scoped scope ((H.and hks).mono fun g hg r hr =>
          (List.mem_append.1 hr).elim (lenBelow_held laws hg.1 he r) (hg.2 r))
          (fun r hr => (List.mem_append.1 hr).elim (kl.1 r) (kks r)) (cmp_kept ki kl.2) hc.2
        refine ((H.and a1).and a2).mono fun g hg => ?_
        obtain ⟨⟨H, a1⟩, a2⟩ := hg
        obtain ⟨z, hz, hz0⟩ := below_int a1
        obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := H
        obtain ⟨n, hn, _⟩ := laws.measure_present ty0 "len" w ht (laws.element_len ty0 el he)
        have hl := lenBelow_val laws hr ho hn
        have hzn : z < n := by simpa [evalRel, hz, hl, Cmp.eval] using a2
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (laws.slot_inside ty0 el w z n ht he whole hn hz0 hzn)
        have hp : (ObservationStep.index z).part σ w ty0 = some (σ.toRelSetting.slotPath ty0 k, el) := by
          simp only [ObservationStep.part, he, hk]
        obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty0 el w (.index z) _ ht hp)
        obtain ⟨h2, h3⟩ := place_part (pre := σ.toRelSetting.slotsPath ty0) ho ha
        refine ⟨rel_evalVal_index _ g t i, s, _, e, w', ?_, h3, part_typed laws ht hp ha⟩
        have hi : (evalVal σ.toRelSetting g i).bind Val.asInt = some z := by
          rw [hz]
          rfl
        rw [rel_readAt_index_some _ _ hi, hr, Option.bind_some]
        have hv : (Cursor.place s q).value? = some w := (Frozen.place_value s q).trans ho
        simp only [stepIndex, he, hv, hk, h2, Option.map_some]
      · cases h
  | .lit .., _, _, h => by unfold heldType at h; cases h
  | .flt .., _, _, h => by unfold heldType at h; cases h
  | .name _, _, _, h => by unfold heldType at h; cases h
  | .entry _, _, _, h => by unfold heldType at h; cases h
  | .measure .., _, _, h => by unfold heldType at h; cases h
  | .row .., _, _, h => by unfold heldType at h; cases h
  | .add .., _, _, h => by unfold heldType at h; cases h
  | .sub .., _, _, h => by unfold heldType at h; cases h
  | .mul .., _, _, h => by unfold heldType at h; cases h

theorem heldValue_val (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound (Backed f us) f ask) {bs : List Binder} {gs : List Rel}
    (scope : ScopeKept (Backed f us) bs gs) (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs)
    {t : Term} (kept : TermKept (Backed f us) t) (h : heldValue st us ask bs gs t = true) :
    InScope f bs gs fun g => ∃ x, evalVal σ.toRelSetting g t = some x := by
  unfold heldValue at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 h
    refine (heldType_held laws hm hsrc hask scope hbs t ty (solid_of_held hty kept) hty).mono fun g hg => ?_
    obtain ⟨w, hw, _⟩ := hg.val
    exact ⟨_, hw⟩
  · split at h
    · next u m =>
      cases hu : heldType st us ask bs gs u with
      | none =>
        rw [hu] at h
        cases h
      | some ty =>
        rw [hu] at h
        refine (heldType_held laws hm hsrc hask scope hbs u ty (solid_of_measured hm hsrc hu kept) hu).mono
          fun g hg => ?_
        obtain ⟨z, hz⟩ := hg.measure laws (m := m) h
        exact ⟨_, hz⟩
    · cases h

/-- What is known of a read through a reference parameter holds. -/
theorem heldFacts_true (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound (Backed f us) f ask) {bs : List Binder} {gs : List Rel}
    (scope : ScopeKept (Backed f us) bs gs) (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs)
    {t : Term} (kept : TermKept (Backed f us) t) :
    InScope f bs gs fun g => ∀ r ∈ heldFacts st us ask bs gs t, evalRel σ.toRelSetting g r = some true := by
  unfold heldFacts
  split
  · next ty hty =>
    exact (heldType_held laws hm hsrc hask scope hbs t ty (solid_of_held hty kept) hty).mono fun g hg =>
      heldRels_true laws hg
  · split
    · next hv =>
      refine (heldValue_val laws hm hsrc hask scope hbs kept hv).mono fun g hg r hr => ?_
      rw [List.mem_singleton.1 hr]
      obtain ⟨x, hx⟩ := hg
      exact paired_true hx
    · refine InScope.of_all hbs fun g r hr => ?_
      cases hr

theorem heldFacts_kept {L : String → Bool → Prop} {ask : List Stated → Stated → Bool} {bs : List Binder}
    {gs : List Rel} {t : Term} (kept : TermKept L t) : ∀ r ∈ heldFacts st us ask bs gs t, RelKept L r := by
  intro r hr
  unfold heldFacts at hr
  split at hr
  · exact heldRels_kept kept r hr
  · split at hr
    · rw [List.mem_singleton.1 hr]
      exact paired_kept kept kept
    · cases hr

/-- At the selected place all sibling readings use the same owned value. -/
theorem PlaceHeld.active {g : RelFrame σ.toRelSetting} {t : Term} {ty : σ.Ty}
    (laws : StateLaws σ) (h : PlaceHeld g t ty) {m : String} (declared : σ.hasMeasure ty m = true) :
    ∃ z, evalVal σ.toRelSetting g (.measure t m) = some (.int z) ∧
      ActiveMeasureBasesTyped g g.tyOf t m z true := by
  obtain ⟨val, s, q, e, w, read, owned, fit⟩ := h
  have value := (Frozen.place_value s q).trans owned
  have agree : ∀ k v, σ.measure ty k w = some v →
      evalVal σ.toRelSetting g (.measure t k) = some (.int v) := by
    intro k v hk
    have same : (Cursor.place s q).measure σ.toRelSetting ty k = some v := by
      show (Cursor.place s q).value?.bind (σ.measure ty k) = some v
      rw [Frozen.place_value, owned]
      exact hk
    simp only [evalVal, read, same, Option.map_some]
  obtain ⟨z, hz, _⟩ := laws.measure_present ty m w fit declared
  refine ⟨z, agree m z hz, ty, w, ?_, ?_, hz, fun _ => fit, agree⟩
  · intro a ha
    exact Option.some.inj ((RelSubst.read_type g t false _ _ _ read).symm.trans ha)
  · rw [val, read]
    exact valueOf_of value

theorem heldMeasures_true (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound (Backed f us) f ask) {bs : List Binder} {gs : List Rel}
    (scope : ScopeKept (Backed f us) bs gs) (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs) (ts : List Term)
    (kept : ∀ t ∈ ts, TermKept (Backed f us) t) :
    (InScope f bs gs fun g => ∀ r ∈ heldMeasures σ (heldType st us ask bs gs) ts,
      evalRel σ.toRelSetting g r = some true) ∧
      ∀ r ∈ heldMeasures σ (heldType st us ask bs gs) ts, RelKept (Backed f us) r := by
  let base := heldType st us ask bs gs
  -- a visit's relations read the measure visited and its siblings
  have rels : ∀ p visit, heldMeasureVisit σ base p = .ok visit →
      TermKept (Backed f us) (.measure p.1 p.2) → ∀ r ∈ visit.rels, RelKept (Backed f us) r := by
    intro p visit h hp r mem
    unfold heldMeasureVisit at h
    cases h
    dsimp only at mem
    cases ht : base p.1 with
    | none =>
      rw [ht] at mem
      simp at mem
    | some ty =>
      rw [ht] at mem
      have solid := solid_of_measured hm hsrc ht hp
      by_cases declared : σ.hasMeasure ty p.2 = true
      · simp only [declared, ↓reduceIte] at mem
        intro cs u hu
        rcases laws.measure_facts_uses ty p.2 p.1 _ r mem cs u hu with h | ⟨k, h⟩
        · exact hp cs u h
        · exact measure_kept solid k cs u h
      · simp [declared] at mem
  have steps : ∀ p visit, heldMeasureVisit σ base p = .ok visit → TermKept (Backed f us) (.measure p.1 p.2) →
      ∀ q ∈ visit.next, TermKept (Backed f us) (.measure q.1 q.2) := by
    intro p visit h hp q hq
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 (measuresIn_mem hq)
    exact ((rels p visit h hp r hr).measures hm).uses
  have one : ∀ p visit, heldMeasureVisit σ base p = .ok visit → TermKept (Backed f us) (.measure p.1 p.2) →
      InScope f bs gs fun g => ∀ r ∈ visit.rels, evalRel σ.toRelSetting g r = some true := by
    intro p visit h hp
    unfold heldMeasureVisit at h
    cases h
    dsimp only
    cases ht : base p.1 with
    | none => exact InScope.of_all hbs fun _ _ mem => by cases mem
    | some ty =>
      by_cases declared : σ.hasMeasure ty p.2 = true
      · refine (heldType_held laws hm hsrc hask scope hbs p.1 ty (solid_of_measured hm hsrc ht hp) ht).mono
          fun g hg r mem => ?_
        obtain ⟨z, hz, a, w, eq, val, read, fit, agree⟩ := hg.active laws declared
        obtain ⟨_, _, _, _, _, atPlace, _, _⟩ := hg
        have same := eq ty (RelSubst.read_type g p.1 false _ _ _ atPlace)
        subst a
        simp only [declared, ↓reduceIte] at mem
        exact laws.measures ty p.2 p.1 _ g w z val read hz (fit rfl) agree r mem
      · exact InScope.of_all hbs fun _ _ mem => by simp [declared] at mem
  have allVisits : ∀ visits : List (MeasureKey × MeasureVisit σ),
      (∀ item ∈ visits, heldMeasureVisit σ base item.1 = .ok item.2 ∧
        TermKept (Backed f us) (.measure item.1.1 item.1.2)) →
      InScope f bs gs fun g => ∀ r ∈ visits.flatMap (fun item => item.2.rels),
        evalRel σ.toRelSetting g r = some true := by
    intro visits
    induction visits with
    | nil => exact fun _ => InScope.of_all hbs fun _ _ mem => by simp at mem
    | cons item rest ih =>
      intro valid
      have first := one _ _ (valid item List.mem_cons_self).1 (valid item List.mem_cons_self).2
      have tail := ih fun a ha => valid a (List.mem_cons_of_mem _ ha)
      refine (first.and tail).mono fun g hg r mem => ?_
      rw [List.flatMap_cons] at mem
      exact (List.mem_append.mp mem).elim (hg.1 r) (hg.2 r)
  unfold heldMeasures
  dsimp only
  cases walk : measureClosure (heldMeasureVisit σ base) (measureWork σ base (measuresIn ts)) [] (measuresIn ts) with
  | error _ => exact ⟨InScope.of_all hbs (fun _ _ mem => by cases mem), fun _ mem => by cases mem⟩
  | ok visits =>
    have valid := closure_valued (visit := heldMeasureVisit σ base)
        (fun p => TermKept (Backed f us) (.measure p.1 p.2)) steps _ _ _ _ walk fun p hp => by
      have mem := measuresIn_mem hp
      exact kept _ mem
    refine ⟨allVisits visits valid, fun r mem => ?_⟩
    obtain ⟨item, hi, mem⟩ := List.mem_flatMap.1 mem
    exact rels _ _ (valid item hi).1 (valid item hi).2 r mem

/-- What is known of each of some kept reads holds. -/
theorem heldFacts_each (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound (Backed f us) f ask) {bs : List Binder} {gs : List Rel}
    (scope : ScopeKept (Backed f us) bs gs) (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs) :
    ∀ ts : List Term, (∀ t ∈ ts, TermKept (Backed f us) t) → InScope f bs gs fun g =>
      ∀ r ∈ ts.flatMap (heldFacts st us ask bs gs), evalRel σ.toRelSetting g r = some true
  | [], _ => InScope.of_all hbs fun g r hr => by simp at hr
  | t :: ts, hk => by
    refine ((heldFacts_true laws hm hsrc hask scope hbs (hk t List.mem_cons_self)).and
      (heldFacts_each laws hm hsrc hask scope hbs ts fun a ha => hk a (List.mem_cons_of_mem _ ha))).mono
        fun g hg r hr => ?_
    rw [List.flatMap_cons] at hr
    exact (List.mem_append.1 hr).elim (hg.1 r) (hg.2 r)

/-- What `heldOf` states of kept terms holds, and its own uses are kept. -/
theorem heldOf_known (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound (Backed f us) f ask) {bs : List Binder} {gs : List Rel}
    (scope : ScopeKept (Backed f us) bs gs) (hbs : eachTuple σ.toRelSetting (fun _ => True) f bs)
    (reads : List ReadUse) (kept : ∀ u ∈ reads, Kept (Backed f us) u.term) :
    ∀ s ∈ heldOf st us ask bs gs reads, Known (Backed f us) f s := by
  let ts := distinctTerms (reads.map (·.term))
  let vs := (ts.filter fun t => !(variantValues t).isEmpty && heldValue st us ask bs gs t).flatMap variantValues
  have kts : ∀ t ∈ ts, TermKept (Backed f us) t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (distinctTerms_mem ht)
    exact (kept u hu).uses
  have kall : ∀ t ∈ distinctTerms (ts ++ vs), TermKept (Backed f us) t := by
    intro t ht
    rcases List.mem_append.1 (distinctTerms_mem ht) with ht | ht
    · exact kts t ht
    · obtain ⟨w, hw, ht⟩ := List.mem_flatMap.1 ht
      exact variantValues_kept w (kts w (List.mem_filter.1 hw).1) t ht
  have measures := heldMeasures_true laws hm hsrc hask scope hbs ts kts
  intro s hs
  refine ⟨knownAt_owed (((heldFacts_each laws hm hsrc hask scope hbs _ kall).and measures.1).mono fun g hg r mem => ?_) s hs,
    knownAt_kept scope (fun r mem => ?_) s hs⟩
  · exact (List.mem_append.mp mem).elim (hg.1 r) (hg.2 r)
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨t, ht, mem⟩ := List.mem_flatMap.1 mem
      exact heldFacts_kept (kall t ht) r mem
    · exact measures.2 r mem

theorem endsOwed_kept {L : String → Bool → Prop} {pre : List Binder} {b : Binder} (hpre : ∀ a ∈ pre, BinderKept L a)
    (hb : BinderKept L b) : StatedKept L (endsOwed pre b) :=
  rangeRels_kept ⟨hpre, fun _ h => by cases h⟩ fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact cmp_kept hb.1 hb.1
    · rw [List.mem_singleton.1 hr]
      exact cmp_kept hb.2 hb.2

/-- Clauses that hold with their reads defined. -/
def AllOwed (f : RelFrame σ.toRelSetting) (hs : List Stated) : Prop := ∀ s ∈ hs, StatedOwed σ.toRelSetting f s

/-- The same, with their uses kept. -/
def AllKnown (L : String → Bool → Prop) (f : RelFrame σ.toRelSetting) (hs : List Stated) : Prop :=
  ∀ s ∈ hs, Known L f s

theorem AllKnown.append {L : String → Bool → Prop} {hs ks : List Stated} (h : AllKnown L f hs) (h' : AllKnown L f ks) :
    AllKnown L f (hs ++ ks) :=
  fun s hs => (List.mem_append.1 hs).elim (h s) (h' s)

theorem heldUnder_known (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → List Stated → Stated → Bool}
    (hask : ∀ hs, AllKnown (Backed f us) f hs → AskSound (Backed f us) f (ask hs)) (c : RangeClause)
    (guards : ∀ g ∈ c.guards, RelKept (Backed f us) g) (concl : ∀ r ∈ c.concl, RelKept (Backed f us) r) :
    ∀ (rest : List Binder) (hs : List Stated) (pre : List Binder), (∀ b ∈ pre ++ rest, BinderKept (Backed f us) b) →
      AllKnown (Backed f us) f hs → eachTuple σ.toRelSetting (fun _ => True) f pre →
      AllKnown (Backed f us) f (heldUnder st us ask c hs pre rest)
  | [], hs, pre, hb, hh, hp => by
    rw [List.append_nil] at hb
    unfold heldUnder
    have terms : ∀ rs : List Rel, (∀ r ∈ rs, RelKept (Backed f us) r) →
        ∀ u ∈ rs.flatMap (Rel.readUses pre), Kept (Backed f us) u.term := by
      intro rs hrs u hu
      obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
      exact (hrs r hr).terms u hu
    have h1 := hh.append (heldOf_known laws hm hsrc (hask hs hh) (gs := []) ⟨hb, fun _ h => by cases h⟩ hp _
      (terms c.guards guards))
    exact h1.append (heldOf_known laws hm hsrc (hask _ h1) (gs := c.guards) ⟨hb, guards⟩ hp _ (terms c.concl concl))
  | b :: rest, hs, pre, hb, hh, hp => by
    have hpre : ∀ b ∈ pre, BinderKept (Backed f us) b := fun a ha => hb a (List.mem_append_left _ ha)
    have hbk : BinderKept (Backed f us) b := hb b (List.mem_append_right _ List.mem_cons_self)
    unfold heldUnder
    have h1 := hh.append (heldOf_known laws hm hsrc (hask hs hh) (gs := []) ⟨hpre, fun _ h => by cases h⟩ hp
      (b.lo.readUses pre ++ b.hi.readUses pre) fun u hu =>
        (List.mem_append.1 hu).elim (hbk.1.terms u) (hbk.2.terms u))
    dsimp only
    split
    · next ha =>
      refine heldUnder_known laws hm hsrc hask c guards concl rest _ (pre ++ [b])
        (by rw [List.append_assoc]; exact hb) h1 (each_snoc pre f ?_)
      have kept : StatedKept (Backed f us) (endsOwed pre b) := endsOwed_kept hpre hbk
      have h2 : Owed σ.toRelSetting f
          { name := "", binders := pre, guards := [], concl := [.cmp .le b.lo b.lo, .cmp .le b.hi b.hi] } :=
        hask _ h1 [] _ (fun _ h => by cases h) kept ha
      exact eachTuple_mono (fun g hg => ⟨int_of_le (hg _ List.mem_cons_self fun _ hx => by cases hx),
        int_of_le (hg _ (List.mem_cons_of_mem _ List.mem_cons_self) fun _ hx => by cases hx)⟩) _ _ h2
    · exact h1

/-- Each range of some binders has a value where `rangesValued` says so. -/
theorem rangesValued_each {L : String → Bool → Prop} {ask : List Stated → Stated → Bool} (hask : AskSound L f ask) :
    ∀ (rest pre : List Binder), (∀ b ∈ pre ++ rest, BinderKept L b) → eachTuple σ.toRelSetting (fun _ => True) f pre →
      rangesValued ask pre rest = true → eachTuple σ.toRelSetting (fun _ => True) f (pre ++ rest)
  | [], pre, _, hb, _ => by
    rw [List.append_nil]
    exact hb
  | b :: rest, pre, hk, hb, h => by
    unfold rangesValued at h
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.1 h
    have h2 : Owed σ.toRelSetting f
        { name := "", binders := pre, guards := [], concl := [.cmp .le b.lo b.lo, .cmp .le b.hi b.hi] } :=
      hask [] _ (fun _ h => by cases h) (endsOwed_kept (fun a ha => hk a (List.mem_append_left _ ha))
        (hk b (List.mem_append_right _ List.mem_cons_self))) ha
    have h3 := rangesValued_each hask rest (pre ++ [b]) (by rw [List.append_assoc]; exact hk) (each_snoc pre f
      (eachTuple_mono (fun g hg => ⟨int_of_le (hg _ List.mem_cons_self fun _ hx => by cases hx),
        int_of_le (hg _ (List.mem_cons_of_mem _ List.mem_cons_self) fun _ hx => by cases hx)⟩) _ _ h2)) hr
    rw [List.append_assoc] at h3
    exact h3

theorem heldIn_known (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    {ask : List Stated → List Stated → Stated → Bool}
    (hask : ∀ hs, AllKnown (Backed f us) f hs → AskSound (Backed f us) f (ask hs)) :
    ∀ (ss hs : List Stated), (∀ s ∈ ss, StatedKept (Backed f us) s) → AllKnown (Backed f us) f hs →
      AllKnown (Backed f us) f (ss.foldl (heldIn st us ask) hs)
  | [], _, _, hh => hh
  | s :: ss, hs, hk, hh => by
    have ks := hk s List.mem_cons_self
    refine heldIn_known laws hm hsrc hask ss _ (fun a ha => hk a (List.mem_cons_of_mem _ ha)) ?_
    have top : ScopeKept (Backed f us) [] [] := ⟨(fun _ h => by cases h), fun _ h => by cases h⟩
    cases s with
    | rel r => exact hh.append (heldOf_known laws hm hsrc (hask hs hh) top trivial _ ks.terms)
    | range c =>
      have parts := ks.scope
      exact heldUnder_known laws hm hsrc hask c parts.1.guards parts.2 c.binders _ [] parts.1.binders
        (hh.append (heldOf_known laws hm hsrc (hask hs hh) top trivial _ fun u hu =>
          ks.terms u (List.mem_filter.1 hu).1)) trivial

end Frame

end Kernel.ObligationProblem
