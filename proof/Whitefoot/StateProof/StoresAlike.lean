import Whitefoot.StateProof.Untouched
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.RelSubstitution

/-!
# A frame read in one store or in another (part L8)

What a function's entry frame states is read through what its parameters hold
and through the named constants. So a clause holds in the frame read in one
store where it holds in the frame read in another that agrees at each of those
places (`Agree`): `holds_agree`, and `available_agree` for the reads a clause
forms. The simulation is `RelSubst.sim_of`'s, with each name its own image and
two cursors read alike where they reach one place in the two stores
(`CursorsAgree`). A call uses it: the arrival its arguments are evaluated at
and the callee's first arrival hold one content under each reference passed,
and may differ elsewhere.
-/

namespace Kernel
namespace StoresAlike

open RelSubst

variable {σ : RelSetting} {s1 s2 : Store}

/-- The two stores hold one content at each place `h` refers to. -/
def HeldAgree (s1 s2 : Store) (h : Held) : Prop := ∀ q ∈ heldPlaces h, s1.get? q = s2.get? q

/-- The frame at one point, in the store `s`. -/
def within (f : RelFrame σ) (s : Store) : RelFrame σ := { f with entry := s, now := s }

/-- Two stores that agree on what the roots of a frame refer to and on the
named constants. -/
structure Agree (f : RelFrame σ) (s1 s2 : Store) : Prop where
  held : ∀ e ∈ f.roots, HeldAgree s1 s2 e.held
  constants : ∀ x ty k, σ.constant x = some (ty, k) → s1.get? ⟨.constant x, []⟩ = s2.get? ⟨.constant x, []⟩

theorem Agree.bind {f : RelFrame σ} (h : Agree f s1 s2) (x : String) (z : Int) : Agree (f.bind x z) s1 s2 :=
  ⟨h.held, h.constants⟩

inductive CursorsAgree (s1 s2 : Store) : Cursor → Cursor → Prop
  | held (r : Root) (h : Held) : HeldAgree s1 s2 h → CursorsAgree s1 s2 (.held r h) (.held r h)
  | value (v : Owned) : CursorsAgree s1 s2 (.value v) (.value v)
  | place (p : Place) : s1.get? p = s2.get? p → CursorsAgree s1 s2 (.place s1 p) (.place s2 p)
  | through (h : Held) : HeldAgree s1 s2 h → CursorsAgree s1 s2 (.through s1 h) (.through s2 h)

inductive ReadsAgree (s1 s2 : Store) : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  | none : ReadsAgree s1 s2 Option.none Option.none
  | some (c1 c2 : Cursor) (ty : σ.Ty) (e : Bool) : CursorsAgree s1 s2 c1 c2 →
      ReadsAgree s1 s2 (Option.some (c1, ty, e)) (Option.some (c2, ty, e))

theorem value_agree {c1 c2 : Cursor} (h : CursorsAgree s1 s2 c1 c2) : c1.value? = c2.value? := by
  cases h with
  | held | value | through => rfl
  | place p same => simp only [Cursor.value?, same]

theorem measure_agree {c1 c2 : Cursor} (h : CursorsAgree s1 s2 c1 c2) (ty : σ.Ty) (m : String) :
    c1.measure σ ty m = c2.measure σ ty m := by
  cases h with
  | held | value | through => rfl
  | place p same =>
    rw [measure_plain _ ty m (by intro s h e; cases e), measure_plain _ ty m (by intro s h e; cases e)]
    simp only [Cursor.value?, same]

theorem part_agree {c1 c2 : Cursor} (h : CursorsAgree s1 s2 c1 c2) (i : Nat) (pre : Path) :
    (c1.part i pre = none ∧ c2.part i pre = none) ∨
      ∃ d1 d2, c1.part i pre = some d1 ∧ c2.part i pre = some d2 ∧ CursorsAgree s1 s2 d1 d2 := by
  cases h with
  | held r h =>
    cases h with
    | owned v =>
      cases e : v.at? (pre ++ [i]) with
      | none => exact .inl ⟨by simp [Cursor.part, e], by simp [Cursor.part, e]⟩
      | some w => exact .inr ⟨.value w, .value w, by simp [Cursor.part, e], by simp [Cursor.part, e], .value w⟩
    | ref | range => exact .inl ⟨rfl, rfl⟩
  | value v =>
    cases e : v.at? (pre ++ [i]) with
    | none => exact .inl ⟨by simp [Cursor.part, e], by simp [Cursor.part, e]⟩
    | some w => exact .inr ⟨.value w, .value w, by simp [Cursor.part, e], by simp [Cursor.part, e], .value w⟩
  | through => exact .inl ⟨rfl, rfl⟩
  | place p same =>
    have below : s1.get? ⟨p.root, p.path ++ (pre ++ [i])⟩ = s2.get? ⟨p.root, p.path ++ (pre ++ [i])⟩ :=
      PlaceFrame.get?_below same (pre ++ [i])
    cases there : (s2.get? ⟨p.root, p.path ++ (pre ++ [i])⟩).isSome with
    | false => exact .inl ⟨by simp [Cursor.part, below, there], by simp [Cursor.part, there]⟩
    | true =>
      exact .inr ⟨.place s1 ⟨p.root, p.path ++ (pre ++ [i])⟩, .place s2 ⟨p.root, p.path ++ (pre ++ [i])⟩,
        by simp [Cursor.part, below, there], by simp [Cursor.part, there], .place _ below⟩

theorem step_agree (parents : σ.Ty → Path) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : ReadsAgree s1 s2 o1 o2) :
    ReadsAgree s1 s2 (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel)) := by
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    show ReadsAgree s1 s2 (partStep parents sel (c1, ty, e)) (partStep parents sel (c2, ty, e))
    simp only [partStep, value_agree same]
    cases sel ty c2.value? with
    | none => exact .none
    | some k =>
      show ReadsAgree s1 s2 ((c1.part k.1 (parents ty)).map _) ((c2.part k.1 (parents ty)).map _)
      rcases part_agree same k.1 (parents ty) with ⟨n1, n2⟩ | ⟨d1, d2, e1, e2, one⟩
      · rw [n1, n2]
        exact .none
      · rw [e1, e2]
        exact .some _ _ _ _ one

theorem index_agree (z : Int) {o1 o2 : Option (ReadSoFar σ)} (h : ReadsAgree s1 s2 o1 o2) :
    ReadsAgree s1 s2 (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := by
  have plain : (∀ c ty e, o1 = some (c, ty, e) → ∀ s hd, c ≠ .through s hd) →
      (∀ c ty e, o2 = some (c, ty, e) → ∀ s hd, c ≠ .through s hd) →
      ReadsAgree s1 s2 (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := fun h1 h2 => by
    rw [bind_index z o1 h1, bind_index z o2 h2]
    exact step_agree _ _ h
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    cases same with
    | through h held =>
      show ReadsAgree s1 s2 (stepIndex σ z (.through s1 h, ty, e)) (stepIndex σ z (.through s2 h, ty, e))
      simp only [stepIndex]
      cases σ.element ty with
      | none => exact .none
      | some el =>
        cases at_ : derefStep h (.index z.toNat) with
        | none => exact .none
        | some q =>
          cases q with
          | inr => exact .none
          | inl p =>
            have there : s1.get? p = s2.get? p := by
              cases h with
              | range b es sup =>
                obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 at_
                cases e'
                exact held p (List.mem_of_getElem? hq)
              | owned | ref => cases at_
            simp only [there]
            split
            · exact .some _ _ _ _ (.place p there)
            · exact .none
    | held | value | place =>
      refine plain (fun c ty e he s hd hc => ?_) (fun c ty e he s hd hc => ?_) <;>
      · subst hc
        cases he

theorem deref_agree {f : RelFrame σ} (a : Bool) {o1 o2 : Option (ReadSoFar σ)} (h : ReadsAgree s1 s2 o1 o2) :
    ReadsAgree s1 s2 (o1.bind (stepDeref σ (within f s1) a)) (o2.bind (stepDeref σ (within f s2) a)) := by
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    show ReadsAgree s1 s2 (stepDeref σ (within f s1) a (c1, ty, e)) (stepDeref σ (within f s2) a (c2, ty, e))
    simp only [stepDeref, within, ite_self]
    cases same with
    | held r h held =>
      cases σ.referent ty with
      | none => exact .none
      | some rty =>
        dsimp only
        split
        · cases h with
          | owned => exact .none
          | ref p sup => exact .some _ _ _ _ (.place p (held p (List.mem_singleton.2 rfl)))
          | range b es sup => exact .some _ _ _ _ (.through _ held)
        · exact .none
    | value | place | through => exact .none

/-- Reads in the two stores are read alike by every step and every relation. -/
def agreeSim (f : RelFrame σ) (s1 s2 : Store) : ReadSim (within f s1) (within f s2) True where
  W := ReadsAgree s1 s2
  S := ReadsAgree s1 s2
  weak := fun h => h
  empty := .none
  flag := by
    intro _ o1 o2 h
    cases h with
    | none => exact .none
    | some c1 c2 ty e same => exact .some _ _ _ _ same
  field := by
    intro fl o1 o2 h
    rw [stepField_eq]
    exact step_agree _ _ h
  payload := by
    intro v fl o1 o2 h
    rw [stepPayload_eq]
    exact step_agree _ _ h
  index := by
    intro z o1 o2 h
    exact index_agree z h
  deref := by
    intro a _ o1 o2 h
    exact deref_agree a h
  value := by
    intro o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same =>
      show (c1.value?).map Val.ofOwned = (c2.value?).map Val.ofOwned
      rw [value_agree same]
  measure := by
    intro m o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same =>
      show (c1.measure σ ty m).map Val.int = (c2.measure σ ty m).map Val.int
      rw [measure_agree same]
  variant := by
    intro neg v o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same =>
      show isVOf σ neg v (c1, ty, e) = isVOf σ neg v (c2, ty, e)
      simp only [isVOf, value_agree same]
  whole := by
    intro _ o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same => exact value_agree same

theorem constRead_agree {f : RelFrame σ} (h : Agree f s1 s2) (a : Bool) (x : String) :
    ReadsAgree s1 s2 (constRead σ (within f s1) a x) (constRead σ (within f s2) a x) := by
  simp only [constRead, within, ite_self]
  cases hc : σ.constant x with
  | none => exact .none
  | some c =>
    obtain ⟨ty, k⟩ := c
    have same := h.constants x ty k hc
    simp only [same]
    split
    · exact .some _ _ _ _ (.place _ same)
    · exact .none

theorem name_agree {f : RelFrame σ} (h : Agree f s1 s2) (a : Bool) (x : String) :
    ReadsAgree s1 s2 (readAt σ (within f s1) a (.name x)) (readAt σ (within f s2) a (.name x)) := by
  show ReadsAgree s1 s2
    (match List.lookup x f.bound with
      | some _ => none
      | none => match f.lookup x with
        | some e => some (.held e.root e.held, e.ty, false)
        | none => constRead σ (within f s1) a x)
    (match List.lookup x f.bound with
      | some _ => none
      | none => match f.lookup x with
        | some e => some (.held e.root e.held, e.ty, false)
        | none => constRead σ (within f s2) a x)
  cases List.lookup x f.bound with
  | some => exact .none
  | none =>
    cases there : f.lookup x with
    | some e => exact .some _ _ _ _ (.held _ _ (h.held e (List.mem_of_find?_eq_some there)))
    | none => exact constRead_agree h a x

theorem names_agree {f : RelFrame σ} (h : Agree f s1 s2) (y : String) : NameSim (agreeSim f s1 s2) Term.name y where
  ty := rfl
  val := by
    show (match List.lookup y f.bound with
        | some z => some (Val.int z)
        | none => match f.lookup y with
          | some e => match e.held with
            | .owned v => some (Val.ofOwned v)
            | _ => none
          | none => match constRead σ (within f s1) false y with
            | some (c, _, _) => c.value?.map Val.ofOwned
            | none => ((σ.constant y).bind (·.2)).map Val.int) =
      (match List.lookup y f.bound with
        | some z => some (Val.int z)
        | none => match f.lookup y with
          | some e => match e.held with
            | .owned v => some (Val.ofOwned v)
            | _ => none
          | none => match constRead σ (within f s2) false y with
            | some (c, _, _) => c.value?.map Val.ofOwned
            | none => ((σ.constant y).bind (·.2)).map Val.int)
    have same := constRead_agree h false y
    generalize constRead σ (within f s1) false y = o1 at same ⊢
    generalize constRead σ (within f s2) false y = o2 at same ⊢
    cases same with
    | none => rfl
    | some c1 c2 ty e same => simp only [value_agree same]
  read := name_agree h false y
  operand := rfl
  ent := fun _ => ⟨name_agree h true y, by
    show ((readAt σ (within f s1) true (.name y)).bind curVal).map Val.ofOwned =
      ((readAt σ (within f s2) true (.name y)).bind curVal).map Val.ofOwned
    rw [(agreeSim f s1 s2).whole trivial (name_agree h true y)], rfl⟩

theorem mapR_name : ∀ r : Rel, mapR Term.name r = r
  | .truth1 _ a => by simp only [mapR, mapR_name a]
  | .truth2 _ a b => by simp only [mapR, mapR_name a, mapR_name b]
  | .paired a b => by simp only [mapR, mapT_name]
  | .cmp _ a b => by simp only [mapR, mapT_name]
  | .defined _ a b => by simp only [mapR, mapT_name]
  | .isV t _ _ => by simp only [mapR, mapT_name]
  | .unchanged t => by simp only [mapR, mapT_name]
  | .bare t => by simp only [mapR, mapT_name]

theorem evalRel_agree {f : RelFrame σ} (h : Agree f s1 s2) (r : Rel) :
    evalRel σ (within f s1) r = evalRel σ (within f s2) r := by
  have one := simRel_of (agreeSim f s1 s2) (φ := Term.name) r (.inr trivial) (fun y _ => names_agree h y)
  rwa [mapR_name] at one

theorem evalVal_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    evalVal σ (within f s1) t = evalVal σ (within f s2) t := by
  have one := (sim_of (agreeSim f s1 s2) (φ := Term.name) t (.inr trivial) (fun y _ => names_agree h y)).1
  rwa [mapT_name] at one

theorem evalInt_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    evalInt σ (within f s1) t = evalInt σ (within f s2) t := by
  simp only [evalInt, evalVal_agree h t]

theorem readAt_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    ReadsAgree s1 s2 (readAt σ (within f s1) false t) (readAt σ (within f s2) false t) := by
  have one := (sim_of (agreeSim f s1 s2) (φ := Term.name) t (.inr trivial) (fun y _ => names_agree h y)).2.1
  rwa [mapT_name] at one

theorem definedIn_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    t.definedIn σ (within f s1) = t.definedIn σ (within f s2) := by
  have some_ : (readAt σ (within f s1) false t).isSome = (readAt σ (within f s2) false t).isSome := by
    have one := readAt_agree h t
    generalize readAt σ (within f s1) false t = o1 at one ⊢
    generalize readAt σ (within f s2) false t = o2 at one ⊢
    cases one <;> rfl
  unfold Term.definedIn
  rw [evalVal_agree h t, some_]

theorem holdsFrom_agree (c : RangeClause) : ∀ (bs : List Binder) {f : RelFrame σ}, Agree f s1 s2 →
    holdsFrom σ c (within f s1) bs → holdsFrom σ c (within f s2) bs
  | [], f, h, all => fun r hr defined guards => by
    rw [← evalRel_agree h r]
    refine all r hr (fun t ht => ?_) (fun g hg => ?_)
    · rw [definedIn_agree h t]
      exact defined t ht
    · rw [evalRel_agree h g]
      exact guards g hg
  | b :: bs, f, h, ⟨lo, hi, hlo, hhi, all⟩ =>
    ⟨lo, hi, (evalInt_agree h b.lo).symm.trans hlo, (evalInt_agree h b.hi).symm.trans hhi, fun z h1 h2 =>
      holdsFrom_agree c bs (f := f.bind b.var z) (h.bind b.var z) (all z h1 h2)⟩

/-- A clause holds in a frame read in one store where it holds in the frame
read in another that agrees on what the frame's roots refer to. -/
theorem holds_agree {f : RelFrame σ} (h : Agree f s1 s2) : ∀ s : Stated, Holds σ (within f s1) s →
    Holds σ (within f s2) s
  | .rel r, holds => (evalRel_agree h r).symm.trans holds
  | .range c, holds => holdsFrom_agree c c.binders h holds

theorem readHolds_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    readHolds σ (within f s1) t = readHolds σ (within f s2) t := by
  have one := readAt_agree h t
  have value := evalVal_agree h t
  unfold readHolds
  rw [value]
  generalize readAt σ (within f s1) false t = o1 at one ⊢
  generalize readAt σ (within f s2) false t = o2 at one ⊢
  cases one with
  | none => rfl
  | some c1 c2 ty e same =>
    cases same with
    | held | value | through => rfl
    | place p same => simp only [same]

theorem underBinders_agree {P Q : RelFrame σ → Prop}
    (each : ∀ f : RelFrame σ, Agree f s1 s2 → P (within f s1) → Q (within f s2)) :
    ∀ (bs : List Binder) {f : RelFrame σ}, Agree f s1 s2 → underBinders σ P (within f s1) bs →
      underBinders σ Q (within f s2) bs
  | [], f, h, all => each f h all
  | b :: bs, f, h, all => fun lo hi hlo hhi z h1 h2 =>
    underBinders_agree each bs (f := f.bind b.var z) (h.bind b.var z)
      (all lo hi ((evalInt_agree h b.lo).trans hlo) ((evalInt_agree h b.hi).trans hhi) z h1 h2)

/-- A read is available in a frame read in one store where it is in the frame
read in another that agrees on what the frame's roots refer to. -/
theorem available_agree {σ : StateSetting} {f : RelFrame σ.toRelSetting} (h : Agree f s1 s2) {u : ReadUse}
    (there : u.available σ (within f s1)) : u.available σ (within f s2) := by
  unfold ReadUse.available at there ⊢
  cases sel : u.selection with
  | none =>
    rw [sel] at there
    exact ⟨(readHolds_agree h (.name u.root)).symm.trans there.1, there.2⟩
  | some atEntry =>
    rw [sel] at there
    simp only [within, ite_self] at there ⊢
    obtain ⟨e, ty, w, look, valid, referent, contents, shape, below⟩ := there
    have held : HeldAgree s1 s2 e.held := h.held e (List.mem_of_find?_eq_some look)
    refine ⟨e, ty, w, look, valid, referent, (StateProof.captureContents_agree _ held).symm.trans contents, ?_, ?_⟩
    · cases kind : e.held with
      | owned => rw [kind] at shape; exact shape
      | ref => rw [kind] at shape; exact shape
      | range b es sup =>
        rw [kind] at shape held
        obtain ⟨distinct, covered, ⟨el, element, each⟩, counted⟩ := shape
        refine ⟨distinct, covered, ⟨el, element, fun p hp => ?_⟩, counted⟩
        obtain ⟨w', at_, typed⟩ := each p hp
        refine ⟨w', ?_, typed⟩
        unfold ownedAt at at_ ⊢
        rwa [← held p hp]
    · refine underBinders_agree (s1 := s1) (s2 := s2) (fun g hg typed => ?_) u.scope h below
      simp only [evalInt_agree hg] at typed
      exact typed

end StoresAlike
end Kernel
