module

public import Whitefoot.StateProof.Untouched
public import Whitefoot.StateProof.FramesAlike

/-!
# A frame read in one store or in another (part L8)

What a function's entry frame states is read through what its parameters hold
and through the named constants. So a clause holds in the frame read in one
store where it holds in the frame read in another that agrees at each of those
places (`Agree`): `holds_agree`, by `FramesAlike.holds_like`, and
`available_agree` for the reads a clause forms. A call uses it: the arrival its
arguments are evaluated at and the callee's first arrival hold one content
under each reference passed, and may differ elsewhere.
-/

@[expose] public section


namespace Kernel
namespace StoresAlike

open RelSubst FramesAlike

variable {σ : RelSetting} {s1 s2 : Store}

/-- The frame at one point, in the store `s`. -/
def within (f : RelFrame σ) (s : Store) : RelFrame σ := { f with entry := s, now := s }

/-- Two stores that agree on what the roots of a frame refer to and on the
named constants. -/
structure Agree (f : RelFrame σ) (s1 s2 : Store) : Prop where
  held : ∀ e ∈ f.roots, HeldAgree s1 s2 e.held
  constants : ∀ x ty k, σ.constant x = some (ty, k) → s1.get? ⟨.constant x, []⟩ = s2.get? ⟨.constant x, []⟩

theorem Agree.bind {f : RelFrame σ} (h : Agree f s1 s2) (x : String) (z : Int) : Agree (f.bind x z) s1 s2 :=
  ⟨h.held, h.constants⟩

/-- The frame read in one store is like the frame read in the other. -/
theorem Agree.like {f : RelFrame σ} (h : Agree f s1 s2) :
    Like (within f s1) (within f s2) (fun _ => True) (fun _ => True) := by
  refine ⟨rfl, fun x _ _ => ?_, fun x _ _ e e' look look' => ?_⟩
  · cases there : f.lookup x with
    | some e => exact .inl ⟨e, e, there, there, rfl, rfl⟩
    | none =>
      refine .inr ⟨there, there, fun constant => ?_⟩
      obtain ⟨⟨ty, k⟩, hc⟩ := Option.isSome_iff_exists.1 constant
      exact ⟨h.constants x ty k hc, h.constants x ty k hc⟩
  · have look : f.lookup x = some e := look
    rw [← Option.some.inj (look.symm.trans (show f.lookup x = some e' from look'))]
    have held := h.held e (List.mem_of_find?_eq_some look)
    exact ⟨rfl, held, held⟩

theorem evalInt_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    evalInt σ (within f s1) t = evalInt σ (within f s2) t :=
  evalInt_like h.like t (fun _ _ => trivial) (fun _ _ => trivial)

/-- A clause holds in a frame read in one store where it holds in the frame
read in another that agrees on what the frame's roots refer to. -/
theorem holds_agree {f : RelFrame σ} (h : Agree f s1 s2) (s : Stated) :
    Holds σ (within f s1) s → Holds σ (within f s2) s :=
  holds_like h.like s (fun _ _ => trivial) (fun _ _ => trivial)

theorem readHolds_agree {f : RelFrame σ} (h : Agree f s1 s2) (t : Term) :
    readHolds σ (within f s1) t = readHolds σ (within f s2) t := by
  obtain ⟨value, one⟩ := term_like h.like t (fun _ _ => trivial) (fun _ _ => trivial)
  unfold readHolds
  rw [value]
  generalize readAt σ (within f s1) false t = o1 at one ⊢
  generalize readAt σ (within f s2) false t = o2 at one ⊢
  cases one with
  | none => rfl
  | some c1 c2 ty e same =>
    cases same with
    | held | value | through => rfl
    | place _ _ p same => simp only [same]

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
