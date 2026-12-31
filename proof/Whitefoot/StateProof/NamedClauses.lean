module

public import Whitefoot.RelSubstitution

/-!
# A clause over its binder, read under another name (#2011)

A judgment of a type invariant asks the clause with a name of its view in place
of the invariant's binder. `holds_named` takes the answer back to the clause as
its type declares it: in a frame that holds under each name of the clause what
the view's frame holds under its image, the clause holds where its image does.
`RelSubst.stated_call` does this for the arguments of a call, which may be
literals, and asks that no integer has a measure; here each image is a name, and
no such premise is needed.
-/

@[expose] public section


namespace Kernel
namespace NamedClauses

open RelSubst

variable {σ : RelSetting}

/-- The name `y` is read in the first frame as its image is in the second, and
its image is a name. -/
def Named (F1 F2 : RelFrame σ) (φ : String → Term) (y : String) : Prop :=
  NRT F1 F2 y (φ y) ∧ ∃ w, φ y = .name w

/-- Two names whose roots in the two frames are one, but for the name. -/
theorem nrt_root {F1 F2 : RelFrame σ} {y n : String} {r : Root} {h : Held} {ty : σ.Ty}
    (free : List.lookup y F1.bound = none) (free' : List.lookup n F2.bound = none)
    (here : F1.lookup y = some { name := y, root := r, held := h, ty })
    (there : F2.lookup n = some { name := n, root := r, held := h, ty }) : NRT F1 F2 y (.name n) := by
  have hr : ∀ a, readAt σ F1 a (.name y) = readAt σ F2 a (.name n) := by
    intro a
    rw [readAt_root free here a, readAt_root free' there a]
  have hv : evalVal σ F1 (.name y) = evalVal σ F2 (.name n) := by
    simp only [evalVal, free, here, free', there]
  have he : evalVal σ F1 (.entry (.name y)) = evalVal σ F2 (.entry (.name n)) := by
    rw [Frames.evalVal_entry_name, Frames.evalVal_entry_name, hr true]
  refine ⟨?_, fun a => Or.inl (hr a), hv, he, fun e => ?_, fun e => ?_, Or.inl ⟨n, rfl⟩⟩
  · simp only [typeOf, RelFrame.tyOf, free, here, free', there]
  · cases e
    · exact Or.inl (hr false)
    · show RR (readAt σ F1 false (.entry (.name y))) (readAt σ F2 false (.entry (.name n)))
      rw [rel_readAt_entry, rel_readAt_entry, hr true]
      exact Or.inl rfl
  · cases e
    · exact hv
    · exact he

/-- Each read the image of a term forms is defined in the second frame where
each read the term forms is defined in the first. -/
theorem defined_term {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) (t : Term) (ne : NoEntry t)
    (names : ∀ y ∈ Frames.occ t, Named F1 F2 φ y) (defined : ∀ s ∈ t.reads, s.definedIn σ F1 = true) :
    ∀ t' ∈ (mapT φ t).reads, t'.definedIn σ F2 = true := by
  intro t' mem
  have formed : (mapT φ t).reads = (mapT (fun y => (φ y).normAt false) t).formedReads := by
    unfold Term.reads Term.norm
    rw [norm_map φ t ne]
  rw [formed] at mem
  rcases reads_map (fun y => (φ y).normAt false) t ne t' mem with ⟨s, hs', step, rfl⟩ | ⟨y, hy, read⟩
  · obtain ⟨sne, -, sub⟩ := formed_sub t ne s hs'
    have read : s ∈ t.reads := by
      unfold Term.reads Term.norm
      rw [normAt_noEntry t ne]
      exact hs'
    obtain ⟨value, alike, -⟩ :=
      sim_of (ownedSim hs) (φ := φ) s (Or.inr trivial) (fun y hy => (names y (sub y hy)).1.toSim hs)
    rw [← norm_map φ s sne]
    exact step_transfer φ s step (defined s read) value (rr_isSome alike)
  · have read : t' ∈ ((φ y).normAt false).formedReads := read
    obtain ⟨-, w, is⟩ := names y hy
    rw [is] at read
    have same : t' = .name w := by simpa [Term.normAt, Term.formedReads] using read
    rw [same]
    exact definedIn_noStep F2 _ rfl

/-- The same of the reads a relation forms. -/
theorem defined_rel {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ R : Rel, RelNoEntry R → (∀ y ∈ relNames R, Named F1 F2 φ y) →
      (∀ s ∈ R.reads, s.definedIn σ F1 = true) → ∀ t' ∈ (mapR φ R).reads, t'.definedIn σ F2 = true
  | .truth1 _ a, ne, names, defined, t', ht => defined_rel hs a ne names defined t' ht
  | .truth2 _ a b, ne, names, defined, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_rel hs a ne.1 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
    · exact defined_rel hs b ne.2 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
  | .paired a b, ne, names, defined, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_term hs a ne.1 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
    · exact defined_term hs b ne.2 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
  | .cmp _ a b, ne, names, defined, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_term hs a ne.1 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
    · exact defined_term hs b ne.2 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
  | .defined _ a b, ne, names, defined, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_term hs a ne.1 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
    · exact defined_term hs b ne.2 (fun y hy => names y (by simp [relNames, hy]))
        (fun s hs' => defined s (by simp [Rel.reads, hs'])) t' ht
  | .isV t _ _, ne, names, defined, t', ht => defined_term hs t ne names defined t' ht
  | .unchanged _, ne, _, _, _, _ => ne.elim
  | .bare t, ne, names, defined, t', ht => defined_term hs t ne names defined t' ht

/-- A clause with no entry former holds in the first frame where the clause with
each of its names replaced by its image holds in the second. -/
theorem holds_named {F1 F2 : RelFrame σ} (hs : Same F1 F2) {m : List (String × Term)} {Ok : String → Prop}
    (names : ∀ y, Ok y → Named F1 F2 (img m) y) :
    ∀ s : Stated, StatedOver Ok s → Holds σ F2 (s.substMany m) → Holds σ F1 s
  | .rel R, over, h => by
    have same := simRel_of (ownedSim hs) (φ := img m) R (Or.inr trivial)
      (fun y hy => (names y (over.2 y hy)).1.toSim hs)
    show evalRel σ F1 R = some true
    rw [same, ← substR_eq_map]
    exact h
  | .range cl, over, h => by
    obtain ⟨ranges, leaves⟩ := over
    have h' : holdsFrom σ (callerClause m cl) F2 (callerClause m cl).binders := h
    rw [callerClause_binders] at h'
    revert h'
    show _ → holdsFrom σ cl F1 cl.binders
    refine walk_of (A := Named) (Fr := Same) (Ok := Ok) (TOk := NoEntry) (D := fun p q => q → p)
      (fun _ _ x v z h => h.bind x v z)
      (fun F1 F2 _ x v z hφ => ⟨nrt_congr hφ (nrt_bound F1 F2 x v z), v, hφ⟩)
      (fun _ _ _ _ _ _ z h hyx hv => ⟨nrt_bind z h.1 hyx hv, h.2⟩)
      (fun _ _ _ _ _ he h => ⟨nrt_congr he.symm h.1, h.2.imp fun _ e => he.symm.trans e⟩)
      (fun _ _ _ t hF _ hN => (sim_of (ownedSim hF) t (Or.inr trivial) (fun y hy => (hN y hy).1.toSim hF)).1)
      (fun _ _ _ _ h hq => by
        obtain ⟨lo, hi, h1, h2, hz⟩ := hq
        exact ⟨lo, hi, h1, h2, fun z hl hh => h z (hz z hl hh)⟩)
      m cl (callerClause m cl) _ ?_ cl.binders [] (usedOf (avoidOf m) cl) [] F1 F2
      ranges (fun b hb => hb) (fun y hy => Or.inr hy) (fun w hw => hw)
      (fun y w hw => (img_names m y w hw).imp id Or.inl)
      (fun y _ hy => names y (hy.resolve_left (by simp))) hs rfl
    intro F1 F2 hs hA Hc
    have hR : ∀ R ∈ cl.guards ++ cl.concl, RelNoEntry R ∧ ∀ y ∈ relNames R, Named F1 F2 (comp m
        (renameBinders (avoidOf m) [] (usedOf (avoidOf m) cl) cl.binders).2) y := by
      intro R hR
      obtain ⟨ne, inside⟩ := leaves R hR
      exact ⟨ne, fun y hy => hA y (used_guard hR hy) (inside y hy)⟩
    have hrel : ∀ R ∈ cl.guards ++ cl.concl, evalRel σ F1 R = evalRel σ F2 (mapR (comp m
        (renameBinders (avoidOf m) [] (usedOf (avoidOf m) cl) cl.binders).2) R) :=
      fun R hR' => simRel_of (ownedSim hs) R (Or.inr trivial) (fun y hy => ((hR R hR').2 y hy).1.toSim hs)
    rw [callerClause_guards, callerClause_concl] at Hc
    intro r hr hdef hg
    have hrin : r ∈ cl.guards ++ cl.concl := List.mem_append.2 (Or.inr hr)
    rw [hrel r hrin]
    refine Hc _ (List.mem_map.2 ⟨r, hr, rfl⟩) ?_ ?_
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨g2, hg2, htg⟩ := List.mem_flatMap.1 ht
        obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hg2
        have hgin : g ∈ cl.guards ++ cl.concl := List.mem_append.2 (Or.inl hgm)
        exact defined_rel hs g (hR g hgin).1 (hR g hgin).2
          (fun s hs' => hdef s (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨g, hgm, hs'⟩)))) t htg
      · exact defined_rel hs r (hR r hrin).1 (hR r hrin).2
          (fun s hs' => hdef s (List.mem_append.2 (Or.inr hs'))) t ht
    · intro g2 hg2
      obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hg2
      rw [← hrel g (List.mem_append.2 (Or.inl hgm))]
      exact hg g hgm

end NamedClauses
end Kernel
