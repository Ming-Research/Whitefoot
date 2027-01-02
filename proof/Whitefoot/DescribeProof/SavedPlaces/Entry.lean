module

public import Whitefoot.DescribeProof.HeldReferences.Entry
public import Whitefoot.DescribeProof.SavedPlaces.Sources
public import Whitefoot.StateProof.Header.HeldPlaces

/-!
# Naming each reference parameter's places [STATE-1, REF-4]

The entry version is the snapshot of the capture, even when the
signature observes none of its parts. A plain parameter names the root
itself. A run names each slot in the projection of its entry capture.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Iterations StateProof.SavedInput

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {v : SValuation}

theorem parameter_named (laws : StateLaws σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) {x : String} {tx ty : σ.Ty} {p q : Place} {g : Held}
    (hp : (x, tx, true) ∈ sig.params) (at_ : a.place x = some p) (held : a.store.get? p = some g)
    (place : a.place (referentName x) = some q) (ref : σ.referent tx = some ty)
    (captured : captureTyped σ ty (sig.ranges.lookup x) a.entry q g = true) :
    NamedTarget (entryRoots σ sig) v a (entryVerName x) (paramTarget σ sig x) g := by
  let S := entryRoots σ sig
  have wf := entryRoots_wellFormed laws ha.1
  have node : (⟨entryVerName x, .ver (.value ("&" ++ x)), tx⟩ : SNode σ) ∈ S.nodes :=
    entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
  have typed : S.tyOf (entryVerName x) = some tx := entry_tyOf laws ha.1 node
  have base : (⟨entryVerName (referentName x), .ver .base, ty⟩ : SNode σ) ∈ S.nodes :=
    entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
  have rootTy : S.tyOf (entryVerName (referentName x)) = some ty := entry_tyOf laws ha.1 base
  have target : paramTarget σ sig x ∈ S.targetsOf S.nodes.length (entryVerName x) := by
    rw [entry_ref_targets ha.1 hp ref]
    exact List.mem_cons_self
  have formal := (entry_formal ha.1 hp).2
  obtain ⟨_, _, agrees⟩ := cover.2.2.2.1 (referentName x, entryVerName (referentName x))
    (entryRoots_root_mem_ref ha.1 hp)
  unfold RootAgreement at agrees
  dsimp only at agrees
  rw [formal] at agrees
  obtain ⟨c, _, parts⟩ := formalParts_of laws agrees
  have eq : c = g := Option.some.inj (parts.parameter.symm.trans (entryRoots_root_content ha v cover hp at_ held))
  subst c
  have snap := parts.snapshot
  rw [ha.2.1] at snap captured
  have cap : a.capture (formalReads σ sig x) = some g := by
    change (a.place x).bind a.entry.get? = some g
    rw [at_, ha.2.1]
    exact held
  have store : ownedOf (rootContent S a (referentName x)) = captureContents a.store g := by
    unfold rootContent
    rw [formal]
    dsimp only
    rw [cap, Option.bind_some]
    cases captureContents a.store g <;> rfl
  have proj : S.projectionOf (referentName x) = (sig.ranges.lookup x).map fun _ => "&" ++ x := by
    unfold State.projectionOf
    rw [formal]
    show ((guard ((sig.ranges.lookup x).isSome = true) >>= fun _ => some ("&" ++ x)) : Option String) = _
    cases sig.ranges.lookup x <;> rfl
  have sourced : Sourced S v a (paramTarget σ sig x) g := by
    cases g with
    | owned _ => cases captured
    | ref y ks =>
      simp only [captureTyped, Bool.and_eq_true] at captured
      have mode : (formalReads σ sig x).mode = none := Option.isNone_iff_eq_none.1 captured.1.1
      have plain : (paramTarget σ sig x).capture = .plain := by rw [paramTarget, mode]; rfl
      exact sourced_place fun _ _ eq => by rw [plain] at eq; cases eq
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at captured
      obtain ⟨⟨⟨⟨some_, _⟩, apart⟩, _⟩, _⟩ := captured
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 some_
      have mode : (formalReads σ sig x).mode = some m := hm
      have run : (paramTarget σ sig x).capture = .formal m := by rw [paramTarget, mode]; rfl
      have parent : contentIn (evalAll σ v S) ("&" ++ x) = some (.range b es ks) := parts.capture
      refine sourced_level (fun _ _ eq => by rw [run] at eq; cases eq) ?_
      show Under (S.projectionOf (referentName x)) (v.place (referentName x))
        ((S.projectionOf (referentName x)).bind (contentIn (evalAll σ v S))) _ _
      rw [proj, hm, Option.map_some, Option.bind_some, parent]
      exact under_capture apart fun _ h => h
  refine ⟨(?_ : NamedReference (entryRoots σ sig) v a (entryVerName x) (referentName x) g
    ((entryRoots σ sig).locationsOf (paramTarget σ sig x) (entryVerName x))), sourced⟩
  refine ⟨_, entryRoots_rootVer_ref ha.1 hp, ?_⟩
  rw [proj, rootTy, typed, snap, store, cover.2.1, place]
  cases g with
  | owned _ => cases captured
  | ref y ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    obtain ⟨⟨none_, rfl⟩, value⟩ := captured
    have hm := Option.isNone_iff_eq_none.1 none_
    have mode : (formalReads σ sig x).mode = none := hm
    have plain : (paramTarget σ sig x).capture = .plain := by rw [paramTarget, mode]; rfl
    have loc := locations_direct wf (has_of_tyOf typed) target (by rw [plain]; rfl)
      (fun _ eq => by rw [plain] at eq; cases eq)
    rw [rootLoc_one _ (by rw [plain]; rfl), plain] at loc
    rw [hm]
    refine NamesHeld.direct (t := paramTarget σ sig x) (q := []) (el := ty)
      (c0 := captureContents a.store (.ref q ks)) loc ref (fun _ eq => by cases eq) ⟨q, rfl, by simp⟩ (.here _ _)
      (NamedPlaces.PartsAbove.nil _) fun c hc => ?_
    have same : c = captureContents a.store (.ref q ks) := by
      rcases List.mem_cons.1 hc with h | h
      · exact h
      · exact List.mem_singleton.1 h
    subst same
    refine ⟨?_, NamedPlaces.KindsKept.refl _ _⟩
    cases hw : ownedAt a.store q with
    | none => rw [hw] at value; cases value
    | some w => simp [captureContents, hw]
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at captured
    obtain ⟨⟨⟨⟨some_, _⟩, apart⟩, _⟩, elems⟩ := captured
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 some_
    have mode : (formalReads σ sig x).mode = some m := hm
    have run : (paramTarget σ sig x).capture = .formal m := by rw [paramTarget, mode]; rfl
    obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 (show (σ.element ty).isSome = true by
      cases he : σ.element ty with
      | none => rw [he] at elems; cases elems
      | some _ => rfl)
    have parent : contentIn (evalAll σ v S) ("&" ++ x) = some (.range b es ks) := parts.capture
    rw [hm, Option.map_some, Option.bind_some, parent]
    refine NamesHeld.formal wf (has_of_tyOf typed) target run rfl apart element
      (by rw [Option.bind_some, ref, Option.bind_some, element]) ?_
    intro z hz
    exact ⟨a.store, by simpa [captureContents] using hz⟩

theorem entry_named (laws : StateLaws σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) : PlacesNamed (entryRoots σ sig) v a := by
  intro r x mem known _ p at_ _ t one g held
  obtain ⟨tx, hp⟩ := HeldReferences.entry_known ha.1 mem known
  obtain ⟨p', g', pos, got, _, _, isRef⟩ := ha.2.2.2.1 r tx true hp
  obtain rfl := Option.some.inj (pos.symm.trans at_)
  obtain rfl := Option.some.inj (got.symm.trans held)
  obtain ⟨_, q, ty, place, ref, captured⟩ := isRef rfl
  obtain rfl := (entryRoots_root_mem ha.1 mem).1
  rw [entry_ref_targets ha.1 hp ref] at one
  have eq : [paramTarget σ sig r] = [t] := one
  cases eq
  apply Or.inl
  exact parameter_named laws ha cover hp at_ held place ref captured

/-- Entry obligation of the shared induction over traced runs. -/
theorem entry_holds {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    {p : SPt} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrival : EntryArrival (R.setting src) sig a) :
    HeldReferences.HoldsInState R src PlacesNamed p a (fun _ => True) := by
  intro st state v _ cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  rw [into] at made
  simp only [transferRule, Option.some.injEq] at made
  subst made
  subst eq
  have like := entry_state know.laws arrival.1
  have initial := HeldReferences.entry_cover know.laws arrival.1 like cover
  exact PlacesNamed.quiet (entryRoots_wellFormed know.laws arrival.1) like.2.wellFormed like.1
    (fun _ _ => rfl) rfl rfl (entry_named know.laws arrival initial)

end Kernel.DescribeProof.SavedPlaces
