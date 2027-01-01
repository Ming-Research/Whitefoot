module

public import Whitefoot.DescribeProof.HeldReferences.NumberSite
public import Whitefoot.DescribeProof.HeldReferences.NumberTaken

/-! # A new borrow takes the number at the incoming map -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {A : Place → σ.Ty → Prop} {tg : RefTarget} {name ref : String} {ty : σ.Ty} {path : SPath}

theorem borrow_known (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true) {m : Place} {es ks : List Place} {u : σ.Ty}
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks))
    (hit : targetAt σ st v a.store tg (.range ⟨m, none⟩ es ks) u = true)
    (root : KeyedRoot st v tg m) (safe : MapSafe σ a.store A m) :
    let T := st.perform (.refPart name ref [.field "len"] ty)
    TracksNumber T v b.store A (T.canon name) := by
  obtain ⟨nil, addr, c, xs, zs, proj, parent, slots⟩ := root
  obtain ⟨k, found⟩ := taken_run_at wf formed taken one run held
  have number := found.source.2
  have src : tg.capture.source (st.canon ref) = st.canon ref ∧ tg.capture.below = [] := by
    cases cap : tg.capture <;> try exact ⟨rfl, rfl⟩
    rw [cap] at run
    cases run
  have plain : targetAt σ st v a.store { tg with entriesLength := false } (.range ⟨m, none⟩ es ks) u = true := hit
  obtain ⟨_, ver, base, _, _, hr, _, ht, _⟩ := targetAt_open plain rfl
  obtain rfl : ver = k := Option.some.inj (hr.symm.trans found.version)
  dsimp only [State.rangeSource] at number
  rw [src.1, src.2, found.canonical, addr, held, proj, Option.bind_some, parent, nil, ht] at number
  obtain ⟨type, rfl, rfl⟩ := projected_lookup laws slots (t := st.tyOf (st.canon ref)) number
  have equal : (st.rootVer tg.root).bind st.tyOf = (st.tyOf (st.canon ref)).bind σ.referent := by
    rw [found.version, Option.bind_some, ht, type]
  have separate : ∀ y ∈ xs, y.overlaps (m.below [Layout.lengths, xs.length]) = false := by
    intro y mem
    obtain ⟨i, rfl⟩ := slots y mem
    exact ov_below_apart m [] [i] [xs.length] (show Layout.slots ≠ Layout.lengths by decide)
  exact (taken_projected_tracks laws wf formed taken one run held addr equal proj parent nil separate
    (by rw [taken.1]; exact safe.wordlike laws : Wordlike σ b.store A _)).2.2.2

/-- The borrow of the length of a run of entries whose map the function itself reaches. -/
theorem borrow_local (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    {m : Place} {es ks : List Place} {u : σ.Ty}
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks))
    (typed : (st.tyOf (st.canon ref)).bind σ.referent = some u)
    (settled : Settled σ st v a.store A tg (.range ⟨m, none⟩ es ks) u)
    (root : LocalRoot σ st v tg m) (safe : MapSafe σ a.store A m) :
    let T := st.perform (.refPart name ref [.field "len"] ty)
    (∃ h, contentIn (evalAll σ v T) (T.canon name) = some h) ∧ TracksLocal σ T v b.store A (T.canon name) := by
  have run := run_place settled.at_
  obtain ⟨ver, found⟩ := taken_run_at wf formed taken one run held
  have type := run_length_type laws wf formed one run held found
  have other : tg.capture ≠ .plain := by
    intro plain
    rw [plain] at run
    cases run
  have view : EntriesWord.ofView σ u (.range ⟨m, none⟩ es ks) [.field "len"] = some ⟨m, es.length, ks⟩ := by
    obtain ⟨t, same, view⟩ := run_view_at found run held
    rw [Option.some.inj (typed.symm.trans same)]
    exact view
  obtain ⟨_, _, _, _, len⟩ := view_count view
  obtain ⟨_, _, _, _, _, _, _, _, _, counted⟩ := id taken
  obtain ⟨_, value, _⟩ := FormsProof.number_form_at laws wf formed one taken.2.2.1 other
    (fun no => absurd run (by simp [no])) found counted
  have now := LocalLength.ofRun (word := ⟨m, es.length, ks⟩) laws cover settled root safe found.table held typed view ver
  have made : st.partTarget (st.canon ref) [.field "len"] tg = some (lengthPart st (st.canon ref) ver tg) := by
    have flag : ((tg.entriesLength && ([.field "len"] : SPath).isEmpty) || tg.capture.isRun &&
        ((st.tyOf (st.canon ref)).bind σ.referent).any (fun ty => σ.entriesLength ty [.field "len"])) = true := by
      rw [run, typed]
      simp [len]
    unfold State.partTarget lengthPart
    rw [found.version, Option.map_some]
    cases cap : tg.capture with
    | plain => exact absurd cap other
    | element _ _ =>
      rw [cap] at run
      cases run
    | _ =>
      rw [cap] at flag
      exact congrArg (fun len => some ({ tg with
        ver, capture := .element (st.canon ref) [.field "len"], projection := st.projectionOf tg.root,
        entriesLength := len } : RefTarget)) flag
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨_, read⟩, sub⟩, _⟩, _⟩, _⟩ := parts
  have mem := (List.mem_filter.mp (show tg ∈ (st.targetsOf st.nodes.length ref).filter
    (RefTarget.selected v (evalAll σ v st)) by rw [one]; exact List.mem_cons_self)).1
  have ok := partTarget_ok (wellFormed_iff.mp wf) read sub _ (List.mem_filterMap.2 ⟨tg, mem, made⟩)
  have alike := target_alike (w := v) wf wf well.wellFormed (fun _ h => h) quiet.adds.nodes (fun _ => rfl)
    quiet.formal? (fun _ _ => rfl) ok (fun _ => rfl) (fun k base hk ht => ⟨k, (quiet.rootVer _).trans hk,
      (tyOf_cases wf well.wellFormed quiet.adds.nodes (.inl (has_of_tyOf ht))).trans ht⟩) now.hit
  refine ⟨⟨_, value⟩, ?_⟩
  rw [taken.1]
  intro h t el content typed' refers' _
  obtain rfl := Option.some.inj (content.symm.trans value)
  obtain rfl := type t el typed' refers'
  exact ⟨_, (selected_part laws wf formed one made now.hit).1, now.move alike⟩

end Kernel.DescribeProof.HeldReferences
