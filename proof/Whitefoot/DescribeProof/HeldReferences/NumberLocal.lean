module

public import Whitefoot.DescribeProof.HeldReferences.NumberAlias
public import Whitefoot.DescribeProof.HeldReferences.NumberSite

/-! # Borrowing again the length of a selection from a map the function reaches itself -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting} {S st : State σ} {u v w : SValuation} {s : Store} {a b : ArrivalAt σ}
  {A : Place → σ.Ty → Prop} {tg : RefTarget} {name ref : String} {h : Held} {ty : σ.Ty} {path : SPath}

theorem LocalLength.version (was : LocalLength σ st v s A tg h ty) (ver : String) :
    LocalLength σ st v s A { tg with ver } h ty := by
  obtain ⟨l, none_, settled⟩ := was.saved
  exact ⟨was.mark, was.other, was.hit, was.outside, was.recorded, was.table, l, none_, settled_ver settled ver⟩

/-- A saved length that is borrowed again is the one its holder has. -/
theorem LocalLength.element (was : LocalLength σ st v s A tg h ty) {par ver : String}
    (content : contentIn (evalAll σ v st) par = some h)
    (typed : (st.tyOf par).bind σ.referent = some ty) :
    LocalLength σ st v s A (FormsProof.elementPart st par [] ver tg) h ty := by
  have mark : (FormsProof.elementPart st par [] ver tg).entriesLength = true := by
    simp [FormsProof.elementPart, was.mark]
  obtain ⟨l0, none_, settled⟩ := was.saved
  have eq : underLengths (FormsProof.elementPart st par [] ver tg) l0 = { underLengths tg l0 with ver } := by
    simp [underLengths, FormsProof.elementPart, was.recorded]
  refine ⟨mark, by simp [FormsProof.elementPart], ?_, was.outside, rfl, was.table, l0, none_,
    by rw [eq]; exact settled_ver settled ver⟩
  obtain ⟨q, ks, rfl⟩ := was.ref
  obtain ⟨p, k, base, hp, hr, hv, ht, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v st) (tyOf := st.tyOf) was.hit (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rcases source with ⟨plain, _⟩ | ⟨_, _, no, _⟩ | ⟨_, _, _, same, parent, hb, check⟩ | ⟨_, _, _, _, _, no, _⟩
  · exact absurd plain was.other
  · cases was.mark.symm.trans no
  rotate_left
  · cases was.mark.symm.trans no
  simpa [targetAt, FormsProof.elementPart, hp, hr, hv, ht, hb, content, typed, same, was.mark, Capture.isSaved] using check

theorem taken_alias_local (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref path ty)) (track : TracksLocal σ st v a.store A (st.canon ref)) :
    let next := st.perform (.refPart name ref path ty)
    (∃ h, contentIn (evalAll σ v next) (next.canon name) = some h) ∧ TracksLocal σ next v b.store A (next.canon name) := by
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨_, read⟩, sub⟩, _⟩, known⟩, _⟩ := parts
  have canon := canon_of_has wf (has_of_isVal read)
  have known' : st.placesKnown (st.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon st _ canon]
    exact known
  obtain ⟨h, tr, u, content, typed, refers⟩ := alias_source taken
  obtain ⟨tg, one, was⟩ := track h tr u content typed refers known'
  obtain ⟨q, ks, rfl⟩ := was.ref
  rw [targetsOf_canon _ canon] at one
  have mem : tg ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (show tg ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st))
      by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨rfl, word, eq, _, table⟩ := length_word laws was.mark was.other was.hit
  rw [← eq] at content was
  have apart : StateProof.SavedInput.Apart (st.projectionOf tg.root)
      ((st.projectionOf tg.root).bind (contentIn (evalAll σ v st))) := by
    intro c pc g es keys val
    obtain ⟨_, _, _, hp, hr, _, ht, _⟩ := sourceAt_of_targetAt (v' := v)
      (memo := evalAll σ v st) (tyOf := st.tyOf) was.hit (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
    rw [pc, Option.bind_some] at val
    exact (stand_of cover hp hr ht (by rw [pc]; exact val)).apart _ _ _ rfl
  have inside : tg.path = [] → ∀ g, (st.projectionOf tg.root).bind (contentIn (evalAll σ v st)) = some g →
      g.holds word.map = true := by
    intro nil g found
    obtain ⟨c, proj, cap⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨g', cap', holds⟩ := was.outside word rfl nil c proj
    rw [Option.some.inj (cap.symm.trans cap')]
    exact holds
  obtain ⟨rfl, ver, at_⟩ := taken_alias_read laws wf formed taken one content was.mark was.other table
    fun _ _ _ _ _ _ _ same number nil leads => number_leads (by rw [same]; exact apart) number
      (fun empty g found => ⟨nil, inside empty g found⟩) leads
  obtain ⟨_, value, _⟩ := FormsProof.number_form_at laws wf formed one taken.2.2.1 was.other
    (fun _ _ => was.recorded) at_ FormsProof.counted_nil
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  refine ⟨⟨_, value⟩, ?_⟩
  rw [taken.1]
  have give : ∀ part, st.partTarget (st.canon ref) [] tg = some part →
      LocalLength σ st v a.store A part word.held (σ.int 64 false) →
      let next := st.perform (.refPart name ref [] ty)
      TracksLocal σ next v a.store A (next.canon name) := by
    intro part made now next h t el val typed' refers' _
    obtain rfl := Option.some.inj (val.symm.trans value)
    obtain rfl := alias_type laws wf formed one was.other at_ t el typed' refers'
    have ok := partTarget_ok (wellFormed_iff.mp wf) read sub part (List.mem_filterMap.2 ⟨tg, mem, made⟩)
    have alike := target_alike (w := v) wf wf well.wellFormed (fun _ h => h) quiet.adds.nodes (fun _ => rfl)
      quiet.formal? (fun _ _ => rfl) ok (fun _ => rfl) (fun k base hk ht => ⟨k, (quiet.rootVer _).trans hk,
        (tyOf_cases wf well.wellFormed quiet.adds.nodes (.inl (has_of_tyOf ht))).trans ht⟩) now.hit
    exact ⟨part, (selected_part laws wf formed one made now.hit).1, now.move alike⟩
  have single := was.single
  cases cap : tg.capture with
  | plain => exact absurd cap was.other
  | element par below =>
    exact give { tg with ver } (by simp [State.partTarget, at_.version, cap]) (was.version ver)
  | saved l =>
    refine give (FormsProof.elementPart st (st.canon ref) [] ver tg) ?_
      (was.element content (by rw [typed, Option.bind_some, refers]))
    simp only [State.partTarget, at_.version, Option.map_some, cap, FormsProof.elementPart]
  | _ =>
    rw [cap] at single
    cases single

/-- The output of the borrow keeps what its reference is known to be. -/
theorem local_part_moved (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.refPart name ref path ty : Act σ).formedIn S = true) (cover : CoversUnder σ S a u)
    (taken : ActTaken σ S u a b (.refPart name ref path ty))
    (output : ActOutput S (.refPart name ref path ty) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path ty)) b w)
    (made : let T := S.perform (.refPart name ref path ty)
            (∃ h, contentIn (evalAll σ u T) (T.canon name) = some h) ∧ TracksLocal σ T u b.store A (T.canon name)) :
    let T := S.perform (.refPart name ref path ty)
    TracksLocal σ T w b.store A (T.canon name) := by
  obtain ⟨⟨h, content⟩, made⟩ := made
  obtain ⟨now, has, keeps, took, place⟩ := part_keeps laws wf formed cover taken output after content
  exact made.extend now now (fun _ h => h) (fun _ => rfl) keeps took (fun _ _ => by rw [place]) has
    (fun _ _ _ _ _ k _ hk ht => ⟨k, hk, ht⟩)

theorem number_part_local (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.refPart name ref path ty : Act σ).formedIn S = true) (cover : CoversUnder σ S a u)
    (taken : ActTaken σ S u a b (.refPart name ref path ty))
    (output : ActOutput S (.refPart name ref path ty) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path ty)) b w)
    (made : let T := S.perform (.refPart name ref path ty)
            (∃ h, contentIn (evalAll σ u T) (T.canon name) = some h) ∧ TracksLocal σ T u b.store A (T.canon name)) :
    let T := S.perform (.refPart name ref path ty)
    NumberFollows T w b.store A (T.canon name) ∧ TypedName T w b.store (T.canon name) := by
  have moved := local_part_moved laws wf formed cover taken output after made
  obtain ⟨⟨h, content⟩, _⟩ := made
  obtain ⟨now, has, keeps, _, _⟩ := part_keeps laws wf formed cover taken output after content
  refine ⟨⟨⟨has, fun _ _ _ _ => ?_⟩, .inr (.inr moved)⟩, moved.typed laws⟩
  rw [content_kept now now (fun _ h => h) keeps has, content]
  rfl

end Kernel.DescribeProof.HeldReferences
