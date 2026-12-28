import Whitefoot.DescribeProof.SavedPlaces.Acts

/-!
# Reference names at a prefix of an edge [REF-1]

A pending address need not divide a reference. Use the producer of
the name and the intervening acts, independently of the next act.
What a part was taken of still names its places there (`source_within_prefix`).
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Extend StateProof.Growing HeldReferences

variable {σ : StateSetting} {R : Reader} {src : SourceProgram}

/-- An act producing the canonical name suffices until an act that
can end a reference. This works even with an empty remaining list. -/
theorem made_of_producer {S : State σ} {made : List String} {pre rest : List (Act σ)}
    {act : Act σ} {name : String} (produces : act.makesReference? = some name)
    (safe : act.mayEnd = false) (later : ∀ op ∈ rest, op.mayEnd = false) :
    ((S.applyAll pre).perform act).canon name ∈ madeAfter S made (pre ++ act :: rest) := by
  induction pre generalizing S made with
  | cons op pre ih => exact ih (S := S.perform op) (made := madeNext S made op)
  | nil =>
    have keep : ∀ (T : State σ) (xs : List String) (x : String), x ∈ xs → x ∈ madeAfter T xs rest := by
      induction rest with
      | nil => exact fun _ _ _ h => h
      | cons op ops ih =>
        intro T xs x mem
        apply ih (fun y hy => later y (List.mem_cons_of_mem _ hy)) (T.perform op) (madeNext T xs op) x
        unfold madeNext
        rw [later op List.mem_cons_self]
        exact List.mem_append.2 (.inr mem)
    apply keep (S.perform act) (madeNext S made act)
    simp [madeNext, safe, produces, State.applyAll]

/-- What a part was taken of still names its places. This asks that the part's
reference is valid and held, or that an act before formed it, and nothing of the
reference it was taken of, which another binding or none may hold. -/
theorem NamedWith.source_within (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {v : SValuation} {a : ArrivalAt σ} {made : List String}
    (lasts : Lasts σ S v a made) (named : NamedWith S v a made) {t : RefTarget} {ref : String} {g : Held}
    (available : (heldReferenceValid S a v ref = true ∧ S.holdersOf ref ≠ []) ∨ S.canon ref ∈ made)
    (known : S.placesKnown (S.canon ref) = true)
    (refer : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true)
    (one : (S.targetsOf S.nodes.length (S.canon ref)).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) :
    heldWithin σ S v t (t.capture.source (S.canon ref)) = true := by
  have value : NamedValue S v a (S.canon ref) := by
    rcases available with ⟨valid, held⟩ | mem
    · obtain ⟨_, al, _⟩ := lasts
      exact named.1.held laws wf al valid held
    · exact named.2 _ mem
  have both := value known refer t one g content
  have has : S.has (S.canon ref) = true := by
    obtain ⟨_, hr⟩ := Option.isSome_iff_exists.1 refer
    obtain ⟨_, ty, _⟩ := Option.bind_eq_some_iff.1 hr
    exact has_of_tyOf ty
  exact both.2.heldWithin laws wf has both.1 content

/-- Both kinds of edge supply the names at the end of the actual
prefix. The argument acts precede a call. Only the listed continuation
prefix follows it, and its temporary list starts anew. The types and
the captures are carried with the names. A write uses them, and they do
not follow from the coverage inside an edge. -/
theorem named_edge_prefix {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) (types : TypesStep R src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ inputs, R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src SavedAt
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    (step : ∀ st xs act ys, (SPt.of f.point, some st, xs ++ act :: ys) ∈
      (R.symbolic src).transfers (R.derives src) → NamesAct (st.applyAll xs) act)
    {T : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    {pre post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some T, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m prior s f T a held)
    (taken : ActsTaken (R.setting src) T pre a b held out)
    {w : SValuation} (given : out w) (cover : CoversUnder (R.setting src) (T.applyAll pre) b w) :
    ∃ made, HeldReferences.ActsKept T made (pre ++ post) ∧
      Lasts (R.setting src) (T.applyAll pre) w b (madeAfter T made pre) ∧
      SavedWith (T.applyAll pre) w b (madeAfter T made pre) := by
  have init : T.WellFormed = true ∧ ∀ u, held u → CoversUnder (R.setting src) T a u →
      SavedAt T u a := by
    clear taken given cover listed
    cases origin with
    | point _ _ state stands => exact ⟨know.states _ _ state, point _ stands _ state⟩
    | called q before after info S inputs args a1 targs own r into state stands first _ same refs =>
      obtain ⟨edge, formed, call⟩ := call_transfer know accepts into state
      have wf := know.states _ _ state
      have well := (ReferencesSelect.acts_joins know.laws before S wf formed).2
      have quiet := callContinuation_quiet know.laws (wellFormed_iff.1 well) call
      rw [callValued_values refs] at quiet
      refine ⟨quiet.2.wellFormed, ?_⟩
      intro u hu cov
      rw [← List.append_nil before] at edge
      have beforeNames := named_with_prefix (pre := before) (post := []) know accepts types edge wf
        (fun xs op ys eq => step S xs op ys (by rw [List.append_nil, eq] at edge; exact edge))
        first (point _ stands S state)
      obtain ⟨v, hv, cv, keeps⟩ := hu.1
      have place := fun x h => before_place know.reads into first ⟨v, hv, cv⟩ (r := x) h
      obtain ⟨⟨A, al, _⟩, typed⟩ := in_place_with True know.laws well call (callValued_values refs)
        trace same place hu cov (by
          intro z hz cz
          obtain ⟨_, _, ⟨B, live, _⟩, saved⟩ := beforeNames z hz cz
          exact ⟨⟨B, live⟩, fun _ => saved.typed.1⟩)
      obtain ⟨_, _, _, saved⟩ := beforeNames v hv cv
      have old := saved.named.1.quiet well quiet.2.wellFormed quiet.1 keeps
        (cov.1.trans cv.1.symm) (cov.2.1.trans cv.2.1.symm)
      refine ⟨⟨A, al⟩, captured_call know.laws well call keeps saved.captured rfl rfl, typed trivial, ?_⟩
      intro root x mem known ref p pos still
      have ownRoot : referentBinding root = none := by
        cases eq : referentBinding root with
        | none => rfl
        | some y =>
          obtain ⟨_, hr⟩ := Option.isSome_iff_exists.1 ref
          obtain ⟨ty, type, refers⟩ := Option.bind_eq_some_iff.1 hr
          rw [al.clean root x ty mem (.inr (by rw [eq]; rfl)) type (by rw [refers]; rfl)] at known
          cases known
      exact old root x mem known ref p pos (valid_before_in_place trace same place root x p
        (quiet.1.roots ▸ mem) ownRoot pos still)
  refine named_with_prefix know accepts types listed init.1 ?_ taken init.2 w given cover
  intro xs op ys eq
  rw [eq, List.append_assoc] at listed
  exact step T xs op (ys ++ post) listed

/-- `NamedWith.source_within` at the end of the prefix of an edge, whether its acts
begin at a point or after a call a row makes in place. `made` has the references
the acts of the prefix formed. -/
theorem source_within_prefix {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) (types : TypesStep R src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ inputs, R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src SavedAt
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    (step : ∀ st xs act ys, (SPt.of f.point, some st, xs ++ act :: ys) ∈
      (R.symbolic src).transfers (R.derives src) → NamesAct (st.applyAll xs) act)
    {T : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    {pre post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some T, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m prior s f T a held)
    (taken : ActsTaken (R.setting src) T pre a b held out)
    {w : SValuation} (given : out w) (cover : CoversUnder (R.setting src) (T.applyAll pre) b w) :
    ∃ made, HeldReferences.ActsKept T made (pre ++ post) ∧
      ∀ {ref : String} {t : RefTarget} {g : Held},
        (heldReferenceValid (T.applyAll pre) b w ref = true ∧ (T.applyAll pre).holdersOf ref ≠ []) ∨
          (T.applyAll pre).canon ref ∈ madeAfter T made pre →
        (T.applyAll pre).placesKnown ((T.applyAll pre).canon ref) = true →
        (((T.applyAll pre).tyOf ((T.applyAll pre).canon ref)).bind (R.setting src).referent).isSome = true →
        ((T.applyAll pre).targetsOf (T.applyAll pre).nodes.length ((T.applyAll pre).canon ref)).filter
          (RefTarget.selected w (evalAll (R.setting src) w (T.applyAll pre))) = [t] →
        contentIn (evalAll (R.setting src) w (T.applyAll pre)) ((T.applyAll pre).canon ref) = some g →
        heldWithin (R.setting src) (T.applyAll pre) w t (t.capture.source ((T.applyAll pre).canon ref)) = true := by
  have wf : T.WellFormed = true := by
    cases origin with
    | point _ _ state => exact know.states _ _ state
    | called _ _ _ _ _ _ _ _ _ _ _ into state => exact (call_continues know accepts into state).2.2.2.1
  obtain ⟨made, kept, lasts, saved⟩ :=
    named_edge_prefix know accepts types trace point step listed origin taken given cover
  exact ⟨made, kept, saved.named.source_within know.laws (HeldReferences.kept_wf know.laws wf (actsKept_append kept).1) lasts⟩

end Kernel.DescribeProof.SavedPlaces
