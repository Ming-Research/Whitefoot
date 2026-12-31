module

public import Whitefoot.DescribeProof.LedStarts
public import Whitefoot.DescribeProof.Walks

/-!
# One evaluated place on either kind of edge (#2191)

The walker knows the atoms of this place. It need not supply the types
of any other offsets in the row, even those whose values already exist.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof FormsProof StateProof StateProof.Extend

variable {σ : StateSetting}

/-- The atom gave the offset a node, possibly by reusing one. -/
def OffsetMade (st : State σ) (walked : List (Act σ)) (i : String) : Prop :=
  ∃ init giver rest, walked = init ++ giver :: rest ∧ giver.gives i = true ∧
    ∃ t, RootTypes.valueTy (st.applyAll (init ++ [giver])) i = some t

theorem direct_reads {st : State σ} {a : Act σ} {r : String} {path : SPath}
    (formed : a.formedIn st = true) (place : a.place? = some ⟨.root r, path⟩) :
    path.subscripts.all st.readsVal = true := by
  cases a <;> simp only [Act.place?] at place <;> cases place
  all_goals
    simp only [Act.formedIn, State.capturePath, State.referencePath, State.referenceRange,
      Bool.and_eq_true, and_assoc] at formed
    first | exact formed.2.2.1 | exact formed.2.1 | exact formed.2.2.2.1

/-- The last action counted by the checker cannot be earlier than
the atom. Thus the node at that check is the one read by the use. -/
theorem OffsetMade.read {st : State σ} {done future : List (Act σ)} {i : String}
    (made : OffsetMade st done i) (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed (done ++ future) = true)
    (read : (st.applyAll (done ++ future)).readsVal i = true) :
    (st.applyAll (evaluating [i] done)).readsVal i = true := by
  obtain ⟨init, giver, rest, split, gives, ty, node⟩ := made
  obtain ⟨later, eq, miss⟩ := evaluating_split [i] done
  generalize evaluating [i] done = cut at eq ⊢
  have through : ∃ more, cut = (init ++ [giver]) ++ more := by
    rcases List.append_eq_append_iff.mp (eq.symm.trans split) with ⟨mid, _, right⟩ | ⟨mid, left, right⟩
    · have mem : giver ∈ later := by rw [right]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd gives (Bool.eq_false_iff.1 (miss giver mem i List.mem_cons_self))
    cases mid with
    | nil =>
      have mem : giver ∈ later := by
        rw [List.nil_append] at right
        rw [← right]
        exact List.mem_cons_self
      exact absurd gives (Bool.eq_false_iff.1 (miss giver mem i List.mem_cons_self))
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at right
      exact ⟨xs, by simp only [left, right.1, List.append_assoc, List.cons_append, List.nil_append]⟩
  rw [eq, List.append_assoc, actsFormed_append, Bool.and_eq_true] at formed
  have atCut : RootTypes.valueTy (st.applyAll cut) i = some ty := by
    obtain ⟨more, rfl⟩ := through
    have before := formed.1
    rw [actsFormed_append, Bool.and_eq_true] at before
    rw [State.applyAll_append]
    exact (RootTypes.keeps_acts laws (wellFormed_iff.1 (acts_wellFormed laws well before.1)) before.2).value node
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 (acts_wellFormed laws well formed.1)) formed.2
  obtain ⟨n, found, _⟩ := node?_of_tyOf (show (st.applyAll cut).tyOf ((st.applyAll cut).canon i) = some ty from atCut)
  rw [eq, List.append_assoc, State.applyAll_append, State.readsVal, kept.names.canon (RootTypes.known_of_ty atCut),
    State.isVal, kept.nodes _ _ found] at read
  rw [State.readsVal, State.isVal, found]
  exact read

theorem OffsetMade.prepend {st : State σ} {done walked : List (Act σ)} {i : String}
    (made : OffsetMade (st.applyAll done) walked i) : OffsetMade st (done ++ walked) i := by
  obtain ⟨init, giver, rest, split, gives, ty, node⟩ := made
  exact ⟨done ++ init, giver, rest, by rw [split, List.append_assoc], gives, ty, by
    rw [List.append_assoc, State.applyAll_append]; exact node⟩


/-- The place walker supplies the actions it took, the position of the
use, and only this prefix's offset values. Both point and called starts
use the store and valuation after the walk. -/
theorem address_at_edge {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {frame : Frame SourcePt} {st : State (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {walked uses future tail : List (Act (R.setting src))} {act : Act (R.setting src)} {v : SValuation}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (roots : SourceRootsTyped) (known : ReferentsKnown)
    (pr : DescribePremises w permits src env start received)
    {f : SourceFn} (fn : (R.source src).fn? frame.point.fn = some f)
    (edge : OnEdge R src m prior s frame (walked ++ uses) st a inputs)
    (taken : ActsTaken (R.setting src) st walked a b inputs out)
    (held : out v) (covers : CoversUnder (R.setting src) (st.applyAll walked) b v)
    (types : TypesAt (st.applyAll walked) v b)
    (bases : ReferentsHeld (R.setting src) (st.applyAll walked) v b uses)
    (projected : ProjectedElementsHeld (R.setting src) (st.applyAll walked) v b uses)
    (split : uses = future ++ act :: tail) {r : String} {path more : SPath} {d : FormalReads}
    (place : act.place? = some ⟨.root r, path ++ more⟩) (steps : path ≠ [])
    (formal : (st.applyAll walked).formal? r = some d) (direct : ∃ x, KnownReferents.Points f x r)
    (apart : ∀ i ∈ path.subscripts, ∀ x ∈ future, ∀ ref q what, x ≠ .through ref q what i)
    (made : ∀ i ∈ path.subscripts, OffsetMade st walked i)
    (typed : ∀ i ∈ path.subscripts, ValueTyped (st.applyAll walked) v i) :
    Addressed b.store (placeUnder (R.setting src) (st.applyAll walked) v r path)
      (formalPlace (R.setting src) (st.applyAll walked) v b r path) := by
  obtain ⟨initial, origin, done, rest, initialInputs, transfer, rfl, from_, first⟩ := edge
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some fn
  have name : (SPt.of frame.point).fn = f.name := (RootTypes.named_fn fn).symm
  have know := FormalsApart.runsKnown covered formed pr.static
  have entry := entries_at_edge know pr.accepts hf name from_
  have all := first.append taken
  have folds := folds_at_edge covered formed pr from_ (acts_keepConstants all held).1
  rw [← List.append_assoc done walked uses] at transfer
  rw [← State.applyAll_append] at covers types bases projected formal typed ⊢
  apply prefix_on_transfer pr.accepts pr.reads pr.laws pr.sound pr.parts roots known hf transfer name all
    folds held covers types bases projected entry split place steps formal direct apart
  intro front back part _ i inside
  have member : i ∈ path.subscripts := by
    rw [part]
    unfold SPath.subscripts
    rw [List.filterMap_append]
    exact List.mem_append_left _ inside
  refine ⟨?_, typed i member⟩
  have wf := (KnownReferents.good_along (G := KnownReferents.sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src))
    pr.accepts pr.reads pr.laws (KnownReferents.source_sound pr.accepts pr.reads pr.laws)
    (KnownReferents.source_walks R src pr.accepts pr.reads pr.laws) hf _ initial _ [] _ transfer name rfl).1
  have ready := transfers_formed R src pr.accepts pr.reads _ initial _ transfer
  rw [split, ← List.append_assoc (done ++ walked) future,
    List.append_assoc _ (act :: tail), List.cons_append, actsFormed_append, Bool.and_eq_true,
    State.actsFormed, Bool.and_eq_true] at ready
  apply (made i member).prepend.read pr.laws (wellFormed_iff.2 wf) ready.1
  apply List.all_eq_true.1 (direct_reads ready.2.1 place)
  unfold SPath.subscripts
  rw [List.filterMap_append]
  exact List.mem_append_left _ member

theorem prefix_at_edge {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {frame : Frame SourcePt} {st : State (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {walked uses future tail : List (Act (R.setting src))} {act : Act (R.setting src)} {v : SValuation}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (roots : SourceRootsTyped) (known : ReferentsKnown)
    (pr : DescribePremises w permits src env start received)
    {f : SourceFn} (fn : (R.source src).fn? frame.point.fn = some f)
    (edge : OnEdge R src m prior s frame (walked ++ uses) st a inputs)
    (taken : ActsTaken (R.setting src) st walked a b inputs out)
    (held : out v) (covers : CoversUnder (R.setting src) (st.applyAll walked) b v)
    (types : TypesAt (st.applyAll walked) v b)
    (bases : ReferentsHeld (R.setting src) (st.applyAll walked) v b uses)
    (projected : ProjectedElementsHeld (R.setting src) (st.applyAll walked) v b uses)
    (live : ∀ r, (b.store.root? r).isSome = true → b.store.rootExists r = true)
    (split : uses = future ++ act :: tail) {r : String} {path more : SPath} {d : FormalReads}
    (place : act.place? = some ⟨.root r, path ++ more⟩) (steps : path ≠ [])
    (formal : (st.applyAll walked).formal? r = some d) (direct : ∃ x, KnownReferents.Points f x r)
    (apart : ∀ i ∈ path.subscripts, ∀ x ∈ future, ∀ ref q what, x ≠ .through ref q what i)
    (made : ∀ i ∈ path.subscripts, OffsetMade st walked i)
    (typed : ∀ i ∈ path.subscripts, ValueTyped (st.applyAll walked) v i) :
    placeUnder (R.setting src) (st.applyAll walked) v r path =
      (formalPlace (R.setting src) (st.applyAll walked) v b r path).filter b.store.placeExists := by
  exact Addressed.filtered live (address_at_edge covered formed roots known pr fn edge taken held covers
    types bases projected split place steps formal direct apart made typed)

#print axioms address_at_edge
#print axioms prefix_at_edge

end Kernel.LedAlike
