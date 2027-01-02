module

public import Whitefoot.DescribeProof.Expressions.LengthTransfers
public import Whitefoot.DescribeProof.KnownReferents.FixedSources
public import Whitefoot.SyntaxProof.ReferentOperand

/-! # Vacancy at the covered slice (#2272)

Each opening is followed by a form whose node records the root.
Formation of the remaining acts prevents another installation of
that root. Thus the placement at the slice identifies the opening,
while each write still uses its own actual destination.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof _root_.Kernel.DescribeProof.Formed StateProof

namespace ProjectionStages

variable {σ : StateSetting} {xs ys : List (Act σ)}

/-- Keep the form after an opening even when several blocks are joined. -/
inductive Steps : List (Act σ) → Prop
  | nil : Steps []
  | step {a rest} (local_ : LocalInstallation a) (more : Steps rest) : Steps (a :: rest)
  | opening {root ver ty site x tr rest} (ref : referentBinding root ≠ none)
      (more : Steps (.form x root [] tr none :: rest)) :
      Steps (.atomic root ver ty site :: .form x root [] tr none :: rest)

theorem Steps.append (front : Steps xs) (back : Steps ys) : Steps (xs ++ ys) := by
  induction front with
  | nil => exact back
  | step one _ ih => exact .step one ih
  | opening ref _ ih => exact .opening ref ih

private theorem bindings {sp : SourceStateParams σ} {rd : ActReads σ}
    {tag : Nat → String → String} {items : List ((Tree × String × String) × Nat)}
    (made : stateBinds sp rd tag items = some xs)
    (own : ∀ item ∈ items, referentBinding item.1.2.2 = none) : Steps xs := by
  induction items generalizing xs with
  | nil => rw [stateBinds] at made; cases made; exact .nil
  | cons item items ih =>
    obtain ⟨⟨target, x, binder⟩, i⟩ := item
    rw [stateBinds] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    dsimp only at made
    obtain ⟨_, later, made⟩ := Option.bind_eq_some_iff.mp made
    cases made
    refine .opening (by rw [referentBinding_referentName]; simp) (.step (.quiet rfl rfl)
      (.step (.bind (own _ List.mem_cons_self)) ?_))
    exact ih later fun a mem => own a (List.mem_cons_of_mem _ mem)

theorem Blocks.steps (blocks : Blocks xs) : Steps xs := by
  induction blocks with
  | @ordinary as steps =>
    induction as with
    | nil => exact .nil
    | cons a as ih =>
      exact .step (steps a List.mem_cons_self)
        (ih fun b mem => steps b (List.mem_cons_of_mem _ mem))
  | openings made own => exact bindings made own
  | append _ _ left right => exact left.append right

private theorem not_installed (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    (formed : S.actsFormed xs = true) {n : SNode σ} (node : n ∈ S.nodes)
    {root : String} (mem : root ∈ n.placeRoots) :
    ∀ act ∈ xs, FormsProof.placed act ≠ some root := by
  induction xs generalizing S with
  | nil => simp
  | cons act rest ih =>
    obtain ⟨ok, later⟩ := RootTypes.formed_cons formed
    obtain ⟨kept, well⟩ := Identities.perform_ok laws wf ok
    intro a ha
    rcases List.mem_cons.mp ha with eq | tail
    · subst a
      intro hit
      have fresh : S.placementFresh root = true := by
        cases act with
        | declare =>
          cases Option.some.inj hit
          simp only [Act.formedIn, Bool.and_eq_true] at ok
          exact ok.1.2
        | atomic =>
          cases Option.some.inj hit
          simp only [Act.formedIn, Bool.and_eq_true] at ok
          exact ok.1.1.1.2
        | _ => cases hit
      exact (placementFresh_parts fresh).2.2 n node mem
    · exact ih well later (kept n node) a tail

private theorem form_keeps (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {root x : String} {tr : σ.Ty} (formed : S.actsFormed (.form x root [] tr none :: xs) = true) :
    ∀ act ∈ Act.form x root [] tr none :: xs, FormsProof.placed act ≠ some root := by
  obtain ⟨first, later⟩ := RootTypes.formed_cons formed
  obtain ⟨t, fixed, same, _⟩ := KnownReferents.FixedSource.direct first
  have well := (Identities.perform_ok laws wf first).2
  intro act mem
  rcases List.mem_cons.mp mem with rfl | tail
  · intro eq; cases eq
  · exact not_installed laws well later (node?_mem fixed.node).1
      (by simp [SNode.placeRoots, same]) act tail

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
  {S : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
  {acts later : List (Act (R.setting src))} {name : String}

theorem Steps.vacant (steps : Steps acts)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (mem : fn ∈ (R.source src).fns) (here : f.point.fn = fn.name)
    (apart : ProjectedApart R src m past s f)
    (edge : Kernel.OnEdge R src m past s f (acts ++ later) S a inputs)
    (taken : ActsTaken (R.setting src) S acts a b inputs out)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) (S.applyAll acts) b v)
    (final : RootsPlaced R src m past s f b)
    (placed : RootsPlaced R src m past s f a)
    (empty : a.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    b.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  induction steps generalizing S a inputs with
  | nil => cases taken; exact empty
  | @step act rest step _ ih =>
    obtain ⟨mid, vals, head, tail⟩ := taken_split [act] taken
    obtain ⟨next, vacant⟩ := projected_local_step accepts reads laws mem here apart
      (acts := rest ++ later) edge head (acts_back taken admitted).1 step placed empty
    exact ih (projected_next (acts := rest ++ later) edge head) tail admitted next vacant
  | @opening root ver ty site x tr rest ref _ ih =>
    obtain ⟨mid, vals, head, tail⟩ := taken_split [.atomic root ver ty site] taken
    have next := projected_next (acts := (.form x root [] tr none :: rest) ++ later) edge head
    obtain ⟨wf, formed⟩ := next.formed accepts reads laws
    have off := form_keeps laws wf (RootTypes.formed_append
      (xs := .form x root [] tr none :: rest) formed).1
    have same := (acts_back tail admitted).2.2.2 root off
    obtain ⟨v, hv, cover⟩ := (acts_back taken admitted).1
    obtain ⟨_, _, one⟩ := prepare_one head v hv cover
    obtain ⟨p, install, _, _, _, unchanged, other, _⟩ := one
    have away := apart.placed final ref (same.trans install.1) name
    refine ih next tail admitted ?_ ?_
    · intro r
      by_cases eq : r = root
      · subst r
        rw [← same]
        exact final root
      · rw [unchanged r eq]
        exact placed r
    · exact (other (Place.binding f.readAct ("%" ++ name ++ " base")) (Ne.symm away)).trans empty

end ProjectionStages

theorem OperandPremises.projected_at_slice {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {past : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {env : Env} {start : EntryStart} {received : start.Formed} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m past s f K fn rd q written) (name : String)
    {S : State (R.setting src)} {cut : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    {act : Act (R.setting src)} {later : List (Act (R.setting src))}
    (edge : Kernel.OnEdge R src m past s f (act :: later) S cut out)
    (final : RootsPlaced R src m past s f cut)
    (slice : ProjectionStages.isSlice act = true)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) S cut v) :
    cut.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨v, hv, cover⟩ := admitted
  obtain ⟨initial, entry, before, after, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  have steps := (LengthEdges.before_slice prem.reads listed slice).steps
  have begin_ : Kernel.OnEdge R src m past s f (before ++ act :: (later ++ after)) initial entry inputs :=
    ⟨initial, entry, [], [], inputs, by simpa using listed, rfl, origin, .nil _ _ _⟩
  obtain ⟨u, hu, _⟩ := (acts_back taken ⟨v, hv, cover⟩).1
  have found := given.fn_
  unfold Source.fn? at found
  have matchesName := List.find?_some found
  have here : fn.name = f.point.fn := eq_of_beq matchesName
  exact steps.vacant prem.accepts prem.reads prem.laws (List.mem_of_find?_eq_some found)
    here.symm given.projectedApart begin_ taken ⟨v, hv, cover⟩ final
    (projected_entry_placements prem.reads origin ⟨u, hu⟩)
    (edge_keep_empty prem.reads origin ⟨u, hu⟩ (given.projectedEmpty name))

end Kernel.DescribeProof
