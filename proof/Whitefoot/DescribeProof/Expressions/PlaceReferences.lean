module

public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Expressions.RunOperands
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.HeldReferences.Spots

/-!
# The steps of a place below a reference (part L8, #2200)

What acceptance judged of a step below a reference is read at an earlier cut than the walk,
as below an ordinary root (`PlaceCuts`). Here the premises about references give that the
judgment read the value the walk found:

- `whole_target`: where a reference's target lies that no step follows, unless the reference
  is to a number of selected entries, which `number_read_of` finds;
- `through_known`: what a reference has where the walk found the place, carried from the cut
  where it was given over the acts of operands, a consumption included;
- `through_named`: so the reference leads to each part of the place the walk went by;
- `through_judged`, `root_judged`: so the judgments by the reference, and by the root that
  the acts know it to refer to, read the walk's value;
- `ref_step`: so each step of the place holds of the value the walk took it of.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Carrying

variable {σ : StateSetting}

/-- A starting spot survives an operand prefix unless it came from a
binding that disappeared or ceased to be valid. Even in that case retain
the original holder, selected target and typed place for finding another
path. The ordinary root may have a new version of the same type. -/
theorem spot_or_ended {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation} {act : ActId}
    (after : AfterTaken act S T a.store b.store v w)
    (before : CoversUnder σ S a v) (now : CoversUnder σ T b w)
    {root ver : String} {base : σ.Ty} (version : S.rootVer root = some ver) (type : S.tyOf ver = some base)
    {u : Place × σ.Ty} (spot : u ∈ rootSpots σ S v a root) :
    u ∈ rootSpots σ T w b root ∨
      ∃ r k h ty t, (r, k) ∈ S.roots ∧ contentIn (evalAll σ v S) k = some h ∧
        (S.tyOf k).bind σ.referent = some ty ∧
        (S.targetsOf S.nodes.length k).filter (RefTarget.selected v (evalAll σ v S)) = [t] ∧
        t.root = root ∧ S.placesKnown k = true ∧ u ∈ h.typedPlaces ty ∧
        (a.place r).any (fun p => σ.refValid a.history p.root) = true ∧
        ¬ ((r, k) ∈ T.roots ∧ (b.place r).any (fun p => σ.refValid b.history p.root) = true) := by
  have carried := after.carried
  have places : b.place = a.place := now.2.1.symm.trans (carried.place.trans before.2.1)
  unfold rootSpots at spot ⊢
  dsimp only at spot ⊢
  rcases List.mem_append.mp spot with ordinary | held
  · obtain ⟨k, current, typed⟩ := after.typed root ver base version type
    have formal : T.formal? root = S.formal? root := by
      rw [Iterations.formal?_known carried.after, Iterations.formal?_known carried.before, carried.known]
    left
    apply List.mem_append_left
    rw [formal, places, current, Option.bind_some, typed]
    rw [version, Option.bind_some, type] at ordinary
    exact ordinary
  obtain ⟨⟨r, k⟩, mem, at_⟩ := List.mem_flatMap.mp held
  dsimp only at at_
  split at at_ <;> try contradiction
  next h ty t content typed one =>
    split at at_ <;> try contradiction
    next guard =>
      simp only [Bool.and_eq_true, beq_iff_eq] at guard
      obtain ⟨⟨valid, known⟩, same⟩ := guard
      by_cases stays : (r, k) ∈ T.roots ∧ (b.place r).any (fun p => σ.refValid b.history p.root) = true
      · left
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(r, k), stays.1, ?_⟩
        have has_ := has_of_isVer (wf_rootVer carried.before (r, k) mem)
        have canon : S.has (S.canon k) = true := by rw [canon_of_has carried.before has_]; exact has_
        dsimp only
        rw [carried.content has_, carried.type has_, filter_carried carried (.inl has_) canon,
          HeldReferences.known_in carried.before carried.after carried.adds.nodes has_, content, typed, one]
        simp [stays.2, known, same, at_]
      · exact .inr ⟨r, k, h, ty, t, mem, content, typed, one, same, known, at_, valid, stays⟩

/-- What a place selected after some acts of operands was selected as before them. -/
theorem selected_back {act : ActId} {S T : State σ} {a b : Store} {v w : SValuation} (A : AfterTaken act S T a b v w)
    {front : SPath} (known : ∀ y ∈ SPath.subscripts front, ∃ ty, S.tyOf (S.canon y) = some ty) {ty : σ.Ty} {h : Held}
    {q : Place} (selected : selectedPlace σ b (contentIndex (evalAll σ w T)) ty h (front.canonical T.canon) = some q) :
    selectedPlace σ a (contentIndex (evalAll σ v S)) ty h (front.canonical S.canon) = some q := by
  have canon : front.canonical T.canon = front.canonical S.canon := canonical_alike front fun y mem => by
    obtain ⟨_, typed⟩ := known y mem
    exact A.carried.names y (RootTypes.known_of_ty typed)
  rw [canon] at selected
  refine (selectedPlace_congr fun x mem => ?_).trans (selected_filled A.store selected)
  rw [subscripts_canonical] at mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
  obtain ⟨_, typed⟩ := known y hy
  exact (A.carried.index (has_of_tyOf typed)).symm

/-- An offset typed after the acts was typed before them. -/
theorem offset_back {act : ActId} {S T : State σ} {a b : Store} {v w : SValuation} (A : AfterTaken act S T a b v w)
    {y : String} (known : ∃ ty, S.tyOf (S.canon y) = some ty) (typed : OffsetTyped T w y) : OffsetTyped S v y := by
  obtain ⟨_, type⟩ := known
  have has_ := has_of_tyOf type
  have canon := A.carried.names y (RootTypes.known_of_ty type)
  obtain ⟨z, content, valued⟩ := typed
  rw [canon] at content
  refine ⟨z, (A.carried.content has_).symm.trans content, fun h t content' type' => ?_⟩
  refine valued h t ?_ ?_
  · rw [canon]
    exact (A.carried.content has_).trans content'
  · rw [canon]
    exact (A.carried.type has_).trans type'

/-- Two references that hold the same places select the same. -/
theorem selected_same {S : Store} {idx : String → Option Int} {ty : σ.Ty} {h h' : Held} (same : SamePlaces h h')
    (path : SPath) : selectedPlace σ S idx ty h path = selectedPlace σ S idx ty h' path := by
  cases h with
  | owned _ => exact same.elim
  | ref p ks =>
    cases h' with
    | ref p' ks' =>
      have same : p = p' := same
      subst same
      rfl
    | _ => exact same.elim
  | range b es ks =>
    cases h' with
    | range b' es' ks' =>
      have same : es = es' := same
      subst same
      cases path with
      | nil => rfl
      | cons step rest => cases step <;> rfl
    | _ => exact same.elim

/-- A place selected from a reference has the root of a place it holds. -/
theorem selected_among {S : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {path : SPath} {p : Place}
    {u : Owned} (selected : selectedPlace σ S idx ty h path = some p) (got : ownedAt S p = some u) :
    ∃ e ∈ heldPlaces h, (S.root? e.root).isSome = true := by
  have some_ := owned_root got
  rcases SavedPaths.selected_covers selected with ⟨e, _, rfl, above⟩ | ⟨_, _, _, e, rfl, inside, above⟩
  · exact ⟨e, List.mem_singleton_self _, by rw [← covers_root above]; exact some_⟩
  · exact ⟨e, inside, by rw [← covers_root above]; exact some_⟩

end Carrying

section Known

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {p : Tree} {at_ : PlaceAt} {ref : String} {after later : List (Act (R.setting src))}
  {st : State (R.setting src)} {c : ArrivalAt (R.setting src)} {out : SValuation → Prop} {v : SValuation} {h : Held}
  {refTy ty : (R.setting src).Ty}

/-- A missing starting spot requires both an ended holder and a consumption
in the actual intervening operands. In the other case the original spot
itself supplies the link, even when the two valuations differ. -/
theorem GivenCut.link_or_move (given : OperandPremises env start received m prior s f K fn rd q written)
    {between : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {mid : SValuation → Prop}
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref (between ++ after) later st a mid)
    (taken : ActsTaken (R.setting src) st between a c mid out)
    {w : SValuation} (before : CoversUnder (R.setting src) st a v) (holds : out w)
    (now : CoversUnder (R.setting src) (st.applyAll between) c w)
    (carried : AfterTaken f.readAct st (st.applyAll between) a.store c.store v w)
    {root ver : String} {base : (R.setting src).Ty}
    (version : st.rootVer root = some ver) (type : st.tyOf ver = some base)
    {u : Place × (R.setting src).Ty} (spot : u ∈ rootSpots (R.setting src) st v a root) :
    (∃ y ∈ rootSpots (R.setting src) (st.applyAll between) w c root,
      LedFrom (R.setting src) c.store y.1 y.2 u.1 u.2) ∨
    ((∃ x moved name, List.lookup x rd.names = some moved ∧ Act.write moved [] .consumed name ∈ between) ∧
      ∃ r k h ty t, (r, k) ∈ st.roots ∧ contentIn (evalAll (R.setting src) v st) k = some h ∧
        (st.tyOf k).bind (R.setting src).referent = some ty ∧
        (st.targetsOf st.nodes.length k).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] ∧
        t.root = root ∧ st.placesKnown k = true ∧ u ∈ h.typedPlaces ty ∧
        (a.place r).any (fun p => (R.setting src).refValid a.history p.root) = true ∧
        ¬ ((r, k) ∈ (st.applyAll between).roots ∧
          (c.place r).any (fun p => (R.setting src).refValid c.history p.root) = true)) := by
  rcases spot_or_ended carried before now version type spot with kept | ended
  · exact .inl ⟨u, kept, HeldReferences.ledFrom_self _ _ _⟩
  refine .inr ⟨?_, ended⟩
  refine Classical.byContradiction fun absent => ?_
  have safe : ∀ step ∈ between, step.mayEnd = false := by
    intro step mem
    obtain ⟨still, leaves | ⟨x, moved, name, lookup, rfl⟩⟩ :=
      cut.cut.stands.empties step (List.mem_append_left _ mem)
    · have quiet := quiet_of still leaves
      cases step <;> first | rfl | cases quiet
    · exact False.elim (absent ⟨x, moved, name, lookup, mem⟩)
  obtain ⟨name, fuel, init, act, found, _⟩ := cut.last
  have args : Formed.ArgumentActs between := fun step mem =>
    (Formed.argument_walks rd fuel).place name p _ found step
      (List.mem_append_right _ (List.mem_append_left _ mem))
  obtain ⟨same, still⟩ := unended_arrival taken args safe ⟨w, holds⟩
  obtain ⟨_, _, prem⟩ := given.premises
  have edge := cut.cut.stands.edge
  rw [List.append_assoc between] at edge
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨_, _, _, quiet⟩ := later_of_acts prem.laws taken wf (RootTypes.formed_append formed).1 still w holds now
  obtain ⟨r, k, _, _, _, mem, _, _, _, _, _, _, valid, lost⟩ := ended
  exact lost ⟨by rw [quiet.quiet.roots]; exact mem, by rw [same]; exact valid⟩

/-- What a cut has of a reference with the content `h`, whose referent has the type `ty`. -/
structure RefKnown (σ : StateSetting) (st : State σ) (c : ArrivalAt σ) (v : SValuation) (ref : String) (h : Held)
    (ty : σ.Ty) : Prop where
  valid : referenceValid st c v ref = true
  there : ReferentThere σ c.store ty h
  selected : SelectedSource σ st v c.store ref h ty
  kept : TargetKept σ st v ref
  paths : st.holdersOf ref = [] → SpotPaths σ st v c ref h ty
  within : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
    t.capture ≠ .plain → heldWithin σ st v t (t.capture.source (st.canon ref)) = true

/-- A reference that no step follows and that is to no number of selected entries lies
within the places its target names, at the target's address. -/
theorem whole_target (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref [] later st c out) (empty : at_.path = []) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v)
    (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some refTy) (refers : (R.setting src).referent refTy = some ty)
    (ordinary : ∀ w, ¬ NumberRef (R.setting src) st v c.store ref w) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t])
    (other : t.capture ≠ .plain) :
    heldWithin (R.setting src) st v t (t.capture.source (st.canon ref)) = true ∧
      ∀ e u, selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
          (at_.path.canonical st.canon) = some e → ownedAt c.store e = some u →
        (rangeAddress (R.setting src) st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
          (t.capture.below ++ at_.path.canonical st.canon)).map Prod.fst = some e := by
  by_cases number : ∃ w, HoldsNumber c.store h w
  · obtain ⟨w, held⟩ := number
    rcases P.numbers cut empty v holds covers h w t content held one other with
      ⟨within, address⟩ | ⟨_, mark, _, ver, found⟩
    · refine ⟨within, fun e u selected _ => ?_⟩
      obtain ⟨is, _⟩ := held
      subst is
      rw [empty] at selected ⊢
      have here : w.place = e := Option.some.inj (show some w.place = some e from selected)
      have nil_ : SPath.canonical [] st.canon = [] := rfl
      rw [nil_, List.append_nil, address, here]
    · exact absurd ⟨t, ver, one, other, mark, found⟩ (ordinary w)
  · have none_ : at_.path = [] → ∀ w, ¬ HoldsNumber c.store h w := fun _ w held => number ⟨w, held⟩
    exact ⟨P.within cut v holds covers h t content one other none_, fun e u selected got =>
      P.alike.address cut.cut (List.append_nil _).symm v holds covers h refTy ty t e u content type refers one other none_
        selected got⟩

/-- A place that is a reference to a number of selected entries, with no step after it, is
read as that number, and the reference refers to a value of its type. -/
theorem number_read_of (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref [] later st c out) (empty : at_.path = []) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v) {w : EntriesWord}
    (n : NumberRef (R.setting src) st v c.store ref w) :
    at_.IsNumber st c v w ∧ TargetKept (R.setting src) st v ref ∧
      ∀ ty, (st.tyOf (st.canon ref)).bind (R.setting src).referent = some ty →
        (R.setting src).typed w.value ty = true := by
  have content := n.content
  have table := n.table
  obtain ⟨t, _, one, other, _, found⟩ := n
  have selects := fun refTy ty type refers =>
    P.live.selected cut v holds covers w.held refTy ty content type refers
  obtain ⟨_, ty, _, refers_, _⟩ := found.physical
  obtain ⟨refTy, type, refers⟩ := Option.bind_eq_some_iff.1 refers_
  rcases P.numbers cut empty v holds covers w.held w t content ⟨rfl, table⟩ one other with
    ⟨within, address⟩ | ⟨root, mark, recorded, ver, number⟩
  · -- Storage paths would lead to the number.
    have among : t ∈ (st.targetsOf st.nodes.length ref).filter
        (RefTarget.selected v (evalAll (R.setting src) v st)) := by
      rw [one]
      exact List.mem_singleton_self _
    have led := through_led (path := []) (p := w.place) (S := c.store) other (List.mem_filter.1 among).2 content refers_ rfl
      (by
        have nil_ : SPath.canonical [] st.canon = [] := rfl
        rw [nil_, List.append_nil]
        exact address) within
    rw [found.immutable] at led
    cases led
  · refine ⟨⟨root, empty, ref, cut.cut.through, t, ver, mark, {
      one
      valid := P.live.valid cut.cut v holds covers
      resolves := fun _ h t' ty' content1 type1 refers1 => by
        rw [content] at content1
        cases content1
        exact selects t' ty' type1 refers1
      other
      recorded
      number }⟩, (selects refTy ty type refers).2, fun ty1 refers1 => ?_⟩
    rw [refers_] at refers1
    cases refers1
    obtain ⟨u, stored, typed⟩ := P.live.typed cut.cut v holds covers w.held refTy ty content type refers
    have stored : ownedAt c.store w.place = some u := stored
    rw [number_stored table] at stored
    cases stored
    exact typedHeld_owned (show typedHeld (R.setting src) (.owned w.value) ty = true from typed)

/-- Dispatch on the actual final act before asking for the origins
of other producers. The entry evidence belongs to the same transfer. -/
private theorem starts_at (given : OperandPremises env start received m prior s f K fn rd q written)
    (runTargets : RunTargets R src m prior s f fn rd q written)
    (starts : SpotStarts R src m prior s f fn rd q written)
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref after later st c out)
    (v : SValuation) (holds : out v) (covers : CoversUnder (R.setting src) st c v)
    (h : Held) (tr ty : (R.setting src).Ty)
    (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some tr) (refers : (R.setting src).referent tr = some ty)
    (ordinary : at_.path = [] → ∀ w, ¬ NumberRef (R.setting src) st v c.store ref w)
    (t : RefTarget) (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t]) :
    ∀ x ∈ h.typedPlaces ty, ∃ ver base, st.rootVer t.root = some ver ∧ st.tyOf ver = some base ∧
      ∃ u ∈ rootSpots (R.setting src) st v c t.root, LedFrom (R.setting src) c.store u.1 u.2 x.1 x.2 := by
  obtain ⟨name, fuel, init, act, st0, b, held, a, inputs, found, main, full, placed, prefixTaken,
      edge, wf, formed, last, made, eq⟩ :=
    cut.producer given holds
  have evals : Formed.ArgumentActs init := fun x mem =>
    (Formed.argument_walks rd fuel).place name p _ found x
      (List.mem_append_left _ (List.mem_append_left _ mem))
  by_cases direct : BoundInterval st0 init b a held act
  · obtain ⟨x, len, root, path, result, mode, lo, hi, parent, e, rfl, bound⟩ := direct
    have nameEq : x = ref := Option.some.inj main
    subst x
    subst st
    obtain ⟨_, _, prem⟩ := given.premises
    have entry : HeldReferences.HasEntry (st0.applyAll init) := by
      obtain ⟨initial, _, before, tail, _, listed, state, _⟩ := edge
      rw [List.append_assoc] at listed
      rw [state]
      exact HeldReferences.transfer_entry (FormalsApart.runsKnown given.covered given.formed prem) prem.accepts listed
    obtain ⟨_, _, source⟩ := KnownReferents.FixedSource.interval formed
    unfold State.tyOf at type
    rw [source.canon, source.node] at type
    have resultEq : result = tr := Option.some.inj type
    subst result
    cases parent with
    | none =>
      obtain ⟨_, selected, _, _, _, origin⟩ :=
        RunOrigins.direct_taken prem.laws entry formed made covers content refers
      exact RunOrigins.at_selected selected origin one
    | some parent =>
      obtain ⟨same, u, batch, admitted, before, fresh, taken, afterAct, value⟩ :=
        IntervalInput.formRange prem.laws wf formed made covers content
      subst c
      obtain ⟨names, tail, ready, kept⟩ := given.run_operands_at edge admitted before
      have valid : PassedLive.ParentValid (st0.applyAll init) a u parent :=
        PassedLive.parent_valid List.mem_cons_self fresh taken
      have foundPlace := found
      have supplied : Later (st0.applyAll init) (st0.applyAll init) u (u.supply batch) := .supply wf fresh
      obtain ⟨_, selected, _, _, _, origin⟩ :=
        RunOrigins.parent_taken prem.laws formed taken afterAct value (ty := ty) (fun b es ks found => by
          rw [evalAll_supply u _ batch fresh] at found
          obtain ⟨known, typed, target, picked, rootEq, _, current⟩ :=
            RunOrigins.interval_parent prem.laws wf ready kept formed refers found
          rw [← rootEq]
          refine RunOrigins.later ?_ supplied
          obtain ⟨initial, checked⟩ := full.formed prem.accepts prem.reads prem.laws
          rw [← List.append_assoc] at checked
          have makes := interval_parent_made (parent := parent) prem.laws initial
            (RootTypes.formed_append checked).1 foundPlace cut.cut.through main rfl
          rw [List.append_assoc] at full
          exact given.divided_paths (act := .formRange ref len root path tr (.interval mode lo hi (some parent)) e)
            full prefixTaken evals makes List.mem_cons_self (bound parent rfl) prem.laws wf ready.plain
            valid known current admitted before found typed refers picked)
      exact RunOrigins.at_selected selected origin one
  · by_cases slice : BoundSlice st0 init b a held act
    · obtain ⟨x, len, parent, mode, lo, hi, result, e, rfl, available⟩ := slice
      have nameEq : x = ref := Option.some.inj main
      subst x
      subst st
      obtain ⟨_, _, prem⟩ := given.premises
      have source := KnownReferents.FixedSource.slice formed
      unfold State.tyOf at type
      rw [source.canon, source.node] at type
      have resultEq : result = tr := Option.some.inj type
      subst result
      obtain ⟨makes, runs⟩ := cut.slice_operands given runTargets found main full placed prefixTaken
        ref len parent mode lo hi tr e rfl
      rw [List.append_assoc] at full
      refine RunOrigins.at_selected one ?_ one
      refine (RunOrigins.slice_output prem.laws wf formed made covers content refers one ?_).2
      intro u admitted before _ valid target selected
      obtain ⟨_, _, ready, _⟩ := given.run_operands_at edge admitted before
      obtain ⟨places, ⟨_, current⟩, rangeType⟩ :=
        RunOrigins.slice_input prem.laws formed (runs u admitted before) selected
      constructor
      · intro base es ks value
        have typed := rangeType base es ks value
        exact given.divided_paths (act := .slice ref len parent mode lo hi tr e)
          full prefixTaken evals makes List.mem_cons_self available prem.laws wf ready.plain valid
          places current admitted before value typed refers selected
      · intro base ks storage value typed
        obtain ⟨_, parentType, parentRef⟩ := Option.bind_eq_some_iff.1 typed
        exact given.divided_paths (act := .slice ref len parent mode lo hi tr e)
          full prefixTaken evals makes List.mem_cons_self available prem.laws wf ready.plain valid
          places current admitted before value parentType parentRef selected
    · by_cases projected : ProjectedSlice st0 init b a held act v
      · obtain ⟨pre, parent, source, path, partTy, len, result, mode, lo, hi, resultTy, e,
          rfl, rfl, available, partOrdinary, fits⟩ := projected
        have nameEq : result = ref := Option.some.inj main
        subst result
        subst st
        obtain ⟨_, _, prem⟩ := given.premises
        have output := KnownReferents.FixedSource.slice formed
        unfold State.tyOf at type
        rw [output.canon, output.node] at type
        have resultEq : resultTy = tr := Option.some.inj type
        subst resultTy
        refine RunOrigins.at_selected one ?_ one
        refine (RunOrigins.slice_output prem.laws wf formed made covers content refers one ?_).2
        intro u admitted before back _ target selected
        obtain ⟨d, mid, first, step⟩ := taken_split pre prefixTaken
        have produced := from_one step u admitted
        rw [List.append_assoc, List.append_assoc] at full
        have earlier := onEdge_after full first
        obtain ⟨well, ok⟩ := earlier.formed prem.accepts prem.reads prem.laws
        have partOk := (RootTypes.formed_cons ok).1
        obtain ⟨_, _, _, _, _, took, _⟩ := id produced
        have sameArrival := HeldReferences.quiet_same rfl took
        subst d
        rw [RootTypes.applyAll_append] at before selected back fits ⊢
        have checks := partOk
        simp only [Act.formedIn, Bool.and_eq_true] at checks
        have hasSource := has_of_isVal checks.1.1.1.1.2
        have present := has_of_sub (perform_quiet prem.laws (wellFormed_iff.mp well) _ partOk rfl).1.adds.nodes hasSource
        obtain ⟨_, sourceType⟩ := tyOf_of_has hasSource
        have known : Known (st0.applyAll pre) source := RootTypes.known_of_ty (x := source) sourceType
        unfold State.canon at present
        rw [← FormsProof.act_names prem.laws well partOk rfl known] at present
        have atPart := back source present fits
        constructor
        · intro base es ks value
          exact False.elim (RunOrigins.part_not_range prem.laws well partOk value)
        · intro base ks storage value typed
          obtain ⟨_, parentType, parentRef⟩ := Option.bind_eq_some_iff.1 typed
          have node := (KnownReferents.FixedSource.part partOk).1
          change ((st0.applyAll pre).perform (.refPart parent source path partTy)).tyOf
            (((st0.applyAll pre).perform (.refPart parent source path partTy)).canon parent) = _ at parentType
          unfold State.tyOf at parentType
          rw [node.canon, node.node] at parentType
          have refersPart : (R.setting src).referent partTy = some storage := by
            have same : partTy = _ := Option.some.inj parentType
            rw [same]
            exact parentRef
          refine RunOrigins.projected_part prem.laws well partOk partOrdinary atPart
            produced before value refersPart selected ?_
          intro z input cover valid places parentTarget _ current g rt baseTy sourceValue sourceTy refer picked
          obtain ⟨_, _, ready, _⟩ := given.run_operands_at earlier input cover
          rcases available with holders | ⟨makes, resolved⟩
          · exact RunOrigins.held prem.laws well ready.plain valid holders places
              sourceValue sourceTy refer picked current
          · have preEvals : Formed.ArgumentActs pre :=
              fun x mem => evals x (List.mem_append_left _ mem)
            exact given.divided_paths (act := .refPart parent source path partTy)
              full first preEvals makes List.mem_cons_self (.inr resolved) prem.laws well ready.plain
              valid places current input cover sourceValue sourceTy refer picked
      · exact starts cut v holds covers ⟨name, fuel, init, act, st0, b, held, a, inputs, found, main, direct, slice,
          projected, prefixTaken, edge, last, eq⟩ h tr ty content type refers ordinary t one

/-- What a reference was found to be where it was given it still is, where storage it refers
to is still there, or where no step follows it and it is to no number of selected entries. -/
theorem through_known (given : OperandPremises env start received m prior s f K fn rd q written)
    (runTargets : RunTargets R src m prior s f fn rd q written)
    (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v)
    (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some refTy) (refers : (R.setting src).referent refTy = some ty)
    (still : ∃ e ∈ heldPlaces h, (c.store.root? e.root).isSome = true)
    (ordinary : at_.path = [] → after = [] ∧ ∀ w, ¬ NumberRef (R.setting src) st v c.store ref w) :
    RefKnown (R.setting src) st c v ref h ty := by
  by_cases empty : at_.path = []
  · obtain ⟨rfl, nonNumber⟩ := ordinary empty
    have gcut := cut.whole empty
    obtain ⟨selected, kept⟩ := P.live.selected gcut v holds covers h refTy ty content type refers
    exact ⟨P.live.valid cut v holds covers, P.live.typed cut v holds covers h refTy ty content type refers, selected, kept,
      fun _ t one x hx => by
        obtain ⟨_, _, _, _, path⟩ := starts_at given runTargets P.starts gcut v holds covers h refTy ty content type refers
          (fun _ => nonNumber) t one x hx
        exact path,
      fun _ one other => (whole_target P gcut empty holds covers content type refers nonNumber one other).1⟩
  obtain ⟨e, mem, there⟩ := still
  have valid := P.live.valid cut v holds covers
  have there_ := P.live.typed cut v holds covers h refTy ty content type refers
  have placed := cut.placed
  obtain ⟨between, st1, c1, mid, gcut, rfl, taken⟩ := cut.given
  have edge1 : OnEdge R src m prior s f (between ++ (after ++ later)) st1 c1 mid := by
    rw [← List.append_assoc]
    exact gcut.cut.stands.edge
  obtain ⟨wf1, _, _, _, _, v1, holds1, covers1, _, A⟩ := operands_after given edge1 taken
    (fun x inside => gcut.cut.stands.empties x (List.mem_append_left _ inside)) placed holds covers
  obtain ⟨ty1, typed1⟩ := gcut.cut.typed given
  have has_ := has_of_tyOf typed1
  have known : Known st1 ref := RootTypes.known_of_ty typed1
  have names := A.carried.names ref known
  have content1 : contentIn (evalAll (R.setting src) v1 st1) (st1.canon ref) = some h := by
    rw [names] at content
    exact (A.carried.content has_).symm.trans content
  have type1 : st1.tyOf (st1.canon ref) = some refTy := by
    rw [names] at type
    exact (A.carried.type has_).symm.trans type
  obtain ⟨selected1, kept1⟩ := P.live.selected gcut v1 holds1 covers1 h refTy ty content1 type1 refers
  have lies := fun t one other => P.within gcut v1 holds1 covers1 h t content1 one other fun nowhere => absurd nowhere empty
  have paths : (st1.applyAll between).holdersOf ref = [] →
      SpotPaths (R.setting src) (st1.applyAll between) v c ref h ty := by
    intro unheld t one x hx
    rw [filter_carried A.carried known has_] at one
    obtain ⟨ver, base, hv, hb, u, hu, led⟩ :=
      starts_at given runTargets P.starts gcut v1 holds1 covers1 h refTy ty content1 type1 refers
        (fun nil => absurd nil empty) t one x hx
    have present := spot_present there_ x hx
    obtain ⟨y, hy, link⟩ := P.links (between := between) gcut cut taken v1 v holds1 covers1 holds covers A
      unheld h refTy ty content1 type1 refers t one ver base hv hb x hx present u hu led
    exact ⟨y, hy, HeldReferences.ledFrom_trans link (led_emptied A.store led present)⟩
  refine ⟨valid, there_, A.source_after known has_ selected1
    (fun t one other => heldWithin_ordinary (lies t one other)) mem there,
    A.kept_after known has_ kept1, paths, fun t one plain => ?_⟩
  rw [filter_carried A.carried known has_] at one
  obtain ⟨t', one', leads⟩ := selected1
  rw [one] at one'
  cases one'
  have within1 := lies t one plain
  rw [names]
  refine A.within_after leads mem there ?_ within1
  have among : t ∈ (st1.targetsOf st1.nodes.length ref).filter
      (RefTarget.selected v1 (evalAll (R.setting src) v1 st1)) := by
    rw [one]
    exact List.mem_singleton_self _
  have ok := targetsOf_ok (wellFormed_iff.1 wf1) _ _ t (List.mem_filter.1 among).1
  cases capture : t.capture with
  | element parent below =>
    refine ok.operands parent ?_
    unfold RefTarget.operands
    rw [capture]
    simp [Capture.operands, Capture.parent?]
  | _ => exact has_

/-- The version of the root a plain target lies below, and what a parameter captured, lead
alike to a place the walk went by. -/
theorem through_alike (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out) {front more : SPath}
    (split_ : at_.path = front ++ more) (holds : out v) (covers : CoversUnder (R.setting src) st c v)
    (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some refTy) (refers : (R.setting src).referent refTy = some ty)
    (K0 : RefKnown (R.setting src) st c v ref h ty) {e : Place} {U : Owned}
    (selected : selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
      (front.canonical st.canon) = some e) (got : ownedAt c.store e = some U) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t]) :
    PlainAlike (R.setting src) st v c t front := by
  intro plain d formal
  refine ⟨P.captures cut.stands v holds covers t.root d ?_ formal,
    P.alike.through cut split_ v holds covers h refTy ty t e U content type refers one plain
      (by rw [formal]; rfl) selected got⟩
  obtain ⟨t', one', leads⟩ := K0.selected
  rw [one] at one'
  cases one'
  obtain ⟨_, ver, _, _, at_ver, _⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll (R.setting src) v st)
    (tyOf := st.tyOf) leads (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rw [at_ver]
  rfl

/-- The reference leads to a place the walk went by, at the steps up to it, where the place
has steps. -/
theorem through_named (given : OperandPremises env start received m prior s f K fn rd q written)
    (runTargets : RunTargets R src m prior s f fn rd q written)
    (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out) {front more : SPath}
    (split_ : at_.path = front ++ more) (steps : at_.path ≠ []) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v)
    (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some refTy) (refers : (R.setting src).referent refTy = some ty) {e : Place} {U : Owned}
    (selected : selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
      (front.canonical st.canon) = some e) (got : ownedAt c.store e = some U) :
    RefKnown (R.setting src) st c v ref h ty ∧
      ({ root := none, through := some ref, path := front } : PlaceAt).Is st c v e := by
  obtain ⟨_, _, prem⟩ := given.premises
  have K0 := through_known given runTargets P cut holds covers content type refers (selected_among selected got) fun nowhere =>
    absurd nowhere steps
  have wf := (cut.stands.edge.formed prem.accepts prem.reads prem.laws).1
  refine ⟨K0, ⟨fun r root => absurd (show none = some r from root) (by simp), fun ref' goes => ?_⟩⟩
  have goes : some ref = some ref' := goes
  cases goes
  refine is_through prem.laws wf covers content type refers K0.valid K0.selected K0.kept K0.there K0.paths selected got
    (fun t one => through_alike P cut split_ holds covers content type refers K0 selected got one) fun t one other =>
      ⟨P.alike.address cut split_ v holds covers h refTy ty t e U content type refers one other
          (fun nowhere => absurd nowhere steps) selected got,
        K0.within t one other⟩

end Known

section Steps

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

variable (R src m prior s f fn rd q written) in
/-- A place found through a reference, with the acts that found it and the values there. -/
structure RefFound (p : Tree) (at_ : PlaceAt) (ref name : String) (fuel : Nat)
    (acts later : List (Act (R.setting src))) (st0 T : State (R.setting src)) (b c : ArrivalAt (R.setting src))
    (held out : SValuation → Prop) (v : SValuation) (h : Held) (refTy ty : (R.setting src).Ty) : Prop where
  is : p.prod = "place"
  walked : WalkedOn R src f fn rd q written p
  goes : at_.through = some ref
  found : placeActs rd name fuel p = some (acts, at_)
  edge : OnEdge R src m prior s f (acts ++ later) st0 b held
  placed : NamesPlaced rd.names f.readAct st0 b held
  taken : ActsTaken (R.setting src) st0 acts b c held out
  same : T = st0.applyAll acts
  use : at_.InUse T later
  row : ∃ recorded, InRow R src m prior s f recorded later T c out
  holds : out v
  covers : CoversUnder (R.setting src) T c v
  content : contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h
  type : T.tyOf (T.canon ref) = some refTy
  refers : (R.setting src).referent refTy = some ty

variable {p : Tree} {at_ : PlaceAt} {ref name : String} {fuel : Nat} {acts later : List (Act (R.setting src))}
  {st0 S T : State (R.setting src)} {b c c1 : ArrivalAt (R.setting src)} {held out mid : SValuation → Prop} {v : SValuation}
  {h : Held} {refTy ty : (R.setting src).Ty} {rest : List (Act (R.setting src))}

theorem RefFound.found_cut (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held
    out v h refTy ty) : FoundCut R src m prior s f fn rd q written p at_ later T c out :=
  ⟨F.is, F.walked, ⟨name, fuel, acts, st0, b, held, F.found, F.edge, F.placed, F.taken, F.same⟩, F.row⟩

theorem RefFound.cut (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held out v h
    refTy ty) : ThroughCut R src m prior s f fn rd q written p at_ ref [] later T c out := F.found_cut.through F.goes F.use

theorem RefFound.placed_after (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c
    held out v h refTy ty) : NamesPlaced rd.names f.readAct T c out := F.cut.placed

/-- A cut where a step is judged stands before the row. -/
theorem RefFound.stands (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held out v
    h refTy ty) {base : PathBase} {front : SPath}
    (cut : JudgedCut R src m prior s f rd acts later st0 b held T c out base front S rest c1 mid) :
    StandCut R src m prior s f rd rest later S c1 mid := by
  obtain ⟨recorded, row⟩ := F.row
  refine ⟨cut.edge, cut.empties, c, out, recorded, cut.taken, ?_⟩
  rw [← cut.is]
  exact row

/-- The judgments of a place below a reference that a later act goes to by the reference
read the value the walk found there. -/
theorem through_judged (given : OperandPremises env start received m prior s f K fn rd q written)
    (runTargets : RunTargets R src m prior s f fn rd q written)
    (P : ThroughPremises R src m prior s f fn rd q written)
    (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held out v h refTy ty)
    {front more : SPath} (split_ : at_.path = front ++ more) (steps : at_.path ≠ [])
    (cut : JudgedCut R src m prior s f rd acts later st0 b held T c out (.through ref) front S rest c1 mid)
    {e : Place} {U : Owned} {t : (R.setting src).Ty}
    (selected : selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v T)) ty h
      (front.canonical T.canon) = some e) (got : ownedAt c.store e = some U)
    (leads : pathTy (R.setting src) ty front = some t) :
    Judged (R.setting src) f.readAct S T c1 c v mid (.through ref) front U t := by
  obtain ⟨_, _, prem⟩ := given.premises
  have stands := F.stands cut
  have placed := F.placed_after
  obtain ⟨first, whole, makes, isS, taken1⟩ := cut.own ref rfl
  have cutIs := cut.is
  have covers := F.covers
  have content := F.content
  have type := F.type
  have use := F.use
  rw [cutIs] at placed covers content type use selected
  obtain ⟨wf, formedRest, formedLater, _, _, v1, holds1, covers1, folds, A⟩ := operands_after given cut.edge cut.taken
    cut.empties placed F.holds covers
  have found := F.found
  have edge0 := F.edge
  rw [whole] at found edge0
  have thr : ThroughCut R src m prior s f fn rd q written p at_ ref rest later S c1 mid := {
    is := F.is
    walked := F.walked
    through := F.goes
    acts := ⟨name, fuel, first, st0, b, held, found, makes, by rw [← List.append_assoc]; exact edge0, F.placed, taken1, isS⟩
    use
    stands }
  obtain ⟨ty1, typed1⟩ := thr.typed given
  have has_ := has_of_tyOf typed1
  have names := A.carried.names ref (RootTypes.known_of_ty typed1)
  have content1 : contentIn (evalAll (R.setting src) v1 S) (S.canon ref) = some h := by
    rw [names] at content
    exact (A.carried.content has_).symm.trans content
  have type1 : S.tyOf (S.canon ref) = some refTy := by
    rw [names] at type
    exact (A.carried.type has_).symm.trans type
  have selected1 := selected_back A cut.known selected
  have got1 := owned_filled A.store got
  obtain ⟨K1, is1⟩ := through_named given runTargets P thr split_ steps holds1 covers1 content1 type1 F.refers selected1 got1
  -- The state knows the reference's places, as the act that goes to the place is formed.
  have known : S.placesKnown ref = true := by
    obtain ⟨l1, act, l2, more', same, place⟩ := cut.use
    rw [same, FormsProof.actsFormed_append, Bool.and_eq_true] at formedLater
    have formedAct := formedLater.2
    simp only [State.actsFormed, Bool.and_eq_true] at formedAct
    refine placesKnown_before prem.laws wf (acts := rest ++ l1) ?_ type1 ?_
    · rw [FormsProof.actsFormed_append, Bool.and_eq_true]
      exact ⟨formedRest, formedLater.1⟩
    · rw [State.applyAll_append]
      exact placesKnown_act place formedAct.1
  -- At no step the reference holds one place, so its targets are not runs.
  have wholeAt : (S.lengthAt ⟨.through ref, front⟩).isSome = true → front ≠ [] ∨ S.startsInRun (.through ref) = false := by
    intro length
    by_cases empty : front = []
    · subst empty
      refine .inr ?_
      obtain ⟨t', one, leads'⟩ := K1.selected
      have among : t' ∈ (S.targetsOf S.nodes.length ref).filter
          (RefTarget.selected v1 (evalAll (R.setting src) v1 S)) := by
        rw [one]
        exact List.mem_singleton_self _
      have mem := (List.mem_filter.1 among).1
      have single : t'.capture.isRun = false := by
        obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v1)
          (memo := evalAll (R.setting src) v1 S) (tyOf := S.tyOf) leads' (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
          (fun _ _ => rfl) rfl
        cases h with
        | owned _ => exact source.elim
        | ref _ _ => exact source.ref_kind
        | range _ _ _ => cases selected1
      unfold State.lengthAt at length
      dsimp only at length
      have some_ : (S.targetsOf S.nodes.length ref).isEmpty = false := by
        cases targets : S.targetsOf S.nodes.length ref with
        | nil =>
          rw [targets] at mem
          cases mem
        | cons _ _ => rfl
      have notAll : (S.targetsOf S.nodes.length ref).all (·.capture.isRun) = false := by
        cases all : (S.targetsOf S.nodes.length ref).all (·.capture.isRun) with
        | false => rfl
        | true =>
          have one := List.all_eq_true.1 all t' mem
          rw [single] at one
          cases one
      rw [some_, notAll] at length
      simp only [Bool.false_eq_true, ↓reduceIte] at length
      cases none_ : (S.targetsOf S.nodes.length ref).all (!·.capture.isRun) with
      | false =>
        rw [none_] at length
        cases length
      | true =>
        show (S.targetsOf S.nodes.length ref).any (·.capture.isRun) = false
        rw [List.any_eq_false]
        intro x inside_
        have one := List.all_eq_true.1 none_ x inside_
        simpa using one
    · exact .inl empty
  have reads : ReadsAt S c1 v1 { root := none, through := some ref, path := front } e U :=
    reads_at prem.laws covers1 is1 (ownedAt_get got1) (fun r d root => by cases root)
      fun _ ref' h' t' ty' goes content' type' refers' => by
        cases goes
        rw [content1] at content'
        cases content'
        rw [type1] at type'
        cases type'
        rw [F.refers] at refers'
        cases refers'
        exact ⟨K1.there, fun _ _ => ⟨K1.selected, K1.kept⟩⟩
  have runs := cut.edge.runs_listed prem.accepts prem.reads prem.laws given.fn_
  have refers1 : (S.tyOf (S.canon ref)).bind (R.setting src).referent = some ty := by
    rw [type1, Option.bind_some]
    exact F.refers
  have based : (S.refReads ref front).isSome = true → PlaceBased (R.setting src) S c1 v1 ⟨.through ref, front⟩ U t :=
    fun given_ => based_through prem.laws wf runs covers1 (q := { root := none, through := some ref, path := front }) rfl rfl
      (fun name fresh => through_formed given_ known fresh) (ownedAt_get got1) is1.names reads (ty := t) (by
        rw [refers1, Option.bind_some]
        exact leads)
  rw [← cutIs] at A
  refine ⟨v1, holds1, covers1, folds, A, fun bound => based (through_bound prem.laws bound), fun length =>
    ⟨wholeAt length, fun n typedU long => ?_⟩⟩
  obtain ⟨t', one, resolves⟩ := K1.selected
  obtain ⟨t'', one', goes⟩ := is1.names.2 rfl ref rfl
  rw [one] at one'
  cases one'
  obtain ⟨r, at_len⟩ := Option.isSome_iff_exists.1 length
  obtain ⟨_, _, bound, _⟩ := lengthAt_whole at_len (wholeAt length)
  -- The version of the target's root has a value of its type, as a later act goes on from the place.
  have version : VersionTyped S v1 t'.root := read_version_typed covers1 fun _ formal => by
    obtain ⟨l1, act, l2, _, same, place⟩ := cut.use
    exact P.targets thr ⟨act, by rw [same]; exact List.mem_append_right _ List.mem_cons_self, _, place⟩ v1 holds1 covers1 t'
      one (by rw [formal]; rfl)
  exact length_through prem.laws wf runs covers1 content1 refers1 one resolves (K1.kept _ one) goes (ownedAt_get got1)
    version ((pathTy_canonical S.canon front ty).trans leads) typedU long based (by rw [bound]; rfl)

/-- The judgments of a place below a reference that a later act goes to by the parameter's
referent it refers to read the value the walk found there. -/
theorem root_judged (given : OperandPremises env start received m prior s f K fn rd q written)
    (P : ThroughPremises R src m prior s f fn rd q written)
    (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held out v h refTy ty)
    {r : String} (root : at_.root = some r) {d : FormalReads} (formal : T.formal? r = some d) {front : SPath}
    (cut : JudgedCut R src m prior s f rd acts later st0 b held T c out (.root r) front S rest c1 mid)
    (offsets : ∀ y ∈ SPath.subscripts front, OffsetTyped T v y) {e : Place} {U : Owned} {t : (R.setting src).Ty}
    (selected : selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v T)) ty h
      (front.canonical T.canon) = some e) (got : ownedAt c.store e = some U)
    (leads : pathTy (R.setting src) ty front = some t) :
    Judged (R.setting src) f.readAct S T c1 c v mid (.root r) front U t := by
  obtain ⟨_, _, prem⟩ := given.premises
  have stands := F.stands cut
  have placed := F.placed_after
  obtain ⟨typeR, _, captured⟩ := P.known F.cut root v F.holds F.covers h refTy ty F.content F.type F.refers
  obtain ⟨h', capture, same⟩ := captured d formal
  obtain ⟨ver, at_ver, type_ver⟩ := Option.bind_eq_some_iff.1 typeR
  have covers := F.covers
  have cutIs := cut.is
  subst cutIs
  obtain ⟨wf, _, _, formals, captures, v1, holds1, covers1, folds, A⟩ := operands_after given cut.edge cut.taken cut.empties
    placed F.holds covers
  have formal1 : S.formal? r = some d := (formals r).symm.trans formal
  have at1 : S.rootVer r = some ver := by
    rcases A.roots r with same' | ⟨_, own, _⟩
    · rw [← same']
      exact at_ver
    · rw [formal1] at own
      cases own
  have type1 : S.tyOf ver = some ty := (A.carried.type (A.carried.version at1)).symm.trans type_ver
  have capture1 : c1.capture d = some h' := (captures d).symm.trans capture
  rw [selected_same same] at selected
  have selected1 := selected_back A cut.known selected
  have got1 := owned_filled A.store got
  have named1 : formalPlace (R.setting src) S v1 c1 r front = some e := by
    unfold formalPlace
    simp only [formal1, at1, type1, capture1, Option.bind_eq_bind, Option.bind_some]
    exact selected1
  obtain ⟨l1, act, l2, more, split_, place⟩ := cut.use
  have mem : act ∈ later := by
    rw [split_]
    exact List.mem_append_right _ List.mem_cons_self
  have offsets1 : ∀ y ∈ SPath.subscripts front, OffsetTyped S v1 y := fun y hy =>
    offset_back A (cut.known y hy) (offsets y hy)
  have named := P.alike.root stands mem place formal1 v1 holds1 covers1 offsets1 e U named1 got1
  obtain ⟨valid, version⟩ := P.parameters stands mem place (by rw [formal1]; rfl) v1 holds1 covers1
  have captured1 := P.captures stands v1 holds1 covers1 r d (by rw [at1]; rfl) formal1
  have reads := formal_reads_at prem.laws covers1 formal1 valid captured1 named1
    (P.live.passed stands mem place formal1 v1 holds1 covers1) (ownedAt_get got1)
  -- A parameter captured one place unless it is of a range.
  have mode : (∃ p' ks, h' = .ref p' ks) → d.mode.isNone = true := by
    rintro ⟨p', ks, rfl⟩
    obtain ⟨_, _, agrees⟩ := covers1.2.2.2.1 (r, ver) (mem_of_lookup _ at1)
    have version := versionOf_of_agreement prem.laws agrees
    unfold VersionOf at version
    dsimp only at version
    rw [formal1] at version
    obtain ⟨h2, ty2, content2, _, typed2, _⟩ := version
    rw [← captured1, capture1] at content2
    cases content2
    unfold captureTyped at typed2
    simp only [Bool.and_eq_true] at typed2
    exact typed2.1.1
  have starts : d.mode.isNone = true ∨ ∃ i tail, front = .index i :: tail := by
    cases h' with
    | owned _ => cases selected
    | ref p' ks => exact .inl (mode ⟨p', ks, rfl⟩)
    | range _ _ _ =>
      cases front with
      | nil => cases selected
      | cons step tail =>
        cases step with
        | index i => exact .inr ⟨i, tail, rfl⟩
        | field _ => cases selected
        | payload _ _ => cases selected
  have type_ := (versionType_at wf at1 type1 front).trans leads
  have below : ∀ d', S.formal? r = some d' → FormalReadAt (R.setting src) S v1 c1 r front e U d' := fun d' formal' => by
    rw [formal1] at formal'
    cases formal'
    exact reads
  obtain ⟨based, subs⟩ := root_based given cut.edge covers1 cut.known ⟨l1, act, l2, more, split_, place⟩ named got1 type_
    (fun d' formal' => by
      rw [formal1] at formal'
      cases formal'
      exact starts) below
  refine ⟨v1, holds1, covers1, folds, A, fun _ => based, fun _ => ⟨?_, fun n typedU long =>
    length_root prem.laws wf covers1 based typedU long subs type_
      (measure_held prem.laws wf covers1 subs (ownedAt_get got1) (fun ty' type' => by
        rw [type_] at type'
        cases type'
        exact ⟨n, long⟩) below fun _ => version)⟩⟩
  · rcases starts with single | ⟨i, tail, rfl⟩
    · refine .inr ?_
      unfold State.startsInRun
      dsimp only
      have none_ : S.projectionOf r = none := by
        unfold State.projectionOf
        have none_ : d.mode = none := Option.isNone_iff_eq_none.1 single
        simp only [formal1, Option.bind_eq_bind, Option.bind_some, none_]
        rfl
      rw [none_]
      rfl
    · exact .inl (by simp)

/-- What acceptance settled of a step of a place through a reference holds of the value the
walk took the step of. -/
theorem ref_step (given : OperandPremises env start received m prior s f K fn rd q written)
    (runTargets : RunTargets R src m prior s f fn rd q written)
    (settles : PayloadsSettled R src f rd)
    (P : ThroughPremises R src m prior s f fn rd q written)
    (F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held out v h refTy ty)
    (offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y) {front tail : SPath} {step : SStep}
    (split_ : at_.path = front ++ step :: tail) {e : Place} {U : Owned} {t : (R.setting src).Ty}
    (selected : selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v T)) ty h
      (front.canonical T.canon) = some e) (got : ownedAt c.store e = some U)
    (leads : pathTy (R.setting src) ty front = some t) (typedU : (R.setting src).typed U t = true) :
    StepHolds (R.setting src) (offsetAt (R.setting src) T v) U t step := by
  have some_ : at_.path ≠ [] := by
    rw [split_]
    simp
  obtain ⟨act, mem, ⟨base, path⟩, reach, more, place⟩ := F.use.2.1.resolve_left some_
  obtain ⟨same, by_root, by_ref⟩ := paths_path reach
  have same : path = at_.path := same
  subst same
  have judges : ∀ {S rest c1 mid}, JudgedCut R src m prior s f rd acts later st0 b held T c out base front S rest c1 mid →
      Judged (R.setting src) f.readAct S T c1 c v mid base front U t := by
    intro S rest c1 mid cut
    cases base with
    | through ref' =>
      have goes := by_ref ref' rfl
      rw [F.goes] at goes
      cases goes
      exact through_judged given runTargets P F split_ some_ cut selected got leads
    | root r =>
      have root := by_root r rfl
      cases formal : T.formal? r with
      | some d =>
        exact root_judged given P F root formal cut (fun y hy => offsets y (by
          rw [split_, subscripts_append]
          exact List.mem_append_left _ hy)) selected got leads
      | none =>
        obtain ⟨typeR, own, _⟩ := P.known F.cut root v F.holds F.covers h refTy ty F.content F.type F.refers
        obtain ⟨p0, ks, rfl, at_place⟩ := own formal
        obtain ⟨ver, at_ver, type_ver⟩ := Option.bind_eq_some_iff.1 typeR
        obtain ⟨W, r', ty', here, _, walk, there⟩ := selected_ref selected got
        rw [walk_renamed] at walk
        have same := Writes.walk_type walk
        rw [leads] at same
        cases same
        exact own_judged given cut F.placed_after formal F.holds F.covers at_place here at_ver type_ver walk there
  cases step with
  | field _ => trivial
  | payload u g =>
    exact step_payload given settles F.found reach F.edge F.same F.taken ⟨act, mem, more, place⟩ split_ typedU judges
  | index i =>
    exact step_index given F.found reach F.edge F.same F.taken ⟨act, mem, more, place⟩ offsets split_ typedU judges

end Steps

end DescribeProof
end Kernel
