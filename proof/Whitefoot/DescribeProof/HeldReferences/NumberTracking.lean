module

public import Whitefoot.DescribeProof.HeldReferences.LocalLengths
public import Whitefoot.DescribeProof.HeldReferences.NumberFlow
public import Whitefoot.DescribeProof.HeldReferences.Edges
public import Whitefoot.DescribeProof.HeldReferences.NumberBase
public import Whitefoot.DescribeProof.HeldReferences.TypedOpen

/-! # Keeping each kind of reference at a point

A reference is an ordinary one, the length of the selection a formal
captured, or the length of a selection from a map the activation reaches
itself. -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open Kernel.WaysKept

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s t : Store}
  {A : Place → σ.Ty → Prop} {x : String}

/-- The projection's elements are separate from the scalar. Thus an
ordinary path into a projection cannot start at the number. -/
def NumberRoot (st : State σ) (v : SValuation) (tg : RefTarget) (q : Place) : Prop :=
  tg.path = [] ∧ tg.projection = st.projectionOf tg.root ∧ ∃ c g, st.projectionOf tg.root = some c ∧ contentIn (evalAll σ v st) c = some g ∧
    ∀ y ∈ heldPlaces g, y.overlaps q = false

/-- No element of the captured run is at or above the map the number is of. -/
theorem NumberRoot.outside {tg : RefTarget} {word : EntriesWord} {c : String} (root : NumberRoot st v tg word.place)
    (proj : st.projectionOf tg.root = some c) (g : Held) (cap : contentIn (evalAll σ v st) c = some g) :
    ∀ y ∈ heldPlaces g, y.covers word.map = false := by
  obtain ⟨_, _, c', g', proj', cap', apart⟩ := root
  obtain rfl := Option.some.inj (proj'.symm.trans proj)
  obtain rfl := Option.some.inj (cap'.symm.trans cap)
  intro y hy
  refine Bool.eq_false_iff.mpr fun over => ?_
  exact absurd (Bool.or_eq_true_iff.mpr (.inl (covers_through over (ov_covers_below word.map _))))
    (Bool.eq_false_iff.mp (apart y hy))

theorem NumberRoot.move {T : State σ} {w : SValuation} {tg : RefTarget} {q : Place}
    (was : NumberRoot st v tg q) (alike : ClauseReads.TargetAlike st T v w tg) : NumberRoot T w tg q := by
  obtain ⟨path, recorded, c, g, proj, value, separate⟩ := was
  exact ⟨path, recorded.trans alike.proj.symm, c, g, alike.proj.trans proj, (alike.parent _ proj).trans value, separate⟩

/-- Keep the scalar's actual content. The type and the selection are
needed only under the same hypotheses as for an ordinary reference.
A borrow from the incoming projection starts at the projection itself.
Keep that fact through every change of name. -/
def TracksNumber (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) : Prop :=
  ∃ q ks, contentIn (evalAll σ v st) x = some (.ref q ks) ∧
    ∀ t ty, st.tyOf x = some t → σ.referent t = some ty → st.placesKnown x = true →
      SelectsLength st v s x q ks ty ∧
      ∀ tg ∈ (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)),
        NumberRoot st v tg q ∧ ∀ z : EntriesWord, z.held = .ref q ks → Wordlike σ s A (z.map.below [Layout.lengths])

def TracksEither (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) : Prop :=
  (Tracked σ st v s A x ∧ TracksRun st v s A x) ∨ TracksNumber st v s A x ∨ TracksLocal σ st v s A x

abbrev AliveNumbers (st : State σ) (v : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop) :=
  AliveWith σ st v a A (TracksEither st v a.store A)

theorem Inactive.either (no : Inactive st v x) : TracksEither st v s A x :=
  .inl ⟨no.tracked, fun _ _ _ _ _ hv ht hr hk => (no _ _ _ hv ht hr hk).elim⟩

/-- A selection inherits the walk to its map, including a subscript in the
caller's path. Only a formal's own count has no such walk. -/
theorem TracksEither.base (track : TracksEither st v s A x)
    {h : Held} {u ty : σ.Ty} (content : contentIn (evalAll σ v st) x = some h)
    (typed : st.tyOf x = some u) (ref : σ.referent u = some ty) (known : st.placesKnown x = true)
    {tg : RefTarget} (mem : tg ∈ (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)))
    (nonempty : tg.path ≠ []) :
    ∀ p ver baseTy parent, v.place tg.root = some p → st.rootVer tg.root = some ver →
      st.tyOf ver = some baseTy → parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent →
      ∀ y ∈ parent.typedPlaces baseTy, (∃ z ∈ anchors h, y.1.covers z = true) → Placed σ s A y := by
  rcases track with ⟨ordinary, _⟩ | ⟨_, _, _, number⟩ | here
  · obtain ⟨target, one, settled⟩ := ordinary h u ty content typed ref known
    rw [one, List.mem_singleton] at mem
    subst tg
    exact fun p ver b par hp hr ht hb y hy ⟨z, hz, up⟩ => settled.base p ver b par hp hr ht hb y hy ⟨z, .inl hz, up⟩
  · exact (nonempty (((number u ty typed ref known).2 tg mem).1.1)).elim
  · obtain ⟨target, one, localLength⟩ := here h u ty content typed ref known
    rw [one, List.mem_singleton] at mem
    subst tg
    obtain ⟨_, _, settled⟩ := localLength.saved
    exact fun p ver b par hp hr ht hb y hy ⟨z, hz, up⟩ => settled.base p ver b par hp hr ht hb y hy ⟨z, .inl hz, up⟩

theorem TracksEither.selected (track : TracksEither st v s A x) (laws : StateLaws σ)
    {h : Held} {u ty : σ.Ty} (content : contentIn (evalAll σ v st) x = some h)
    (typed : st.tyOf x = some u) (ref : σ.referent u = some ty) (known : st.placesKnown x = true) :
    SelectedSource σ st v s x h ty ∧ RunInSlots σ st v x h ∧
    ∀ tg ∈ (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)),
      CountedPath σ st v tg.path := by
  rcases track with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · obtain ⟨sel, slots⟩ := ordinary.selected content typed ref known
    obtain ⟨tg, one, settled⟩ := ordinary h u ty content typed ref known
    refine ⟨sel, slots, fun y mem => ?_⟩
    rw [one, List.mem_singleton] at mem
    subst y
    exact settled.fixed.counted
  · obtain rfl := Option.some.inj (content.symm.trans value)
    obtain ⟨sel, counted⟩ := number u ty typed ref known
    refine ⟨(sel.facts laws).1, (fun _ _ _ eq => nomatch eq), fun tg mem => ?_⟩
    rw [(counted tg mem).1.1]
    exact fun _ h => nomatch h
  · exact here.selected content typed ref known

/-- Only an actual, marked scalar of the projected root's own selection needs a table
comparison beyond the ordinary covered places. -/
def NumberTables (st : State σ) (v : SValuation) (s t : Store) (x : String) : Prop :=
  ∀ u ty, st.tyOf x = some u → σ.referent u = some ty → st.placesKnown x = true →
    ∀ q ks, contentIn (evalAll σ v st) x = some (.ref q ks) → SelectsLength st v s x q ks ty →
    ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      OwnTables st v s t tg (.ref q ks)

theorem TracksEither.wait (track : TracksEither st v s A x) (laws : StateLaws σ)
    {a : ArrivalAt σ} (cover : CoversUnder σ st a v) (same : Shared (coverPlaces σ st v a) s t)
    (inside : ∀ y ty, A y ty → ∃ z ∈ coverPlaces σ st v a, z.covers y = true)
    (tables : NumberTables st v s t x) : TracksEither st v t A x := by
  rcases track with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · exact .inl ⟨tracked_shared cover same inside ordinary, runs.change fun _ _ _ _ _ _ _ _ _ safe =>
      safe.shared same inside⟩
  · refine .inr (.inl ⟨q, ks, value, fun u ty typed ref known => ?_⟩)
    obtain ⟨sel, counted⟩ := number u ty typed ref known
    refine ⟨sel.wait laws cover same (tables u ty typed ref known q ks value sel), fun tg mem =>
      ⟨(counted tg mem).1, fun z eq => wordlike_shared same inside ((counted tg mem).2 z eq)⟩⟩
  · exact .inr (.inr (here.map fun _ _ _ _ was => was.shared laws cover same inside))

theorem aliveNumbers_wait (laws : StateLaws σ) {a b : ArrivalAt σ} (unmarked : b.saved = none) (cover : CoversUnder σ st b v)
    (entry : b.entry = a.entry) (place : b.place = a.place) (same : Shared (coverPlaces σ st v a) a.store b.store)
    (valid : ∀ r ver p, (r, ver) ∈ st.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true)
    (al : AliveNumbers st v a A)
    (tables : ∀ r ver p, (r, ver) ∈ st.roots → a.place r = some p → σ.refValid b.history p.root = true →
      NumberTables st v a.store b.store ver) : AliveNumbers st v b A := by
  refine aliveWith_settled unmarked entry place same valid al ?_ ?_
  · intro r ver mem referent
    apply Inactive.either
    intro h u ty _ typed ref known
    rw [al.clean r ver u mem (.inr referent) typed (by rw [ref]; rfl)] at known
    cases known
  · intro r ver p mem at_ still tracked
    refine tracked.wait laws cover (fun y hy => same y ((cover_places place).1 hy)) ?_ (tables r ver p mem at_ still)
    intro y ty one
    obtain ⟨z, hz, over⟩ := al.inside y ty one
    exact ⟨z, (cover_places place).2 hz, over⟩

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

theorem TracksEither.copy {y : String} (track : TracksEither st v s A y)
    (targets : st.targetsOf st.nodes.length x = st.targetsOf st.nodes.length y)
    (known : st.placesKnown x = st.placesKnown y) (types : st.tyOf x = st.tyOf y)
    (value : contentIn (evalAll σ v st) x = contentIn (evalAll σ v st) y) : TracksEither st v s A x := by
  unfold TracksEither Tracked TracksRun TracksNumber TracksLocal SelectsLength at *
  rw [targets, known, types, value]
  exact track

theorem TracksEither.join {y j : String} {ins : List String} {i : Nat} {t : σ.Ty}
    (track : TracksEither st v s A y) (wf : st.WellFormed = true)
    (took : v.took j = some i) (input : ins[i]? = some y)
    (node : (⟨x, .ver (.joined j ins), t⟩ : SNode σ) ∈ st.nodes)
    (types : st.tyOf x = st.tyOf y) : TracksEither st v s A x := by
  rcases track with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · refine .inl ⟨tracked_joined wf took input node types ordinary, ?_⟩
    intro m es ks u ty value typed ref known tg mem
    have same := (node_content wf v node).trans (joined_content st v (evalAll σ v st) x t took input)
    obtain ⟨hy, active⟩ := joined_selected wf node input took (evalAll σ v st) known
    rw [active] at mem
    obtain ⟨old, among, rfl⟩ := List.mem_map.mp mem
    obtain ⟨root, safe⟩ := runs m es ks u ty (same.symm.trans value) (types.symm.trans typed) ref hy old among
    exact ⟨root.retarget rfl rfl (id), safe⟩
  rotate_left
  · exact .inr (.inr (here.join wf took input node types))
  have same := (node_content wf v node).trans (joined_content st v (evalAll σ v st) x t took input)
  refine .inr (.inl ⟨q, ks, same.trans value, fun u ty typed ref known => ?_⟩)
  obtain ⟨hy, active⟩ := joined_selected wf node input took (evalAll σ v st) known
  obtain ⟨sel, counted⟩ := number u ty (types.symm.trans typed) ref hy
  refine ⟨sel.join wf node input took known, fun tg mem => ?_⟩
  rw [active] at mem
  obtain ⟨old, among, rfl⟩ := List.mem_map.mp mem
  exact counted old among

theorem TracksEither.extend {T : State σ} {w : SValuation} (track : TracksEither st v s A x)
    (wf : st.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (formal : ∀ r, T.formal? r = st.formal? r)
    (keeps : KeepsInputs st v w) (took : w.took = v.took)
    (place : ∀ r, (st.rootVer r).isSome = true → w.place r = v.place r) (has : st.has x = true)
    (roots : ∀ tg h ty, contentIn (evalAll σ v st) x = some h → targetAt σ st v s tg h ty = true → ∀ k b,
      st.rootVer tg.root = some k → st.tyOf k = some b → ∃ k', T.rootVer tg.root = some k' ∧ T.tyOf k' = some b) :
    TracksEither T w s A x := by
  rcases track with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · refine .inl ⟨tracked_move wf well sub formal keeps took place has roots ordinary, ?_⟩
    intro m es ks u ty value typed ref known y mem
    rw [tyOf_cases wf well sub (.inl has)] at typed
    rw [known_in wf well sub has] at known
    rw [content_kept wf well sub keeps has] at value
    obtain ⟨tg, one, old⟩ := ordinary _ u ty value typed ref known
    obtain ⟨next, alike⟩ := target_move wf wf well (fun _ h => h) sub (fun _ => rfl) formal keeps took
      (place tg.root) has (roots tg _ _ value old.at_) one old.at_
    rw [next, List.mem_singleton] at mem
    subst y
    obtain ⟨key, safe⟩ := runs m es ks u ty value typed ref known tg (by rw [one]; exact List.mem_cons_self)
    exact ⟨key.move alike, safe⟩
  rotate_left
  · exact .inr (.inr (here.extend wf well sub formal keeps took place has roots))
  refine .inr (.inl ⟨q, ks, (content_kept wf well sub keeps has).trans value, fun u ty typed ref known => ?_⟩)
  rw [tyOf_cases wf well sub (.inl has)] at typed
  rw [known_in wf well sub has] at known
  obtain ⟨⟨tg, one, length, other, hit⟩, counted⟩ := number u ty typed ref known
  obtain ⟨next, alike⟩ := target_move wf wf well (fun _ h => h) sub (fun _ => rfl) formal keeps took
    (place tg.root) has (roots tg _ _ value hit) one hit
  refine ⟨⟨tg, next, length, other, (alike.at_ _ _ _).trans hit⟩, fun y mem => ?_⟩
  rw [next, List.mem_singleton] at mem
  subst y
  have was := counted tg (by rw [one]; exact List.mem_cons_self)
  exact ⟨was.1.move alike, was.2⟩

open JoinStages JoinCovered

theorem aliveNumbers_join {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} {a : ArrivalAt σ} (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) :
    AliveNumbers J (v.atJoin S a j i) { a with took := fun z => if z == j then some i else a.took z } A := by
  refine aliveWith_join take fresh common cover al (fun _ => Inactive.either) ?_ ?_
  · intro x has roots was
    have wf := take.wf S take.mem
    have formal := JoinCovered.formal_same wf take.jwf take.known
    rcases was with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
    · refine .inl ⟨tracked_atJoin wf take.jwf take.sub formal fresh i a has (fun tg _ _ _ _ => roots tg) ordinary, ?_⟩
      intro m es ks t ty value typed ref known tg mem
      have keeps := Identities.keeps_atJoin fresh v a i
      rw [tyOf_cases wf take.jwf take.sub (.inl has)] at typed
      rw [known_in wf take.jwf take.sub has] at known
      rw [content_kept wf take.jwf take.sub keeps has] at value
      rw [selected_atJoin wf take.jwf take.sub fresh i v a has] at mem
      obtain ⟨key, safe⟩ := runs m es ks t ty value typed ref known tg mem
      have listed := (List.mem_filter.mp mem).1
      obtain ⟨target, one, old⟩ := ordinary _ t ty value typed ref known
      rw [one, List.mem_singleton] at mem
      subst target
      have alike := target_alike wf wf take.jwf (fun _ h => h) take.sub (fun _ => rfl) formal keeps
        (targetsOf_ok (wellFormed_iff.mp wf) _ _ _ listed) (fun _ => rfl) (roots tg) old.at_
      exact ⟨key.move alike, safe⟩
    rotate_left
    · exact .inr (.inr (here.atJoin wf take.jwf take.sub formal fresh i a has roots))
    have keeps := Identities.keeps_atJoin fresh v a i
    refine .inr (.inl ⟨q, ks, (content_kept wf take.jwf take.sub keeps has).trans value, fun t ty typed ref known => ?_⟩)
    rw [tyOf_cases wf take.jwf take.sub (.inl has)] at typed
    rw [known_in wf take.jwf take.sub has] at known
    obtain ⟨sel, counted⟩ := number t ty typed ref known
    refine ⟨sel.atJoin (a := a) wf take.jwf take.sub formal fresh i has (fun tg _ => roots tg), ?_⟩
    intro tg mem
    rw [selected_atJoin wf take.jwf take.sub fresh i v a has] at mem
    have was := counted tg mem
    have listed := (List.mem_filter.mp mem).1
    obtain ⟨target, one, _, _, hit⟩ := sel
    rw [one, List.mem_singleton] at mem
    subst target
    have alike := target_alike wf wf take.jwf (fun _ h => h) take.sub (fun _ => rfl) formal keeps
      (targetsOf_ok (wellFormed_iff.mp wf) _ _ _ listed) (fun _ => rfl) (roots tg) hit
    exact ⟨was.1.move alike, was.2⟩
  · intro x y ins ty input node types was
    exact was.join take.jwf take.took input node types

def NumberPoint (P : Prop) (S : State σ) (u : SValuation) (a : ArrivalAt σ) : Prop :=
  (∃ A, AliveNumbers S u a A) ∧ (P → TypedAt S u a)

variable {R : Reader} {src : SourceProgram} {ms : List (Machine SourcePt)} {P : Prop}

/-- The wait obligation for the point induction. Only a surviving
binding at the machine supplying the new store needs the comparison. -/
theorem numberPoint_wait (know : FormalsApart.RunsKnown R src) {strand : StrandId} {act : ActId}
    {p : SPt} {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (trace : R.Traced src strand act ms p a inputs)
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ReadingAt R src strand act ms p a b inputs)
    (tables : ∀ S, R.stateAt src p = some S → ∀ u, inputs u → CoversUnder (R.setting src) S a u →
      CoversUnder (R.setting src) S b u → ∀ A, AliveNumbers S u a A →
      ∀ r ver q, (r, ver) ∈ S.roots → a.place r = some q → (R.setting src).refValid b.history q.root = true →
        NumberTables S u a.store b.store ver)
    (was : HoldsInState R src (NumberPoint P) p a inputs) : HoldsInState R src (NumberPoint P) p b inputs := by
  intro S state u hu cover
  obtain ⟨before, same, prior⟩ := settled_from know trace settled valid took read.read state cover
  obtain ⟨⟨A, al⟩, typed⟩ := was S state u hu before
  have keep := tables S state u hu before cover A al
  have unmarked : b.saved = none := by
    obtain ⟨_, _, _, _, rfl⟩ := read.read
    rfl
  refine ⟨⟨A, aliveNumbers_wait know.laws unmarked cover settled.1 settled.2.1 same prior al keep⟩, ?_⟩
  intro hp r ver q h t ty mem at_ still content type ref known
  rw [settled.2.1] at at_
  cases own : referentBinding r with
  | some x =>
    rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) type (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have earlier := prior r ver q mem own at_ still
    rcases al.held r ver q mem at_ earlier with ⟨ordinary, runs⟩ | ⟨z, ks, value, number⟩ | here
    · obtain ⟨_, _, target⟩ := ordinary h t ty content type ref known
      exact referent_shared (b := b) before same target.at_ target.fixed.noLength
        (typed hp r ver q h t ty mem at_ earlier content type ref known)
    · obtain rfl := Option.some.inj (content.symm.trans value)
      have sel := (number t ty type ref known).1
      exact ((sel.wait know.laws before same (keep r ver q mem at_ still t ty type ref known z ks value sel)).facts know.laws).2.2
    · obtain ⟨tg, _, was⟩ := here h t ty content type ref known
      exact (was.shared know.laws before same al.inside).typed know.laws

end Kernel.DescribeProof.HeldReferences
