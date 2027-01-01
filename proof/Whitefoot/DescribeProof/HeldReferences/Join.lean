module

public import Whitefoot.DescribeProof.HeldReferences.Typed
public import Whitefoot.StateProof.JoinParts

/-!
# The reference a joined version holds

Recording the input taken does not change which targets of a name in
that input are active. If the join makes a new version for a root, its
selected target is the input's with one condition added. That condition
does not affect how the target resolves in the store.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting}

/-- Conditions on a target come either from the node that stored the
target or from a joined version on the way to it. -/
theorem target_unnamed {S : State σ} {j : String} (fresh : S.namesJoin j = false) :
    ∀ (n : Nat) (x : String), ∀ t ∈ S.targetsOf n x, condNamesJoin t.cond j = false
  | 0, _, _, mem => by cases mem
  | n + 1, x, t, mem => by
    unfold State.targetsOf State.targetsVia at mem
    split at mem
    · cases mem
    · next node found =>
      have free := (namesJoin_parts fresh).2.2 node (node?_mem found).1
      obtain ⟨name, kind, ty⟩ := node
      unfold State.targetInputs at mem
      dsimp only at mem
      split at mem
      · next ts =>
        subst_vars
        change ts.any (fun u : RefTarget => condNamesJoin u.cond j) = false at free
        simpa using List.any_eq_false.1 free t mem
      · next ts =>
        subst_vars
        change ts.any (fun u : RefTarget => condNamesJoin u.cond j) = false at free
        simpa using List.any_eq_false.1 free t mem
      · exact target_unnamed fresh n _ t mem
      · exact target_unnamed fresh n _ t mem
      · exact target_unnamed fresh n _ t mem
      · next j' _ =>
        subst_vars
        obtain ⟨⟨y, i⟩, _, incoming⟩ := List.mem_flatMap.1 mem
        change t ∈ (S.targetsOf n y).map (fun u => { u with cond := ⟨j', i⟩ :: u.cond }) at incoming
        obtain ⟨u, hm, rfl⟩ := List.mem_map.1 incoming
        change (j' == j) = false at free
        change ((j' == j) || condNamesJoin u.cond j) = false
        rw [free, target_unnamed fresh n y u hm, Bool.false_or]
      · cases mem

/-- Setting the new join input leaves the selected alternatives of
each old reference unchanged, including its choice at an older header. -/
theorem selected_atJoin {S J : State σ} (wS : S.WellFormed = true) (wJ : J.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ J.nodes) {j : String} (fresh : S.namesJoin j = false)
    (i : Nat) (v : SValuation) (a : ArrivalAt σ) {x : String} (has : S.has x = true) :
    (J.targetsOf J.nodes.length x).filter
      (RefTarget.selected (v.atJoin S a j i) (evalAll σ (v.atJoin S a j i) J)) =
      (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) := by
  have keeps := Identities.keeps_atJoin fresh v a i
  have ok := targetsOf_ok (wellFormed_iff.1 wS) S.nodes.length x
  rw [targets_in wS wJ sub has]
  refine List.filter_congr fun u hu => ?_
  have cond : (v.atJoin S a j i).holds u.cond = v.holds u.cond :=
    holds_retook v j (some i) u.cond (target_unnamed fresh _ _ _ hu)
  unfold RefTarget.selected
  rw [cond]
  cases choice : u.choice with
  | none => rfl
  | some c =>
    have named : S.has c = true := choice_has (ok u hu) c (by rw [choice]; exact List.mem_cons_self)
    change (_ && (contentIn (evalAll σ (v.atJoin S a j i) J) c).isSome) =
      (_ && (contentIn (evalAll σ v S) c).isSome)
    rw [content_kept wS wJ sub keeps named]

/-- A previous reference still selects the same target when the new
join's input number is set. Its root must have a version of the same
type in the new state. -/
theorem tracked_atJoin {S J : State σ} (wS : S.WellFormed = true) (wJ : J.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ J.nodes) (formal : ∀ r, J.formal? r = S.formal? r)
    {j : String} (fresh : S.namesJoin j = false) (i : Nat) {v : SValuation} (a : ArrivalAt σ)
    {x : String} (has : S.has x = true) {A : Place → σ.Ty → Prop}
    (roots : ∀ tg h ty, contentIn (evalAll σ v S) x = some h → targetAt σ S v a.store tg h ty = true →
      ∀ k b, S.rootVer tg.root = some k → S.tyOf k = some b → ∃ k', J.rootVer tg.root = some k' ∧ J.tyOf k' = some b)
    (was : Tracked σ S v a.store A x) : Tracked σ J (v.atJoin S a j i) a.store A x := by
  intro h t ty content typed ref known
  have keeps := Identities.keeps_atJoin fresh v a i
  rw [content_kept wS wJ sub keeps has] at content
  rw [tyOf_cases wS wJ sub (.inl has)] at typed
  rw [known_in wS wJ sub has] at known
  obtain ⟨tg, one, settled⟩ := was h t ty content typed ref known
  have ok := targetsOf_ok (wellFormed_iff.1 wS) S.nodes.length x
  have mem : tg ∈ S.targetsOf S.nodes.length x :=
    (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S))
      by rw [one]; exact List.mem_cons_self)).1
  have alike := target_alike wS wS wJ (fun _ h => h) sub (fun _ => rfl) formal keeps (ok tg mem)
    (fun _ => rfl) (roots tg h ty content settled.at_) settled.at_
  refine ⟨tg, ?_, settled_move alike settled⟩
  exact (selected_atJoin wS wJ sub fresh i v a has).trans one

/-- The new condition distinguishes inputs but reads no part of the store. -/
theorem settled_cond {S : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget}
    {h : Held} {ty : σ.Ty} (was : Settled σ S v s A tg h ty) (c : Cond) :
    Settled σ S v s A { tg with cond := c } h ty :=
  ⟨was.at_, was.places, was.word, was.base, was.source,
    ⟨was.fixed.proj, was.fixed.proper, was.fixed.apart, was.fixed.source, was.fixed.slots, was.fixed.sunk,
      was.fixed.counted, was.fixed.noLength⟩⟩

/-- No version a target was formed at is asked for where it is settled. -/
theorem settled_ver {S : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget}
    {h : Held} {ty : σ.Ty} (was : Settled σ S v s A tg h ty) (ver : String) :
    Settled σ S v s A { tg with ver } h ty :=
  ⟨was.at_, was.places, was.word, was.base, was.source,
    ⟨was.fixed.proj, was.fixed.proper, was.fixed.apart, was.fixed.source, was.fixed.slots, was.fixed.sunk,
      was.fixed.counted, was.fixed.noLength⟩⟩

open JoinStages JoinCovered

/-- A join either uses the root's old version directly or puts its
name at the input taken in the new version's list. -/
theorem join_input {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} (take : Take j fork inputs i k S first J v) {rv : String × String} (mem : rv ∈ J.roots) :
    ∃ y, S.rootVer rv.1 = some y ∧ J.tyOf rv.2 = J.tyOf y ∧
      (rv.2 = y ∨ (rv.2 = joinedVer j rv.1 ∧ ∃ (ins : List String) (ty : σ.Ty), ins[i]? = some y ∧
        (⟨rv.2, .ver (.joined j ins), ty⟩ : SNode σ) ∈ J.nodes)) := by
  rw [take.grows.roots] at mem
  rcases joinVersions_roots j inputs _ _ take.baseHas rv mem with ⟨q, hq, rfl⟩ | ⟨hm, no⟩
  · obtain ⟨y, from_⟩ := take.rootJoined q hq
    obtain ⟨ty, typed⟩ := tyOf_of_has (take.baseHas q hq)
    have node := joinVersions_nodes j inputs _ _ take.baseHas (fun q' _ => take.baseNew q'.1)
      take.rootsOnce q hq ty typed
    refine ⟨y, from_.root, from_.type, .inr ⟨rfl, _, ty, ?_, take.grows.nodes.subset node⟩⟩
    rw [List.getElem?_map, take.input]
    simp [from_.root]
  · refine ⟨rv.2, ?_, rfl, .inl rfl⟩
    cases all : (liveInputs σ inputs).all fun (_, s) => s.rootVer rv.1 == some rv.2 with
    | true => exact beq_iff_eq.1 (List.all_eq_true.1 all (i, S) take.taken)
    | false =>
      have joined : rv ∈ joinedRoots (liveInputs σ inputs) first :=
        List.mem_filter.2 ⟨hm, by show (!_) = true; rw [all]; rfl⟩
      exact absurd rfl (no rv joined)

/-- All the data of the reference are inherited together from the input
taken, including the slots of a slice of a saved range. -/
theorem tracked_joined {J : State σ} (wf : J.WellFormed = true) {v : SValuation} {j x y : String}
    {ins : List String} {i : Nat} {t : σ.Ty} (took : v.took j = some i) (input : ins[i]? = some y)
    (node : (⟨x, .ver (.joined j ins), t⟩ : SNode σ) ∈ J.nodes) (types : J.tyOf x = J.tyOf y)
    {s : Store} {A : Place → σ.Ty → Prop} (was : Tracked σ J v s A y) : Tracked σ J v s A x := by
  intro h tx ty content typed ref known
  obtain ⟨hy, active⟩ := joined_selected wf node input took (evalAll σ v J) known
  have same : contentIn (evalAll σ v J) x = contentIn (evalAll σ v J) y :=
    (node_content wf v node).trans (joined_content J v (evalAll σ v J) x t took input)
  obtain ⟨tg, one, settled⟩ := was h tx ty (same.symm.trans content) (types.symm.trans typed) ref hy
  refine ⟨_, ?_, settled_cond settled (⟨j, i⟩ :: tg.cond)⟩
  rw [active, one]
  rfl

/-- When the roots of the input are common to the live inputs, each
gets a version in the join. A root need not keep its old version. -/
theorem join_retains {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} (take : Take j fork inputs i k S first J v)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (r ver : String) (mem : (r, ver) ∈ S.roots) : ∃ x, J.rootVer r = some x := by
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.1 (common r ver mem (k, first) take.live)
  have base : (r, x) ∈ commonRoots (liveInputs σ inputs) first :=
    List.mem_filter.2 ⟨mem_of_lookup _ found, List.all_eq_true.2 (common r ver mem)⟩
  have has : (baseOf j fork inputs first).rootVer r ≠ none := lookup_ne_none (x := r) (b := x) _ base
  have kept := joinVersions_keeps j inputs r (joinedRoots (liveInputs σ inputs) first) _ has
  unfold State.rootVer
  rw [take.grows.roots]
  change ∃ x, (versionsOf j fork inputs first).rootVer r = some x
  cases result : (versionsOf j fork inputs first).rootVer r with
  | none => exact absurd result kept
  | some y => exact ⟨y, rfl⟩

/-- The join changes only the input number on the arrival. Keep the
same set of places, transporting each reference first to the joined
state at its old name, then to the version the join gave its root. -/
theorem aliveWith_join {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} {a : ArrivalAt σ} (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} {before after : String → Prop}
    (al : AliveWith σ S v a A before)
    (empty : ∀ ver, Inactive J (v.atJoin S a j i) ver → after ver)
    (move : ∀ x, S.has x = true → (∀ tg : RefTarget, ∀ old ty,
      S.rootVer tg.root = some old → S.tyOf old = some ty →
        ∃ new, J.rootVer tg.root = some new ∧ J.tyOf new = some ty) → before x → after x)
    (joined : ∀ x y (ins : List String) ty, ins[i]? = some y →
      (⟨x, .ver (.joined j ins), ty⟩ : SNode σ) ∈ J.nodes →
      J.tyOf x = J.tyOf y → after y → after x) :
    AliveWith σ J (v.atJoin S a j i) { a with took := fun z => if z == j then some i else a.took z } A after := by
  let b := { a with took := fun z => if z == j then some i else a.took z }
  let w := v.atJoin S a j i
  have wf := take.wf S take.mem
  have formal := JoinCovered.formal_same wf take.jwf take.known
  have keeps := Identities.keeps_atJoin fresh v a i
  have retained := join_retains take common
  have carried : CarriedWith σ S v a A J w b A (fun _ => True) before after := by
    refine ⟨take.jwf, take.sub, keeps, rfl, fun x has _ tracked => ?_, fun _ _ _ _ _ _ spot => ⟨spot, id⟩⟩
    refine move x has (fun tg old ty root typed => ?_) tracked
    obtain ⟨new, at_⟩ := retained tg.root old (mem_of_lookup _ root)
    obtain ⟨y, here, types, _⟩ := join_input take (rv := (tg.root, new)) (mem_of_lookup _ at_)
    have eq : y = old := Option.some.inj (here.symm.trans root)
    subst y
    have oldHas := has_of_isVer (wf_rootVer wf (tg.root, old) (mem_of_lookup _ root))
    exact ⟨new, at_, types.trans ((tyOf_cases wf take.jwf take.sub (.inl oldHas)).trans typed)⟩
  refine aliveWith_next wf cover empty al carried al.aligned ?_ (fun r _ h => (formal r).symm.trans h) ?_
    (fun _ _ _ _ _ _ _ _ _ _ still => ⟨still, trivial⟩) ?_
  · intro x tx spot
    obtain ⟨y, mem, over⟩ := al.inside x tx spot
    refine ⟨y, cover_kept wf take.jwf take.sub keeps (fun r ver root => ?_) mem, over⟩
    obtain ⟨z, at_⟩ := retained r ver root
    exact .inr ⟨⟨z, mem_of_lookup _ at_⟩, formal r, rfl⟩
  · intro _ _ d _ _ entered
    obtain ⟨y, here, _, from_⟩ := join_input take (rv := (d.parameter, entryVerName d.parameter))
      (mem_of_lookup _ entered)
    rcases from_ with same | ⟨eq, _⟩
    · exact ⟨here.trans (congrArg some same.symm), rfl⟩
    · exact absurd eq.symm (CallReads.prefixed_ne_entry take.formed.made (joinedVer_prefixed j d.parameter) d.parameter)
  · intro r x mem
    obtain ⟨y, here, types, from_⟩ := join_input take (rv := (r, x)) mem
    change S.rootVer r = some y at here
    have old : (r, y) ∈ S.roots := mem_of_lookup _ here
    rcases from_ with same | ⟨_, ins, ty, input, node⟩
    · change x = y at same
      subst x
      exact .inl ⟨old, rfl, formal r, fun _ _ _ _ _ h => h⟩
    have has := has_of_isVer (wf_rootVer wf (r, y) old)
    have sameTy : J.tyOf x = S.tyOf y := types.trans (tyOf_cases wf take.jwf take.sub (.inl has))
    have before : J.placesKnown x = true → S.placesKnown y = true := by
      intro known
      rw [← known_in wf take.jwf take.sub has]
      exact (joined_selected take.jwf node input take.took (evalAll σ w J) known).1
    refine .inr ⟨?_, ?_, ?_, ?_, ?_, .inl ⟨y, old, sameTy.symm, rfl, formal r⟩, ?_⟩
    · intro plain p t place typed
      exact al.root r y p t old ((formal r).symm.trans plain) place (sameTy.symm.trans typed)
    · intro _ p place valid
      exact joined x y ins ty input node types
        (carried.tracked y has (fun _ _ => trivial) (al.held r y p old place valid))
    · intro t typed ref known u
      have same : contentIn (evalAll σ w J) x = contentIn (evalAll σ w J) y :=
        (node_content take.jwf w node).trans (joined_content J w (evalAll σ w J) x ty take.took input)
      rw [same, content_kept wf take.jwf take.sub keeps has]
      exact al.refers r y t old (sameTy.symm.trans typed) ref (before known) u
    · intro t other typed ref
      rw [formal] at other
      exact Bool.eq_false_iff.2 fun known =>
        absurd (before known) (by rw [al.clean r y t old other (sameTy.symm.trans typed) ref]; decide)
    · intro n old' z found
      have at_ : J.node? x = some ⟨x, .ver (.joined j ins), ty⟩ := node?_of_mem (wf_parts take.jwf).1 node
      rw [at_] at found
      cases found
      intro eq
      cases eq
    · intro t typed ref known
      have same : contentIn (evalAll σ w J) x = contentIn (evalAll σ w J) y :=
        (node_content take.jwf w node).trans (joined_content J w (evalAll σ w J) x ty take.took input)
      rw [same, content_kept wf take.jwf take.sub keeps has]
      exact al.filled r y old t (sameTy.symm.trans typed) ref (before known)

theorem alive_join {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} {a : ArrivalAt σ} (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) :
    Alive σ J (v.atJoin S a j i) { a with took := fun z => if z == j then some i else a.took z } A := by
  refine aliveWith_join take fresh common cover al (fun _ => Inactive.tracked) ?_ ?_
  · intro x has roots was
    have wf := take.wf S take.mem
    have formal := JoinCovered.formal_same wf take.jwf take.known
    exact tracked_atJoin wf take.jwf take.sub formal fresh i a has (fun tg _ _ _ _ => roots tg) was
  · intro x y ins ty input node types
    exact tracked_joined take.jwf take.took input node types

/-- Each binding that survives the join has a version on the input
taken. Its referent type needs no information about roots that disappear
on other inputs. -/
theorem typed_join_whole {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} {a : ArrivalAt σ} (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false) (was : TypedAt S v a) :
    TypedAt J (v.atJoin S a j i) { a with took := fun z => if z == j then some i else a.took z } := by
  intro r x p h t ty mem at_ valid
  have wf := take.wf S take.mem
  have keeps := Identities.keeps_atJoin fresh v a i
  obtain ⟨y, here, types, from_⟩ := join_input take (rv := (r, x)) mem
  have old : (r, y) ∈ S.roots := mem_of_lookup _ here
  have has := has_of_isVer (wf_rootVer wf (r, y) old)
  have prior : TypedName S v a.store y :=
    fun g tr el => was r y p g tr el old at_ valid
  have moved := typed_name_move wf take.jwf take.sub keeps has prior
  rcases from_ with same | ⟨_, ins, tx, input, node⟩
  · change x = y at same
    subst x
    exact moved h t ty
  intro content typed ref known
  let w := v.atJoin S a j i
  have same : contentIn (evalAll σ w J) x = contentIn (evalAll σ w J) y :=
    (node_content take.jwf w node).trans (joined_content J w (evalAll σ w J) x tx take.took input)
  exact moved h t ty (same.symm.trans content) (types.symm.trans typed) ref
    (joined_selected take.jwf node input take.took (evalAll σ w J) known).1

theorem typed_quiet_state {S T : State σ} (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (quiet : Quiet S T) {u w : SValuation} (keeps : KeepsInputs S u w) {a : ArrivalAt σ}
    (was : TypedAt S u a) : TypedAt T w a := by
  intro r ver p h t ty mem at_ valid
  rw [quiet.roots] at mem
  have old : TypedName S u a.store ver := fun g tr el => was r ver p g tr el mem at_ valid
  exact typed_name_move wf well quiet.adds.nodes keeps (has_of_isVer (wf_rootVer wf _ mem)) old h t ty

theorem join_fresh_input {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) {i : Nat} {S : State σ} (input : inputs[i]? = some S) :
    S.namesJoin j = false := by
  simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := formed
  simpa using (names _ (List.mem_of_getElem? input)).1

theorem typed_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    {i : Nat} {S : State σ} (input : inputs[i]? = some S) {a : ArrivalAt σ} {v : SValuation}
    (was : TypedAt S v a)
    (after : CoversUnder σ (join σ j fork inputs).readMeasures
      { a with took := fun z => if z == j then some i else a.took z } (v.atJoin S a j i)) :
    TypedAt (join σ j fork inputs).readMeasures (v.atJoin S a j i)
      { a with took := fun z => if z == j then some i else a.took z } := by
  obtain ⟨_, _, take, _⟩ :=
    FormsProof.join_taken laws formed wfs input (by rw [after.1]; simp) after.2.2.1
  have quiet := join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (wellFormed_iff.1 take.jwf)
  have more := readMeasures_more laws quiet.2
  exact typed_quiet_state take.jwf more.wf.wellFormed (quiet.1.trans more.quiet) (fun _ _ => rfl)
    (typed_join_whole take (join_fresh_input formed input) was)

/-- At the end of a join the state also records facts about parts of
the joined values and reads measures. Neither introduces a new version.
Only the bindings, not temporaries of the incoming edge, carry over. -/
theorem lasts_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    {i : Nat} {S : State σ} (input : inputs[i]? = some S)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    {a : ArrivalAt σ} {v : SValuation} {made : List String}
    (cover : CoversUnder σ S a v) (was : Lasts σ S v a made)
    (after : CoversUnder σ (join σ j fork inputs).readMeasures
      { a with took := fun z => if z == j then some i else a.took z } (v.atJoin S a j i)) :
    Lasts σ (join σ j fork inputs).readMeasures (v.atJoin S a j i)
      { a with took := fun z => if z == j then some i else a.took z } [] := by
  have fresh := join_fresh_input formed input
  obtain ⟨_, _, take, _⟩ :=
    FormsProof.join_taken laws formed wfs input (by rw [after.1]; simp) after.2.2.1
  have quiet := join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (wellFormed_iff.1 take.jwf)
  have kept : Kept (joinWhole σ j fork inputs) (join σ j fork inputs) :=
    foldl_kept (Parts.verParts_kept fork (joinRemaining σ inputs)) _ _
  have whole := FormsProof.covers_of_kept take.jwf quiet.2.wellFormed quiet.1.adds.extends kept
    (FormsProof.covers_down laws quiet.2.wellFormed after)
  obtain ⟨A, al, _⟩ := was
  exact lasts_measured laws take.jwf quiet.1 quiet.2.wellFormed (fun _ _ => rfl) whole after
    ⟨A, alive_join take fresh common cover al, by simp⟩

end Kernel.DescribeProof.HeldReferences
