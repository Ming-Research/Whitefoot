module

public import Whitefoot.DescribeProof.HeldReferences.EdgePoints
public import Whitefoot.DescribeProof.SavedPlaces.Prefix
public import Whitefoot.DescribeProof.SavedPlaces.Whole

/-!
# The names at any act of an edge [REF-1, STATE-3]

The run gives the names at the point an edge begins at, and its acts carry them
(`edge_saved`). The list of the references made starts anew at an act that may end one, so a
reference made before an argument is moved is no longer in it. Where the move ends none of
what the reference selects, its names are carried on their own (`edge_named`).
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

section Acts

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}

/-- An act of an evaluation that ends no reference to `h` keeps the type and the names of a
value that is `h`. -/
theorem NamedValue.argument (laws : StateLaws σ) {act : Act σ} (is : Formed.argumentAct act = true)
    (wf : S.WellFormed = true) (formed : act.formedIn S = true) (coded : NumberCode S act)
    (cover : CoversUnder σ S a v) (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (after : CoversUnder σ (S.perform act) b w) {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A)
    (caps : Captured S v a) (capsT : Captured (S.perform act) w b) {x : String} {h : Held} (hx : S.has x = true)
    (content : contentIn (evalAll σ v S) x = some h)
    (spare : ∀ ev, act.ends S v a = some ev → h.endedBy ev = false)
    (tracked : TracksEither S v a.store A x) (typed : TypedName S v a.store x) (was : NamedValue S v a x) :
    TypedName (S.perform act) w b.store x ∧ NamedValue (S.perform act) w b x := by
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, wellT⟩ := perform_addsWF laws well act formed
  have wt := wellT.wellFormed
  rcases PassedLive.argument_act_cases is with ⟨root, ver, rfl⟩ | ⟨quiet, _⟩
  · obtain ⟨p, y, _, under, gives, put, same, _⟩ := taken
    have none_ : y = none := gives
    subst none_
    have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
    have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
    have he := FollowsProof.evalAll_kept well output.1
    have coverW := FollowsProof.coversUnder_same he took place cover
    obtain ⟨old, ty, _, _, W⟩ :=
      Writes.write_wrote laws wf coverW formed he place under gives (fun e => nomatch e) put
    have ends : (Act.write root [] .consumed ver : Act σ).ends S v a = some (.consume p) := by
      change (placeUnder σ S v root []).map (WriteKind.consumed.event ·) = some (.consume p)
      rw [under]
      rfl
    obtain ⟨p', at_, eq⟩ := PassedLive.move_ends formed ends
    obtain rfl : p = p' := InvEv.consume.inj eq
    have spared : Spares p none (some h) := spares_of_event (w := .consumed) (fun _ => rfl) (spare _ ends)
    have whole : p.path = [] := (al.root root old p ty (mem_of_lookup _ W.rootVer) (coded.2 rfl).2
      (by rw [← cover.2.1]; exact at_) W.oldTy).1
    have off : ∀ c ∈ heldPlaces h, p.overlaps c = false := by
      intro c hc
      have over : p.covers c = false := spared.out rfl h rfl c (.inr hc)
      have below : c.covers p = false := Bool.eq_false_iff.2 fun hit => by
        have same := root_covered whole hit
        subst same
        rw [hit] at over
        cases over
      rw [Place.overlaps, over, below]
      rfl
    have typedT : TypedName (S.perform (.write root [] .consumed ver)) w b.store x := by
      intro g t el value type refer known
      rw [content_kept wf wt adds.nodes output.1 hx, content] at value
      obtain rfl := Option.some.inj value
      rw [tyOf_cases wf wt adds.nodes (.inl hx)] at type
      rw [known_in wf wt adds.nodes hx] at known
      refine referent_move (typed h t el content type refer known) ?_
      intro q mem z found ok
      exact ⟨z, (ownedAt_put put (off q.1 (places_held mem))).trans found, ok⟩
    refine ⟨typedT, NamedValue.carry (fun g => g = h) wf wt adds.nodes output.1 took ?_ hx tracked typedT
      (fun g eq _ _ => Option.some.inj (eq.symm.trans content)) was⟩
    intro z t g el hz eq _ there n
    have eq : g = h := eq
    rw [eq] at there n ⊢
    exact (n.quiet wf wf (.refl S) output.1 place hz).wrote wf W coverW after
      (caps.quiet wf wf (.refl S) output.1) capsT put hz spared there
  · obtain rfl := quiet_same quiet taken
    obtain ⟨q, _⟩ := perform_quiet laws well act formed quiet
    exact ⟨typed_name_move wf wt adds.nodes output.1 hx typed, was.quiet wf wt q output.1
      (after.1.trans cover.1.symm) (after.2.1.trans cover.2.1.symm) hx⟩

/-- The names of a value along acts of an evaluation that end no reference to it. -/
theorem named_spared (laws : StateLaws σ) {h : Held} {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : TakenSparing h S acts a b prior out) {made : List String} {x : String}
    (evals : Formed.ArgumentActs acts) (wS : S.WellFormed = true) (ok : NumberList S made acts) (has : S.has x = true)
    (entries : ∀ xs ys, acts = xs ++ ys → HasEntry (S.applyAll xs))
    (here : ∀ v, prior v → CoversUnder σ S a v → contentIn (evalAll σ v S) x = some h →
      ∃ A, AliveNumbers S v a A ∧ (∀ y ∈ made, NumberFollows S v a.store A y) ∧ TracksEither S v a.store A x ∧
        Captured S v a ∧ TypedName S v a.store x ∧ NamedValue S v a x) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w → contentIn (evalAll σ w (S.applyAll acts)) x = some h →
      NamedValue (S.applyAll acts) w b x := by
  induction taken generalizing made with
  | nil =>
    intro w holds cover content
    obtain ⟨_, _, _, _, _, _, named⟩ := here w holds cover content
    exact named
  | cons S act acts a a' b prior mid out spares step _ ih =>
    obtain ⟨formed, coded, kept, ok⟩ := ok
    obtain ⟨adds, wT⟩ := perform_addsWF laws (wellFormed_iff.1 wS) act formed
    refine ih (fun y mem => evals y (List.mem_cons_of_mem _ mem)) wT.wellFormed ok (adds.kept.has has)
      (fun xs ys eq => entries (act :: xs) ys (by rw [eq]; rfl)) fun w from_ coverT content => ?_
    obtain ⟨v, batch, holds, cover, fresh, taken, output⟩ := FormsProof.from_one step w from_
    have one : FromAct S act a a' (fun u => u = v) w := ⟨v, batch, rfl, cover, fresh, taken, output⟩
    obtain ⟨u, same, _, contents, step⟩ :=
      number_follows laws (number_act laws _) wS formed coded kept one coverT
    change u = v at same
    subst same
    have contentS := (contents x has).symm.trans content
    obtain ⟨A, al, follows, tracked, caps, typed, named⟩ := here u holds cover contentS
    obtain ⟨B, alT, stay, makes, _⟩ := step A al follows
    have capsT : Captured (S.perform act) w a' :=
      captured_step laws (entries [] _ rfl) act made wS formed coded kept a a' u w cover ⟨A, al, follows⟩ caps one
        coverT
    have memo := evalAll_supply u S batch fresh
    have keeps : KeepsInputs S u (u.supply batch) := fun _ _ => by rw [memo]
    have move : ∀ y, S.has y = true → TracksEither S u a.store A y → TracksEither S (u.supply batch) a.store A y :=
      fun _ has was => was.same (a := a) wS wS (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl has
    have al' : AliveNumbers S (u.supply batch) a A := aliveWith_same wS wS (fun _ h => h) rfl (fun _ => rfl)
      keeps rfl rfl cover al (fun _ => Inactive.either) move
    obtain ⟨typedT, namedT⟩ := NamedValue.argument laws (evals act List.mem_cons_self) wS formed coded
      (coversUnder_supply batch fresh cover) taken output coverT al' (caps.quiet wS wS (.refl S) keeps) capsT has
      (by rw [memo]; exact contentS) (fun ev ends => spares u holds cover ev (by rw [← ends_supply fresh]; exact ends))
      (move x has tracked) (typed_name_move wS wS (fun _ h => h) keeps has typed)
      (named.quiet wS wS (.refl S) keeps rfl rfl has)
    refine ⟨B, alT, number_next follows stay makes, (stay x (fun g is ev ends => ?_)
      ⟨⟨has, fun _ _ _ _ => by rw [contentS]; rfl⟩, tracked⟩).2, capsT, typedT, namedT⟩
    obtain rfl := Option.some.inj (contentS.symm.trans is)
    exact spares u holds cover ev ends

/-- The reference the last act made is among those made. -/
theorem made_last {act : Act σ} {name : String} (makes : act.makesReference? = some name) :
    ∀ (xs : List (Act σ)) (S : State σ) (made : List String),
      ((S.applyAll xs).perform act).canon name ∈ madeAfter S made (xs ++ [act])
  | [], S, made => by
    have quiet : act.mayEnd = false := by cases act <;> first | rfl | cases makes
    change (S.perform act).canon name ∈ madeNext S made act
    unfold madeNext
    rw [quiet, makes]
    exact List.mem_cons_self
  | x :: xs, S, made => made_last makes xs (S.perform x) (madeNext S made x)

end Acts

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {w : Witness R} {permits : HostPermits}
  {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {v : SValuation}

/-- What a run carries of its references holds at each point a frame stands at. -/
theorem standing_saved (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (tables : Kernel.WaysKept.CallTables R src (m :: prior))
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {act : ActId} {p : SPt} {inputs : SValuation → Prop} (stands : R.Standing src m prior s act p a inputs) :
    HoldsInState R src SavedAt p a inputs := by
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨live, named⟩ :=
    runs_saved covered formed R w permits src env start received h free m prior so tables waits plain
  intro st state v hv cv
  exact saved_at know state cv (standing_keeps (live s act) stands st state v hv cv).2
    (standing_keeps (named s act) stands st state v hv cv)

/-- What the run carries after the acts of an edge up to any of them. -/
theorem prefix_saved (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (tables : Kernel.WaysKept.CallTables R src (m :: prior))
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} {pre post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m prior s f S a held)
    (taken : ActsTaken (R.setting src) S pre a b held out) (given : out v)
    (cover : CoversUnder (R.setting src) (S.applyAll pre) b v) :
    ∃ made, NumberLasts (S.applyAll pre) v b (madeAfter S made pre) ∧
      SavedWith (S.applyAll pre) v b (madeAfter S made pre) := by
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨made, _, lasts, saved⟩ := named_edge_prefix know h.accepts plain (WithNumbers.typed_steps know h.accepts)
    h.validity (fun _ stands => standing_saved covered formed h free so tables waits plain stands)
    (fun st xs act ys mem => names_step know h.accepts _ st xs act ys mem) listed origin taken given cover
  exact ⟨made, lasts, saved⟩

/-- The same where an edge is at its next acts. -/
theorem edge_saved (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (tables : Kernel.WaysKept.CallTables R src (m :: prior))
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v) :
    ∃ made, NumberLasts S v a made ∧ SavedWith S v a made := by
  obtain ⟨T, a0, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨_, lasts, saved⟩ :=
    prefix_saved covered formed h free so tables waits plain listed origin taken given cover
  exact ⟨_, lasts, saved⟩

/-- A reference that one act made has its names after the evaluation that follows, where the
arguments moved there end none of what it selects. No binding needs to hold it. -/
theorem edge_named (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (tables : Kernel.WaysKept.CallTables R src (m :: prior))
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {before since rest : List (Act (R.setting src))} {act : Act (R.setting src)} {name : String}
    (edge : OnEdge R src m prior s f ((before ++ act :: since) ++ rest) S a held)
    (makes : act.makesReference? = some name) (evals : Formed.ArgumentActs since)
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S (before ++ act :: since) a b held out)
    (given : out v) (cover : CoversUnder (R.setting src) (S.applyAll (before ++ act :: since)) b v)
    {g : Held} (content : contentIn (evalAll (R.setting src) v (S.applyAll (before ++ act :: since)))
      ((S.applyAll (before ++ act :: since)).canon name) = some g)
    (spare : PassedLive.Spared g b since) :
    NamedValue (S.applyAll (before ++ act :: since)) v b ((S.applyAll (before ++ act :: since)).canon name) := by
  have know := FormalsApart.runsKnown covered formed h.static
  have formedActs := (RootTypes.formed_append (edge.formed h.accepts h.reads h.laws).2).1
  have formedSince : ((S.applyAll before).perform act).actsFormed since = true :=
    (RootTypes.formed_cons (RootTypes.formed_append formedActs).2).2
  obtain ⟨c, mid, taken1, tail⟩ := FormsProof.taken_split before taken
  obtain ⟨d, after, step, later⟩ := FormsProof.taken_split [act] (ys := since) tail
  obtain ⟨T, a0, pre, post, inputs, listed, rfl, origin, first⟩ := edge
  have front : ActsTaken (R.setting src) T (pre ++ (before ++ [act])) a0 d inputs after :=
    first.append (taken1.append step)
  have made_ : T.applyAll (pre ++ (before ++ [act])) = ((T.applyAll pre).applyAll before).perform act := by
    rw [State.applyAll_append, State.applyAll_append]
    rfl
  have listed' : (SPt.of f.point, some T, (pre ++ (before ++ [act])) ++ (since ++ (rest ++ post))) ∈
      (R.symbolic src).transfers (R.derives src) := by
    have same : (pre ++ (before ++ [act])) ++ (since ++ (rest ++ post)) =
        pre ++ ((before ++ act :: since) ++ rest) ++ post := by simp
    rw [same]
    exact listed
  have wf : T.WellFormed = true := by
    cases origin with
    | point _ _ state => exact know.states _ _ state
    | called _ _ _ _ _ _ _ _ _ _ _ into state => exact (call_continues know h.accepts into state).2.2.2.1
  obtain ⟨made, ok, _, init⟩ := number_transfer know h.accepts plain listed'
  obtain ⟨okFront, okRest⟩ := actsKept_append (xs := pre ++ (before ++ [act])) ok
  have okSince := (actsKept_append (xs := since) okRest).1
  have wU := kept_wf know.laws wf okFront
  have lasts := WithNumbers.acts_alive know.laws front wf okFront fun u hu cu => by
    obtain ⟨_, ⟨A, al, _⟩, _⟩ := prefix_saved (pre := []) covered formed h free so tables waits plain listed' origin
      (.nil _ _ _) hu cu
    exact init u a0 A al
  have saved := fun u (hu : after u) cu =>
    prefix_saved (v := u) covered formed h free so tables waits plain listed' origin front hu cu
  have entries : ∀ xs ys, since = xs ++ ys → HasEntry ((T.applyAll (pre ++ (before ++ [act]))).applyAll xs) := by
    intro xs ys eq
    rw [← State.applyAll_append]
    refine transfer_entry know h.accepts (p := SPt.of f.point) (post := ys ++ (rest ++ post)) ?_
    rw [eq] at listed'
    simpa using listed'
  have name_ : ∀ S0 : List String, ((T.applyAll (pre ++ (before ++ [act]))).canon name) ∈
      madeAfter T S0 (pre ++ (before ++ [act])) := by
    intro made
    have mem := made_last makes (pre ++ before) T made
    rw [← List.append_assoc, State.applyAll_append]
    exact mem
  rw [made_] at okSince wU lasts saved entries name_
  have split : (T.applyAll pre).applyAll (before ++ act :: since) =
      (((T.applyAll pre).applyAll before).perform act).applyAll since := State.applyAll_append _ _ _
  rw [split] at cover content ⊢
  obtain ⟨⟨u, hu, cu⟩, _⟩ := FormsProof.acts_back later ⟨v, given, cover⟩
  have has : (((T.applyAll pre).applyAll before).perform act).has
      ((((T.applyAll pre).applyAll before).perform act).canon name) = true := by
    obtain ⟨_, _, follows⟩ := lasts u hu cu
    exact (follows _ (name_ made)).1.1
  have known : FormsProof.Known (((T.applyAll pre).applyAll before).perform act) name := by
    cases alias_ : (((T.applyAll pre).applyAll before).perform act).aliases.lookup name with
    | some _ => exact .inr (by rw [alias_]; rfl)
    | none =>
      rw [ValueActs.canon_unaliased alias_] at has
      exact .inl has
  have same := (PassedLive.operands_keep know.laws (wellFormed_iff.1 wU) formedSince evals).2.2.2 name known
  have places := PassedLive.operands_place evals formedSince later ⟨v, given⟩
  have sparing := PassedLive.taken_sparing (h := g) evals formedSince
    (fun _ _ _ root ver p mem at_ => spare root ver p mem (by rw [places]; exact at_)) later
  rw [same] at content ⊢
  refine named_spared know.laws sparing evals wU okSince has entries (fun u hu cu _ => ?_) v given cover content
  obtain ⟨A, al, follows⟩ := lasts u hu cu
  obtain ⟨_, _, saved⟩ := saved u hu cu
  exact ⟨A, al, follows, (follows _ (name_ made)).2, saved.captured, saved.typed.2 _ (name_ _),
    saved.named.2 _ (name_ _)⟩

#print axioms edge_saved
#print axioms edge_named

end Kernel.DescribeProof.SavedPlaces
