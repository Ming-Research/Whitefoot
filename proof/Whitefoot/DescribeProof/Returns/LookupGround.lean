module

public import Whitefoot.DescribeProof.BoundEntry
public import Whitefoot.DescribeProof.WindowComparisons
public import Whitefoot.DescribeProof.Returns.CallLookups
public import Whitefoot.ViewsProof.DuringCall

/-! # A comparison at a slot excludes writers under the same window -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof CallProof

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {pr : Query T → Bool}
  {val : Valuation} {st : Store} {act : ActId} {w : Place}

omit [DecidableEq T] in
private theorem row_steps_fixed (path : RowPath) :
    stepsDuringCall (path.place (Ty := T)).steps = (path.place (Ty := T)).steps := by
  rcases during_cases (path.place (Ty := T)).steps with ⟨eq, fixed⟩ | ⟨front, a, eq, fixed⟩
  · exact fixed.trans eq.symm
  have mem : a ∈ (path.place (Ty := T)).steps := by rw [eq]; simp
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp mem
  rw [fixed, eq]
  cases step <;> rfl

theorem entry_above_selected {x : String} {ts us : List (StepR T)} {e : RowEntry}
    {start selected : Sel} {p : Place}
    (cover : entryCovers tc pr x false ⟨.refParam x, ts⟩ e = true)
    (nd : .deref ∉ ts) (reached : StepsReached ts us)
    (root : rootSel st act (.refParam x) = some start)
    (now : PlacesSeen.SelectsNow tc val st start us selected) (mem : p ∈ selected.places) :
    ∃ v, concretize tc val st act e.path.place = some v ∧ ∃ q ∈ v.reach, q.covers p = true := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cover
  let n := (e.path.place (Ty := T)).steps.length
  have cut : e.path.place = (⟨.refParam x, ts⟩ : RPlace T).take n := ov_judge_same cover.2
  have same : us.take n = ts.take n := by
    rcases reached.take n with eq | eq
    · exact eq
    have path : (e.path.place (Ty := T)).steps = ts.take n := congrArg RPlace.steps cut
    rw [eq, ← path, row_steps_fixed]
  have here : e.path.place = (⟨.refParam x, us⟩ : RPlace T).take n := by
    rw [cut]
    simp only [RPlace.take, same]
  have direct := reached_deref reached nd
  rcases now with full | ⟨front, t, lo, hi, mid, rfl, walk, clipped⟩
  · have stands := stands_of_steps direct root (ViewsProof.stepsFrom_of_held full.1 full.2)
    obtain ⟨v, hv, enc⟩ := take_stands (n := n) stands
    exact ⟨v, by rw [here]; exact hv.2, (enc.1 p mem).reach⟩
  · have len : n ≤ (front ++ [StepR.range t lo hi]).length :=
      reached.length.symm ▸ (show n ≤ ts.length from cover.1.2)
    obtain ⟨_, shorter⟩ := rowPath_before_slot (p := ⟨.refParam x, front⟩) (rest := [])
      (a := .range t lo hi) rfl here len
    have stands := stands_of_steps (fun h => direct (List.mem_append.mpr (.inl h))) root
      (ViewsProof.stepsFrom_of_held walk.1 walk.2)
    obtain ⟨v, hv, enc⟩ := take_stands (n := n) stands
    obtain ⟨q, hq, above⟩ := EntryArguments.clipped_under clipped mem
    obtain ⟨u, hu, over⟩ := (enc.1 q hq).reach
    exact ⟨v, by rw [shorter]; exact hv.2, u, hu, ov_covers_trans over above⟩

/-- The comparison on the reading side cuts before the slot. On the
writing side it encloses even a clipped range or a widened last part. -/
theorem slot_apart_of_ground {b : Body T} {x y : String} {xs rest ts us : List (StepR T)}
    {a : StepR T} {start selected : Sel} {p : Place}
    (slot : a.isSlot = true)
    (left : (⟨.refParam x, xs⟩ : RPlace T).Stands tc val st act (.one w))
    (nd : .deref ∉ ts) (reached : StepsReached ts us)
    (root : rootSel st act (.refParam y) = some start)
    (now : PlacesSeen.SelectsNow tc val st start us selected) (mem : p ∈ selected.places)
    (ground : apartGround tc pr b val st act ⟨.refParam x, xs ++ a :: rest⟩ ⟨.refParam y, ts⟩ = true) :
    w.overlaps p = false := by
  simp only [apartGround, Bool.and_eq_true, List.any_eq_true] at ground
  obtain ⟨_, _, e, _, he, f, _, ⟨hf, _⟩, apart⟩ := ground
  obtain ⟨u, hu, enc⟩ := entry_encloses_window slot left he
  obtain ⟨v, hv, q, hq, above⟩ := entry_above_selected hf nd reached root now mem
  obtain ⟨r, hr, below⟩ := (enc.1 w List.mem_cons_self).reach
  obtain ⟨_, _, _, _, query, _⟩ := RowComparison.compared_places apart
  have sep := (RowComparison.query_apart query hu hv).1 r hr q hq
  exact ov_apart_of_covers sep below above

theorem ArgumentsMade.ground_at {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    {writer reader : String} {ts ys : List (StepR R.BodyTy)}
    {write : Bool} {code d : CodePath}
    (ne : writer ≠ reader)
    (listed : letI := R.bodyTypes src
      (write, code) ∈ comparedCovers fn.boundary)
    (resolved : o.resolve code = some (.path ⟨.refParam reader, ts⟩))
    (member : letI := R.bodyTypes src
      (true, d) ∈ comparedCovers fn.boundary)
    (target : o.resolve d = some (.path ⟨.refParam writer, ys⟩)) :
    apartGround (R.cells src) (R.answers src i j) body (w.callVal c.made c.g) c.made.store c.g.act
      ⟨.refParam reader, ts⟩ ⟨.refParam writer, ys⟩ = true := by
  letI := R.bodyTypes src
  obtain ⟨hf, _, _, rfl⟩ := ViewsProof.viewAt_some K.node.view
  obtain ⟨live, strand, lookup, _, pending, mode, rest⟩ := c.ready
  have ordered : OrderedFrame (R.started src start received) env c.made c.s strand c.g :=
    ⟨⟨newest_reached so.execution, live, lookup, pending, mode, rest⟩, so.inOrder⟩
  let L : RPlace R.BodyTy := ⟨.refParam reader, ts⟩
  let W : RPlace R.BodyTy := ⟨.refParam writer, ys⟩
  have views := h.ownership.views.agree
  have answer : R.answers src i j (.apart L W) = true := by
    rw [views.answers i fn (List.getElem?_eq_some_iff.mp K.node.code).1 hf j]
    exact resolved_cover_answer (h.paths.resolved _ _) listed member resolved target ne.symm
  have real := codeRealizes h.accepts h.ownership free h.unlaunched
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := real
  obtain ⟨other, found, ground⟩ := (rows c.made trivial).2 c.s strand c.g i j ordered K.node.node L W answer
  rw [← h.runs.values c.made c.g, Others.read_ready K.premises.toLandsAt c.ready] at ground
  have eq : other = body := Option.some.inj (found.symm.trans K.node.code)
  subst other
  exact ground

/-- The entire window above a compared slot is apart from every place
under a different parameter's written entry. The suffix after the
slot need not stand in the original store. -/
theorem ArgumentsMade.slot_apart {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    {writer reader : String} {base z : Place} {ts : List (StepR R.BodyTy)} {k : Nat} {step : StepR R.BodyTy}
    {write : Bool} {code : CodePath}
    (placed : letI := R.bodyTypes src
      UnderRow.Placed fn.boundary o (w.callVal c.made c.g) c.made.store c.g.act writer z)
    (ne : writer ≠ reader)
    (listed : letI := R.bodyTypes src
      (write, code) ∈ comparedCovers fn.boundary)
    (resolved : o.resolve code = some (.path ⟨.refParam reader, ts⟩))
    (left : (⟨.refParam reader, ts.take k⟩ : RPlace R.BodyTy).Stands (R.cells src)
      (w.callVal c.made c.g) c.made.store c.g.act (.one base))
    (atStep : ts[k]? = some step) (slot : step.isSlot = true) :
    base.overlaps z = false := by
  letI := R.bodyTypes src
  obtain ⟨p, ⟨d, ys, us, arg, sel, member, target, nd, reached, root, now, mem⟩, over⟩ := placed
  rw [K.node.cells] at now
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp atStep
  have splitPath : ts.take k ++ step :: ts.drop (k + 1) = ts := by
    rw [← found, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
  have ground := c.ground_at h free so K ne listed resolved member target
  rw [← splitPath] at ground
  have apart := slot_apart_of_ground (rest := ts.drop (k + 1)) slot left nd reached root now mem ground
  exact ov_apart_of_covers apart (ov_covers_refl _) over

/-- The lookup comparison follows from the ownership check at the
calling machine alone. A length writer under a different parameter
would have to be apart from the very window enclosing the word. -/
theorem ArgumentsMade.lookup_crossings {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {v : SValuation} (hv : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v)
    (finish : ArrivalAt (R.setting src)) :
    LookupCrossings c.state c.a1 finish (callPlaces (R.setting src) c.state c.info v c.a1.store) := by
  letI := R.bodyTypes src
  obtain ⟨outside, on, i, j, body, fn, b, n, o, rt, K⟩ :=
    CallWriteApart.facts_at_arguments h frames reach covered formed free so c.ready c.at_
  refine crossings_at_arguments K outside c.at_.into c.at_.state on hv cov ?_
  intro z _ writer _ placed reader ne base ts k step idx write code word listed resolved u x _ left atStep pos
  have slot : step.isSlot = true := by cases step <;> first | rfl | cases pos
  have apart := c.slot_apart h free so K placed ne listed resolved left atStep slot
  rw [word] at apart
  exact (Bool.false_ne_true ((ov_no_prefix_of_apart apart).2.symm.trans (ov_covers_below _ _))).elim

#print axioms ArgumentsMade.lookup_crossings

open StateProof.CallWrites

/-- Both a physical return and a restored transfer use the argument turn for
the initial comparison. No later turn or result is needed for an empty list. -/
theorem ArgumentsMade.apart_replayed {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {v : SValuation} (given : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v)
    {a2 : ArrivalAt (R.setting src)} {finish : Store} :
    let writes := callPlaces (R.setting src) c.state c.info v c.a1.store
    ReplayedWrites writes c.a1 a2 finish →
    (writes ≠ [] → WrittenObservations c.state c.a1 a2 writes) →
    (writes ≠ [] → (∀ x ∈ writes, ∀ y ∈ writes, y.2.covers x.2 = true → y.1 = x.1) →
      (∀ x ∈ writes, PhysicalApart c.state a2 x.1 x.2) → lookupsKept c.state c.a1 a2 writes = true →
      StoreTyped (R.setting src) c.state a2) →
    (∀ x ∈ writes, PlaceApart c.state a2 x.1 x.2 true) ∧ lookupsKept c.state c.a1 a2 writes = true := by
  intro writes replay written typed
  have rooted := CallWriteApart.formed_roots (CallWriteApart.call_formed h.accepts h.reads c.at_.into c.at_.state).1
  by_cases empty : writes = []
  · rw [empty] at replay ⊢
    exact ⟨by simp, empty_lookups h.laws cov rooted replay.same (fun p => replay.outside p (by simp))⟩
  have before := CallWriteApart.apart_at_arguments h frames reach covered formed free so c.ready c.at_ given cov
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ :=
    CallWriteApart.facts_at_arguments h frames reach covered formed free so c.ready c.at_
  have separate := covering_root K outside c.at_.into c.at_.state on
    (fun r => .inl (congrFun c.at_.place r)) given cov rooted (fun z hz => (before z hz).1)
  obtain ⟨apart, lookups⟩ := after_reads h.laws cov rooted replay.same
    (changed_at_return replay.outside replay.around) (fun x hx => PhysicalApart.of_place (before x hx).2)
    (c.lookup_crossings h frames reach covered formed free so given cov a2) separate (written empty)
  have store := typed empty separate apart lookups
  exact ⟨fun x hx => (apart x hx).place store, lookups⟩

end Kernel.DescribeProof.Returns
