module

public import Whitefoot.CallProof.MemberHolderAccess
public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CallProof.MixedArguments

/-! # Reading a frozen object through an earlier handle [EXEC-2] -/

@[expose] public section


namespace Kernel.CallProof

private theorem filtered_index {α β : Type} (f : α → Option β) (xs : List α)
    {n : Nat} {b : β} (hit : (xs.filterMap f)[n]? = some b) :
    ∃ (i : Nat) (e : α), xs[i]? = some e ∧ f e = some b ∧
      ∀ (l : Nat) (d : α) (r : β), l < i → xs[l]? = some d → f d = some r →
        ∃ m : Nat, m < n ∧ (xs.filterMap f)[m]? = some r := by
  induction xs generalizing n with
  | nil => simp at hit
  | cons a xs ih =>
    cases eq : f a with
    | none =>
      simp only [List.filterMap_cons, eq] at hit ⊢
      obtain ⟨i, e, here, val, prior⟩ := ih hit
      refine ⟨i + 1, e, by rw [List.getElem?_cons_succ, here], val, ?_⟩
      rintro (_ | l) d r lt get some_
      · rw [List.getElem?_cons_zero, Option.some.injEq] at get
        subst d
        cases eq.symm.trans some_
      · rw [List.getElem?_cons_succ] at get
        exact prior l d r (Nat.lt_of_succ_lt_succ lt) get some_
    | some v =>
      simp only [List.filterMap_cons, eq] at hit ⊢
      cases n with
      | zero => exact ⟨0, a, rfl, eq.trans hit, fun _ _ _ lt => by omega⟩
      | succ n =>
        rw [List.getElem?_cons_succ] at hit
        obtain ⟨i, e, here, val, prior⟩ := ih (n := n) hit
        refine ⟨i + 1, e, by rw [List.getElem?_cons_succ, here], val, ?_⟩
        rintro (_ | l) d r lt get some_
        · rw [List.getElem?_cons_zero, Option.some.injEq] at get
          subst d
          exact ⟨0, Nat.zero_lt_succ _, eq.symm.trans some_⟩
        · rw [List.getElem?_cons_succ] at get
          obtain ⟨m, less, old⟩ := prior l d r (Nat.lt_of_succ_lt_succ lt) get some_
          exact ⟨m + 1, Nat.succ_lt_succ less, by rw [List.getElem?_cons_succ, old]⟩

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId} {o : ObjId}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Keep the index of this occurrence, even when another access in
the same turn has exactly the same place and mode. -/
theorem MadeAt.ordered_event (made : MadeAt ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p) :
    ∃ i e, AtTurn ms t i e ∧ e.kind = .access a ∧
      ∀ l d b, l < i → AtTurn ms t l d → d.kind = .access b →
        ∃ m : Nat, m < n ∧ MadeAt ms t m s x b := by
  have hit := made.listed
  unfold stepAccesses at hit
  obtain ⟨i, e, seen, kind, prior⟩ := filtered_index _ _ hit
  rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
  refine ⟨_, e, ⟨Nat.le_add_right _ i, seen⟩, ?_, ?_⟩
  · cases h : e.kind <;> simp [h] at kind
    rw [kind.2]
  intro l d b less old at_
  obtain ⟨fresh, found⟩ := old
  have get : (stepEvents (ms t) (ms (t + 1)))[l - (ms t).trace.size]? = some d := by
    rw [stepEvents, List.getElem?_drop, Array.getElem?_toList, Nat.add_sub_of_le fresh, found]
  obtain ⟨m, mn, prev⟩ := prior (l - (ms t).trace.size) d (d.strand, b)
    (by omega) get (by simp [at_])
  obtain ⟨src, step⟩ := run.2 t lt
  have reach := run.started (Nat.le_of_lt lt)
  have same := (cause reach step prev).1.symm.trans (cause reach step made.listed).1
  rw [same] at prev
  exact ⟨m, mn, prev, made.actor⟩

omit [TypeSys T] [ContractReads K] in
theorem MemberEndpoint.frozen_source {kept : Machine SourcePt → StrandId → ObjId → Prop}
    (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (rows : RowsKeptBy kept c env (ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (ys : y <+: s) (made : MadeAt ms t n s x a)
    (root : a.place.root = .frozen o) (read : a.writes = false) :
    ∃ (z : Strand SourcePt) (f : Frame SourcePt) (source : Place → Prop),
      (ms t).strand? s = some z ∧
      (SelectsHandle (kept (ms t) s) (ms t).store z f source o ∨ kept (ms t) s o) ∧
      (∀ q, source q → ∃ m : Nat, m < n ∧ MadeAt ms t m s x { kind := .read, place := q }) ∧
      (∀ q i, source q → q.root = .frozen i → (ms t).liveAt i = true) ∧ (ms t).liveAt o = true := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨src, step⟩ := run.2 t lt
  have same := (cause reach step made.listed).1
  obtain ⟨_, _, turn, kind, earlier⟩ := MadeAt.ordered_event made run lt
  have uses := HandleOrder.access_uses (a := a) (.inl root)
  rw [← kind] at uses
  obtain ⟨w, z, _, rfl, look, here, prior, _⟩ :=
    HandleOrder.origin reach step turn.fresh turn.seen uses
  have taken : StepTaken c env (ms p) (ms t) z.id := by
    rw [Lineage.foundId look]
    exact ⟨reach, _, step, run.reaches lt (Nat.le_refl _)⟩
  have from_ := here.src
  rw [kind] at from_ uses
  have quiet := end_.rows.no_guard run L jt le (show y <+: w by rw [show w = s from same]; exact ys) z
  cases from_ with
  | idle h => rw [h o] at uses; cases uses
  | made | release | emptied => cases read
  | word _ mode _ _ | test _ mode _ _ _ _ => exact (quiet _ _ _ _ look mode).elim
  | @row f _ _ _ _ acc _ _ _ ran split seen =>
    have sources := (rows.1 _ _ _ _ _ _ _ taken (List.mem_of_find?_eq_some look)
      ran.mode ran.owes ran.frames ran.row).1
    have both := sources.1 _ _ _ split
    simp only [HandleSource, root] at both
    have at_ : z.id = s := (Lineage.foundId look).trans same
    refine ⟨z, f, ReadIn acc, by rw [← same]; exact look, by rw [← at_]; exact both.1, ?_, ?_,
      HandleOrder.live_of_root both.2⟩
    · intro q h
      obtain ⟨l, d, low, before, found, eq⟩ := prior _ (seen _ h)
      exact earlier l d _ before ⟨low, found⟩ eq
    · intro q i h
      exact HandleOrder.links_of sources q i (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h)

theorem MemberInputs.frozen_listed (I : MemberInputs c env r J view ms p)
    (routes : RoutesOnPath c env view.views (physical c view.views (launchDenotes view)) ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p)) (reads : HolderReads prog c env r view ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (ys : y <+: s) (made : MadeAt ms t n s x a)
    (free : ¬ Race (ms j).trace)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (root : a.place.root = .frozen o) (read : a.writes = false) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  by_cases mine : OwnRoot y a.place.root
  · exact .inl mine
  have busy := (end_.rows.actor_active R.run L jt lt ys made).2
  have ⟨D, reading, borrowed⟩ := routes
  obtain ⟨z, f, source, look, sel, prior, links, live⟩ := end_.frozen_source R.run borrowed L jt lt ys made root read
  refine .inr ⟨?_, by rw [root]; exact read⟩
  intro v l mem origin site own
  have ne : v ≠ y := by rintro rfl; exact mine own
  have V := L.group R.run mem origin site
  have holders := I.sibling_holders routes R cut end_ reads lt history L V jt free busy
  rw [root] at own
  have more := members_of_reaches (R.run.started L.begins.lt) (R.run.reaches jt (Nat.le_of_lt lt))
  have out : ¬ v <+: s := by
    intro vs
    have len : v.length = y.length := by rw [L.id, V.id]; simp
    exact ne (Lineage.equal (Lineage.shorter vs ys (Nat.le_of_eq len)) (Nat.le_of_eq len.symm))
  have separate : MemberBeside.Separated (ms t) v s :=
    .inr ⟨v, y, ⟨l, k, more V.begins.listed, more L.begins.listed, V.begins.taken, L.begins.taken,
      V.origin.trans L.origin.symm, V.count.trans L.count.symm, fun same => ne (by rw [V.id, L.id, same])⟩,
      List.prefix_refl _, ys⟩
  have away : ∀ i, FrozenBorrow.Order.Supported c env (viewsAt c view.views (ms p)) D (ms p) (ms t) s i →
      ¬ v <+: i.1 := fun i route =>
    I.route_apart R.run cut end_ jt lt (acts_of_made made) history L V free busy holders look out separate reading route
  rcases sel with sel | route
  case inr => exact away o route (List.isPrefixOf_iff_prefix.mp own)
  refine I.selection_apart R.run cut lt (acts_of_made made) history L V ne ys free
    (fun i under alive q held => holders i under alive (.place q) held) sel away ?_ links live
    (List.isPrefixOf_iff_prefix.mp own)
  intro q from_ mutable
  obtain ⟨m, less, old⟩ := prior q from_
  have named : ¬ OwnRelease (ms t) s { kind := .read, place := q } := fun h => by cases h.1
  have layer := I.read_before R cut lt history (.inr ⟨rfl, less⟩) old named
    (reads _ _ _ _ _ lt old named mutable rfl)
  exact ⟨_, ov_covers_refl _, (layer _ _ _ _ _ _ _ _ L jt free ys).actual⟩

/-- Mutable reads used to trace handles are reconstructed from the same
local facts as writes. Neither branch asks for an earlier read in the
induction hypothesis. -/
theorem MemberInputs.callStep (I : MemberInputs c env r J view ms p)
    (routes : RoutesOnPath c env view.views (physical c view.views (launchDenotes view)) ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (kept : ∀ u, u ≤ p → ∀ act, InUse c env ms u act → ActivationKeepsArguments c env prog r ms u act)
    (copies : CopyStep prog c env r view ms p)
    (other : LayerStep false prog c env r view ms p)
    (inputs : CallLocal prog c env r view ms p) (returns : CallReturnsInside prog c env r ms p) :
    CallStep prog c env r view ms p := by
  have reads : HolderReads prog c env r view ms p := by
    intro u m w d b lt made named mutable _ history
    exact ⟨I.mutable_step R cut end_ tails kept lt made named history mutable inputs returns,
      copies u m w d b lt made named history, other u m w d b lt made named history⟩
  intro t n s x a lt made named history
  cases mode : a.place.root.immutableB with
  | false => exact I.mutable_step R cut end_ tails kept lt made named history mode inputs returns
  | true =>
    intro j st g members cells next y k L jt free ys _ _ _ _
    suffices ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a from
      ⟨⟨a, ov_covers_refl _, this⟩, fun _ => this⟩
    rcases end_.classify R L jt lt made named ys with listed | passed | copy |
        ⟨o, root, _⟩ | ⟨o, root, read, _⟩
    · exact listed
    · rcases passed.2 with ⟨_, _, root, _⟩ | ⟨_, root, _⟩ <;> rw [root] at mode <;> cases mode
    · obtain ⟨_, _, root⟩ := copy
      rw [root] at mode
      cases mode
    · rw [root] at mode
      cases mode
    · exact I.frozen_listed routes R cut end_ reads L jt lt ys made free history root read

theorem MemberInputs.result (I : MemberInputs c env r J view ms p)
    (routes : RoutesOnPath c env view.views (physical c view.views (launchDenotes view)) ms p)
    (facts : LaunchFactsHold c env J view) (own7 : SeparatesAsOwn7 c.code J view)
    (M : MixedInputs prog c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (copies : CopyStep prog c env r view ms p)
    (other : LayerStep false prog c env r view ms p)
    (inputs : CallLocal prog c env r view ms p) (returns : CallReturnsInside prog c env r ms p) :
    MemberResult prog c env r view ms p :=
  I.induct R cut copies
    (I.callStep routes R cut end_ tails
      (M.keeps cut end_.rows (M.run.launchFacts I.redirects.cells facts) own7) copies other inputs returns) other

/-- Check an indexed write or consumption at its common launch with
a sibling. The sibling listing may be prospective. The writer's
listing is physical, including the first redirect for a copy. This
uses the result of the access induction only after preservation. -/
theorem MemberResult.physical_write (joint : MemberResult prog c env r view ms p)
    (I : MemberInputs c env r J view ms p) (run : RunTo c env ms p)
    {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (under : y <+: s)
    (made : MadeAt ms t n s x a) (writes : a.writes = true) (named : ¬ OwnRelease (ms t) s a) :
    (CopyRoot a.place.root → CopyOrigin (ms t) y s a) ∧
    ∀ z l, MemberLaunch c env ms p j st g members cells next z l → l.index ≠ k.index →
      ∀ d, ListedAt view.views (physical c view.views (launchDenotes view)) (ms p) (ms j) g z l d →
        d.place.overlaps a.place = false := by
  have free := L.free_of_descendant run cut lt made under
  have layer := (joint.accesses t lt n s x a made named).2 _ _ _ _ _ _ _ _ L jt free under
  refine ⟨layer.origin, ?_⟩
  intro z l B ne d listed
  obtain ⟨_, _, turn, kind, strand⟩ := turn_of_made made
  have W := end_.writer (I.redirects.cells _ (run.started (Nat.le_of_lt L.begins.lt)) free) run L (turn.endpoint run lt) kind (by rw [strand]; exact under)
  have launch : LaunchingAt c env (ms j) g :=
    ⟨run.started (Nat.le_of_lt L.begins.lt), free, _, _, _, _, L.site⟩
  exact listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) B L ne listed layer.actual writes

#print axioms MemberResult.physical_write

/-- Obligations on a path to the chosen endpoint. The non-call
branch can use the same induction hypotheses as the call branch. -/
structure MemberLocals (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (J : Judges Q) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  mixed : MixedInputs prog c env r J view ms p
  row : RowPremises prog c r env ms p
  states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q
  other : LayerStep false prog c env r view ms p
  calls : CallLocal prog c env r view ms p
  callCopies : CopyLocal true prog c env r view ms p
  otherCopies : CopyLocal false prog c env r view ms p
  reserved : ReservedCells c env ms p
  joint : ∀ j st g xs cs next y k, MemberLaunch c env ms p j st g xs cs next y k →
    ¬ Race (ms j).trace → Physical.PlainJoint (launchDenotes view (ms j) g) k.index
  returns : CallReturnsInside prog c env r ms p

/-- Pick the execution for the endpoint reading before applying the
joint induction, so the place and its position words share a launch. -/
theorem RedirectInputs.covered_of_local (D : RedirectInputs c env J view)
    (places : RowsNameTheirPlaces (P := SourcePt) c env)
    (layered : RoutesLayered c env view.views (physical c view.views (launchDenotes view)))
    (counted : HandlesAreCounted (P := SourcePt) c env)
    (tails : FirstFramesMakeNoTail c env view.views)
    (values : StartArgsAreValues (P := SourcePt) c)
    (launchFacts : LaunchFactsHold c env J view) (own7 : SeparatesAsOwn7 c.code J view)
    (grounds : ∀ m g, LaunchingAt c env m g → LaunchGroundsAt J view m g)
    (spared : WritesSpareWords c env view)
    (localFacts : ∀ ms p, RunTo c env ms p → MemberEndpoint c env J view (ms p) →
      ∀ before last, TraceCut (ms p) before last → MemberLocals prog c env r J view ms p) :
    MemberAccessesCovered c env view.views (physical c view.views (launchDenotes view)) := by
  have extra : AfterRaceFree c env (fun m => RowsStayLocalIn c env m ∧
      (∀ u, PassesThrough c env m u → HandlesCountedIn u) ∧
      FirstFrameTailsIn c (viewsAt c view.views m) env m ∧
      ∀ D : Denotes Q, ReadAtLaunches c env (physical c view.views (launchDenotes view)) m D →
        RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c view.views m) D m) c env m) :=
    fun m n src reach free step => ⟨places m n src reach free step,
      counted m n src reach free step, tails m n src reach free step,
      layered m n src reach free step⟩
  apply D.covered extra
  intro ms p run end_ facts before last cut
  have L := localFacts ms p run end_ before last cut
  have I : MemberInputs c env r J view ms p :=
    ⟨values, facts.1, L.states, facts.2.1, D.rows, grounds, spared, L.joint⟩
  have joint := I.result (.of_layered facts.2.2.2 run) launchFacts own7 L.mixed L.row cut end_ facts.2.2.1
    (I.copy_step L.row end_.rows L.reserved L.callCopies L.otherCopies) L.other L.calls L.returns
  exact ⟨I.counted, fun t lt n s x a made named =>
    (joint.accesses t lt n s x a made named).2⟩

#print axioms RedirectInputs.covered_of_local
#print axioms MemberInputs.frozen_listed
#print axioms MemberInputs.result

end Kernel.CallProof
