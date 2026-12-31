module

public import Whitefoot.ConcurrencyProof.WordOrigins
public import Whitefoot.ConcurrencyProof.SourceWaits
public import Whitefoot.SourceCellHandles
public import Whitefoot.CallProof.MemberHistory
public import Whitefoot.CallProof.MemberRedirect

/-! # What remains after locating the operands of decision operations

The creation check persists even if the word has never been read.
Keep it separate from the argument for the origin of a read or claim.
-/

@[expose] public section


namespace Kernel.WordOrigins

open RootChanges

variable {C P Q T : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {m last : Machine P} {tc : TypeCells T} {rootTy : Machine P → Root → Option T}
  {views : P → SiteView Q}

/-- Read the occupied paths at each turn from the creation history. -/
theorem siteHistory {code : Started SiteCode} {last : Machine SourcePt}
    {decl : Machine SourcePt → Root → Option T} {track : Machine SourcePt → CreationList T → Prop}
    {initial : CreationList T} (rows : RowsStayLocalIn code env last)
    (counted : ∀ u, PassesThrough code env last u → HandlesCountedIn u)
    (facts : ActualRowHandleFacts code env last)
    (first : CreationTypesAt (Machine.start code) initial)
    (history : CreationHistory code env last track initial)
    (roots : ∀ u v src, StepOn code env last u v src →
      ∀ H, track u H → CreationTypesAt u H → HandleOrigin.RootEvidence tc decl u H) :
    History code env last tc decl := by
  refine ⟨siteCode_handlesNotMade facts, rows, siteCode_guardsNameNoWord code.code, counted, ?_⟩
  intro u v src on
  obtain ⟨H, tracked, types⟩ := history.before first on.before (.step _ _ _ _ on.step on.after)
  exact ⟨H, types, roots _ _ _ on H tracked types⟩

/-- Only the launch projection is needed for permission. -/
theorem silentOfTaken {den : Denotes Q} {y : StrandId} {k : MemberKey}
    (start : Reaches c env (Machine.start c) last) (fits : LaunchesFitIn c J V den env last)
    (choice : PermittedChoice J V env) (member : (y,k) ∈ last.members) (taken : k.taken = true) :
    J.reachesWord ((V k.origin k.site).member k.index).calls = false := by
  obtain ⟨b, launch, starts, _⟩ := LaunchAccesses.sharedLaunch start member member taken taken rfl rfl
  obtain ⟨before, present, run, pending, ⟨fs, frames⟩, ⟨evs, row⟩, yes, step, rest⟩ := launch
  have fit := (fits b.before b.starter b.frame fs b.store evs b.entries b.cells b.next
    ⟨before, .step _ _ _ (.strand b.starter.id) step rest⟩
    (List.mem_of_find?_eq_some present) run pending frames row).1
  rw [yes] at fit
  have free := SiteView.unbarred _ J fit (choice _ _ yes) starts.2.2.2.1
  rw [starts.2.1, starts.1]
  exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
    (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp free).1).1).1).2

/-- The single-access input to the classification of external writes.
Neither the waiting projection nor a cover of writes is used. -/
theorem madeAt {code : Started SiteCode} {ms : Nat → Machine SourcePt} {p t n : Nat}
    {a : Access} {s y : StrandId} {x : ActId} {k : MemberKey} {den : Denotes Q}
    {decl : Machine SourcePt → Root → Option T} {inside : Place → Prop}
    (run : RunTo code env ms p) (fits : LaunchesFitIn code J V den env (ms p))
    (choice : PermittedChoice J V env) (member : (y,k) ∈ (ms p).members) (taken : k.taken = true)
    (history : History code env (ms p) tc decl)
    (region : Region code env (ms p) y tc decl J ((V k.origin k.site).member k.index).calls inside)
    (lt : t < p) (made : MadeAt ms t n s x a) (below : y <+: s) :
    ∀ o, a.place.root = .word o → a.shared = true → OwnRoot y a.place.root := by
  intro o root shared
  have reach := run.started (Nat.le_refl p)
  have silent := silentOfTaken reach fits choice member taken
  obtain ⟨i, e, event, kind, strand⟩ := CallProof.turn_of_made made
  have seen := event.endpoint run lt
  have owner := (StrandTrace.logged reach).homes i e seen (fun _ h => by rw [kind] at h; cases h)
  have mem : e ∈ (ms p).trace.toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact seen : (ms p).trace.toList[i]? = some e)
  exact (region.access history silent ⟨reach, .refl _⟩ mem kind
    (ov_prefix_trans (strand.symm ▸ below) owner.under) root shared).1

/-- Classify the operand sources for every enclosing member, including
an ordered member. The endpoint fixes the views on the entire path. -/
def Regions (c : C) [Code C P] (env : Env) (J : Judges Q) (V : Views Q) (last : Machine P)
    (tc : TypeCells T) (rootTy : Machine P → Root → Option T) : Prop :=
  ∀ y k, (y,k) ∈ last.members → J.reachesWord ((V k.origin k.site).member k.index).calls = false →
    ∃ inside, Region c env last y tc rootTy J ((V k.origin k.site).member k.index).calls inside

/-- The remaining condition on the store, strands and results.
The object can be dead and the trace need contain no access. -/
def PrivateCreations (J : Judges Q) (V : Views Q) (m : Machine P) : Prop :=
  ∀ y k, (y,k) ∈ m.members → J.reachesWord ((V k.origin k.site).member k.index).calls = false →
    ∀ o, KindIs m o .word → y <+: o.1 → m.privateWord y (.word o) = true

theorem creation_origin {e : Event} {o : ObjId} (reach : Reaches c env (Machine.start c) m)
    (mem : e ∈ m.trace.toList) (kind : e.kind = .create o) : o.1 = e.origin := by
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at hit
  by_cases early : i < (Machine.start c : Machine P).trace.size
  · obtain ⟨_, org, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ :=
      Machine.start_event (HandlePlaces.start_mem reach early hit) <;> rw [kind] at k <;> cases k
    exact org.symm
  obtain ⟨_, _, _, on, fresh, seen⟩ := HandlePlaces.locate reach i e (Nat.le_of_not_lt early) hit
  exact created on (StrandTrace.mem_events fresh seen) kind

theorem privateOfCalls (reach : Reaches c env (Machine.start c) m)
    (calls : wordCallsIn J V m = true) : PrivateCreations J V m := by
  rintro y k member silent o ⟨ob, found, word⟩ under
  have valid := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).2 o (.word o) (.inr rfl)
  obtain ⟨e, mem, kind, org⟩ := valid.creation ((ObjectPlaces.life_ne m o).mpr (by rw [found]; simp))
  have here := List.all_eq_true.mp calls e mem
  simp only [kind, found, Option.any_some, word, beq_self_eq_true, Bool.not_true, Bool.false_or] at here
  simpa [silent, org, List.isPrefixOf_iff_prefix.mpr under] using List.all_eq_true.mp here (y,k) member

theorem calls_iff (history : History c env last tc rootTy)
    (regions : Regions c env J V last tc rootTy) (path : PassesThrough c env last m) :
    wordCallsIn J V m = true ↔ PrivateCreations J V m := by
  refine ⟨privateOfCalls path.1, fun priv => List.all_eq_true.mpr fun e mem => ?_⟩
  have visible (r : Root) (find : ∀ y k, (y,k) ∈ m.members → y <+: e.origin →
      J.reachesWord ((V k.origin k.site).member k.index).calls = false →
      ∃ o, r = .word o ∧ KindIs m o .word ∧ y <+: o.1) :
      (m.members.all fun (y,k) => !y.isPrefixOf e.origin || m.privateWord y r ||
        J.reachesWord ((V k.origin k.site).member k.index).calls) = true := by
    refine List.all_eq_true.mpr ?_
    rintro ⟨y,k⟩ member
    by_cases pre : y.isPrefixOf e.origin = true
    · cases h : J.reachesWord ((V k.origin k.site).member k.index).calls with
      | true => simp [h]
      | false =>
        obtain ⟨o, rfl, word, under⟩ := find y k member (List.isPrefixOf_iff_prefix.mp pre) h
        simp [priv y k member h o word under]
    · simp [pre]
  cases kind : e.kind with
  | create o =>
    cases test : (m.obj? o).any (·.kind == .word) with
    | false => simp [test]
    | true =>
      obtain ⟨ob, found, eq⟩ := (Option.any_eq_true _ _).mp test
      simp only [test, Bool.not_true, Bool.false_or]
      exact visible _ fun _ _ _ under _ =>
        ⟨o, rfl, ⟨ob, found, eq_of_beq eq⟩, by rw [creation_origin path.1 mem kind]; exact under⟩
  | access a =>
    cases shared : a.shared with
    | false => simp [shared]
    | true =>
      simp only [shared, Bool.not_true, Bool.false_or]
      apply visible
      intro y k member under silent
      obtain ⟨_, region⟩ := regions y k (MemberWords.membersAlong path.2 path.1 _ member) silent
      obtain ⟨o, root⟩ : ∃ o, a.place.root = .word o := by
        cases eq : a.place.root <;> simp [Access.shared, eq] at shared ⊢
      obtain ⟨own, word⟩ := region.access history silent path mem kind under root shared
      rw [root] at own
      exact ⟨o, root, word, List.isPrefixOf_iff_prefix.mp own⟩
  | _ => rfl

/-- At an endpoint, the only residual check is on the holders of
objects created under the member, at every prefix of this history. -/
theorem atEndpoint (history : History c env last tc rootTy)
    (regions : Regions c env J V last tc rootTy) :
    (∀ m, PassesThrough c env last m → wordCallsIn J V m = true) ↔
    ∀ m, PassesThrough c env last m → PrivateCreations J V m :=
  ⟨fun calls m path => (calls_iff history regions path).mp (calls m path),
   fun priv m path => (calls_iff history regions path).mpr (priv m path)⟩

theorem afterRaceFree (history : AfterRaceFree c env fun m => History c env m tc rootTy)
    (regions : AfterRaceFree c env fun m => Regions c env J (viewsAt c views m) m tc rootTy) :
    WordCallsAreTold c env J views ↔ AfterRaceFree c env fun m =>
      ∀ n, PassesThrough c env m n → PrivateCreations J (viewsAt c views m) n := by
  constructor
  · intro words u m s past free step
    exact (atEndpoint (history u m s past free step) (regions u m s past free step)).mp
      (words u m s past free step)
  · intro priv u m s past free step
    exact (atEndpoint (history u m s past free step) (regions u m s past free step)).mpr
      (priv u m s past free step)

theorem waits (history : AfterRaceFree c env fun m => History c env m tc rootTy)
    (regions : AfterRaceFree c env fun m => Regions c env J (viewsAt c views m) m tc rootTy)
    (rows : MembersWaitAsTold c env views)
    (priv : AfterRaceFree c env fun m => ∀ n, PassesThrough c env m n →
      PrivateCreations J (viewsAt c views m) n) : WaitsAreInTheView c env J views :=
  WaitsAreInTheView.of_parts c env J views rows ((afterRaceFree history regions).mpr priv)

/-- For a first taken launch only the predecessor is ordered. No
race hypothesis is required on either side of this edge. -/
theorem orderedEdge {code : Started SiteCode} {ty : SourceTyping} {v : SourcePt → SiteView Q}
    {decl : Machine SourcePt → Root → Option T} {u m : Machine SourcePt} {src : StepSource}
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code v)
    (past : Reaches code env (Machine.start code) u) (ordered : NoneTaken u)
    (step : stepAt code env u src = some m)
    (data : ∀ a b s, Reaches code env (Machine.start code) a → NoneTaken a →
      stepAt code env a s = some b → History code env b tc decl ∧
        Regions code env J (viewsAt code v b) b tc decl) :
    WaitsInViewIn code J (viewsAt code v m) env m ↔
      ∀ n, PassesThrough code env m n → PrivateCreations J (viewsAt code v m) n := by
  obtain ⟨history, regions⟩ := data u m src past ordered step
  exact ⟨fun h => (atEndpoint history regions).mp h.2, fun h =>
    ⟨siteCode_waitingRowsIn checks tells m, (atEndpoint history regions).mpr h⟩⟩

#print axioms madeAt
#print axioms afterRaceFree
#print axioms orderedEdge

variable {den : Machine P → Frame P → PlaceReading Q} {typeOf : Q → Option T} {outside : T → Prop}

/-- What write typing does establish for a handle of a container.
A write that the reader says may hold a shared handle can be a
definition. In that case the old binding is empty. -/
theorem externalWrite (typed : MemberWritesTyped c env views den tc typeOf outside rootTy)
    (fits : LaunchesFitTheirViews c env J views den)
    (choice : PermittedLaunches c env J views (Machine.start c))
    {u last m n : Machine P} {s src : StepSource}
    (past : Reaches c env (Machine.start c) u) (free : ¬ Race u.trace) (step : stepAt c env u s = some last)
    (on : StepOn c env last m n src) {y : StrandId} {k : MemberKey}
    (mem : (y,k) ∈ m.members) (taken : k.taken = true)
    {i : Nat} {e : Event} {a : Access} (under : y <+: e.origin)
    (low : m.trace.size ≤ i) (hit : n.trace[i]? = some e) (kind : e.kind = .access a)
    (writes : a.writes = true) (program : n.objectReleaseAt i = false) (far : ¬ OwnRoot y a.place.root) :
    ∃ t, rootTy m a.place.root = some t ∧ outside t ∧
      ∃ b ∈ ((viewsAt c views last k.origin k.site).member k.index).accesses,
        CoversWrite (denotesAt c env den last) k b a ∧
        ((b.defines = true ∧ m.store.root? a.place.root = none) ∨ J.holdsHandle b.place = false) := by
  obtain ⟨t, decl, out, b, listed, own, wr, empty, loc⟩ :=
    typed u last s past free step m n src y k i e a on.before on.step on.after mem taken under
      low hit kind writes program far
  refine ⟨t, decl, out, b, listed, ⟨own, wr, ?_⟩, ?_⟩
  · exact loc.imp_right fun ⟨q, x, at_, named, cover, _⟩ => ⟨q, x, at_, named, cover⟩
  cases h : b.defines with
  | true => exact .inl ⟨rfl, empty h⟩
  | false =>
    have clear := takenWritesNoHandle choice fits past free step on.before
      (.step _ _ _ _ on.step on.after) y k mem taken
    refine .inr (Bool.eq_false_iff.mpr fun yes => ?_)
    have barred : J.writesHandle ((viewsAt c views last k.origin k.site).member k.index) = true :=
      List.any_eq_true.mpr ⟨b, listed, by simp [own, wr, h, yes]⟩
    rw [clear] at barred
    contradiction

/-- A concrete way for the creation check to fail, even at a definition
of a previously empty binding. No access of the word is required. -/
theorem published {m : Machine P} {V : Views Q} {y : StrandId} {k : MemberKey}
    {o t : ObjId} {act : ActId} {name : String} {h : Held}
    (past : Reaches c env (Machine.start c) m) (member : (y,k) ∈ m.members)
    (silent : J.reachesWord ((V k.origin k.site).member k.index).calls = false)
    (word : RootChanges.KindIs m o .word) (under : y <+: o.1)
    (container : t ∈ m.store.handleContainers o)
    (stored : (.binding act name, h) ∈ m.store.roots) (has : t ∈ h.handleList)
    (far : ¬ OwnRoot y (.binding act name)) : wordCallsIn J V m = false := by
  refine Bool.eq_false_iff.mpr fun calls => ?_
  have priv := privateOfCalls past calls y k member silent o word under
  simp only [Machine.privateWord, Bool.and_eq_true_iff, Machine.handlesConfined] at priv
  have all := List.all_eq_true.mp priv.2 t container
  simp only [Bool.and_eq_true_iff] at all
  have own := List.all_eq_true.mp all.1.1.2 _ stored
  exact far (by simpa [OwnRoot, has] using own)

end Kernel.WordOrigins
