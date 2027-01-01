module

public import Whitefoot.ConcurrencyProof.CleanupSteps
public import Whitefoot.ConcurrencyProof.ReorderOrders
public import Whitefoot.ConcurrencyProof.ReorderRuns

/-!
# An overlapped execution rearranged into a serial one and late steps (#1870)

`takenReordersToSerial_of` proves `TakenReordersToSerial`, piece 2 of part
L12's simulation, from `CleanupTransfers`, `MemberStepsApart`,
`MemberStepsSpare` and `ChapterTwelveRaceFree`. The argument is in
`research/investigations/spec-redesign/LEAN-L12/1870.md`.

The execution is a path of drained steps (`ReorderItems.projected`), which
exchanges bring into the serial order (`arranged`): the steps that are not
late, each member's after those of the members before it, and then the late
ones. The path in that order is taken by an execution, first its serial part
and then its late steps (`ReorderRuns`). Where the execution goes on, that is
the rearrangement (`running`), and a source that could still step at the end
of the serial part could step at the end of the execution (`noStep`). Where a
step ended it, that step is also taken at the end of the serial part, with the
same end (`stopped`). The orders of the rearranged execution are the origins
of its effects and then what is left of the inputs' (`reordered`).

`cleanupPremises_of` gives what `CleanupTransfers` takes of an execution from
what the pieces take (`TakenFaithful`).
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- What the pieces take of an execution (`TakenFaithful`) gives what the
statements of the moved cleanup take (`CleanupPremises`), of every order of
its effects: `ChapterTwelveRaceFree` the absence of races, `ChoiceFaithful`
the counts of handles and the places the steps name, and `HandlesFaithful`
that no frozen or one-word object holds a shared handle and that each cleanup
of one ends the handles its value holds. -/
theorem cleanupPremises_of (hRace : ChapterTwelveRaceFree) {Q : Type} {J : Judges Q}
    {T : CellDomain} (facts : ChoiceFaithful (P := P) c env J T)
    (handles : HandlesFaithful (P := P) c env) : CleanupPremises (P := P) c env := by
  have quiet : NoExhaustion env := by
    obtain ⟨⟨_, _, h⟩, _⟩ := facts env (Machine.start c) (.refl env) (.refl _)
    exact h.inexhaustible
  have within : env.unordered.Within env := Env.Within.unordered quiet
  have counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m := by
    intro m r
    obtain ⟨⟨_, _, h⟩, _⟩ := facts _ m within r
    exact h.faithful.counted m ⟨r, .refl _⟩
  refine ⟨fun m r => ?_, counted, fun m r => ?_, fun m r => (handles _ m within r).frozen,
    fun m r => (handles _ m within r).owed⟩
  · obtain ⟨⟨V, den, h⟩, _⟩ := facts _ m within r
    exact hRace C P Q c _ J V den m h.separation h.permitted h.values r h.faithful
  · obtain ⟨⟨_, _, h⟩, _⟩ := facts _ m within r
    exact h.faithful.stayLocal


namespace Reorder

open ReorderItems ReorderTree ReorderPairs ReorderRuns ReorderOrders SerialOrder StrandTrace LateSteps StepCounts
open ReorderEvents

variable {Q : Type} {J : Judges Q} {T : CellDomain} {b m n u v m₁ m₂ : Machine P} {s : StrandId}
  {r : Strand P} {src : StepSource}

/-! ## What two machines that agree but for cleanups share -/

theorem recordOf (alike : Machine.AlikeButCleanup m n) (look : m.strand? s = some r) :
    ∃ y, n.strand? s = some y ∧ y.untimed = r.untimed := by
  have same := alike.strands s
  rw [look, Option.map_some] at same
  exact Option.map_eq_some_iff.mp same.symm

theorem settledOf (distinct : n.Distinct) (alike : Machine.AlikeButCleanup m n) (calm : n.OwesNothing)
    (h : m.Settled) : n.Settled := by
  refine ⟨fun y k mem taken => ?_, fun y k mem taken st hst => ?_, calm⟩
  · obtain ⟨st, look, done⟩ := h.complete y k ((alike.members _).mpr mem) taken
    obtain ⟨st', look', eq⟩ := recordOf alike look
    exact ⟨st', look', (congrArg Strand.completed (a₁ := st'.untimed) (a₂ := st.untimed) eq).trans done⟩
  · obtain ⟨st', look, eq⟩ := recordOf alike.symm (strand?_of_nodup distinct.strands hst)
    have mode : st'.mode = st.mode := congrArg Strand.mode (a₁ := st'.untimed) (a₂ := st.untimed) eq
    rw [← mode]
    exact h.joined y k ((alike.members _).mpr mem) taken st' (List.mem_of_find?_eq_some look)

theorem holdingTo (distinct : m.Distinct) (like : Bare m n) {o : ObjId} :
    (∃ st ∈ m.strands, o ∈ st.holding) → ∃ st ∈ n.strands, o ∈ st.holding := by
  rintro ⟨st, hst, held⟩
  obtain ⟨y, look, eq⟩ := like.look (strand?_of_nodup distinct.strands hst)
  have same : y.holding = st.holding := congrArg Strand.holding (a₁ := bare y) (a₂ := bare st) eq
  exact ⟨y, List.mem_of_find?_eq_some look, by rw [same]; exact held⟩

theorem matchesOf (distinct : m.Distinct) (distinct' : n.Distinct) (alike : Machine.AlikeButCleanup m n)
    (calm : m.OwesNothing) (calm' : n.OwesNothing) : Machine.Matches m n := by
  have like := bare_of_alike alike
  refine ⟨alike.ended, alike.store, alike.members, fun s => ?_,
    ⟨settledOf distinct' alike calm', settledOf distinct alike.symm calm⟩,
    fun o => ⟨holdingTo distinct like, holdingTo distinct' like.symm⟩⟩
  have same := congrArg (Option.map Strand.completed) (alike.strands s)
  rw [Option.map_map, Option.map_map] at same
  exact same

theorem cleansOf (calm : m.OwesNothing) (src : StepSource) : m.sourceCleans src = false := by
  cases src with
  | terminate => rfl
  | host _ => rfl
  | strand s =>
    show m.cleansNext s = false
    unfold Machine.cleansNext
    split
    · rename_i st look
      simp [calm st (List.mem_of_find?_eq_some look)]
    · rfl

/-! ## The inputs and the pieces -/

/-- The inputs of a rearranged execution of `m`: their orders begin with the
effects of the serial part, which reached `m₁`, and then the late ones, `late`,
and go on as `env`'s do after `m`'s. -/
def reordered (env : Env) (m m₁ : Machine P) (late : List Event) : Env :=
  env.readBack (m₁.trace.toList ++ late) (rest env.inputs m.trace.toList)

/-- A rearrangement from its two executions and the items each took: `w` those
of the execution, `w₁` in the places of the orders and `w₂` as `m₂` has them. -/
theorem rearrangedOf {w w₁ w₂ : List Item} {late : List Event} (hp : CleanupPremises c env)
    (quiet : NoExhaustion env) (reach : Reaches c env (Machine.start c) m) (going : ¬ HostTerminated m)
    (cover : OrdersCover env m) (reach₂ : Reaches c env.unordered (Machine.start c) m₂) (like : Bare m₂ m)
    (fits : ∀ i ∈ w, Fit i) (is : ∀ x, Relevant m x → orderedIn x m.trace.toList = effects x w)
    (is₁ : ∀ x, Relevant m x → orderedIn x (m₁.trace.toList ++ late) = effects x w₁)
    (is₂ : ∀ x, Relevant m x → orderedIn x m₂.trace.toList = effects x w₂)
    (swaps₁ : Swaps (fun i j : Item => Exchangeable m i.origin j.origin) w w₁)
    (swaps₂ : Swaps (fun i j : Item => i.label.MayExchange j.label ∧ Exchangeable m i.origin j.origin) w w₂)
    (serial : SerialReaches c env.unordered (Machine.start c) m₁)
    (aside : LateAside c (reordered env m m₁ late) m m₁ m₂)
    (matched : m.OwesNothing → Machine.Matches m₂ m) :
    Rearranged c env (reordered env m m₁ late) m m₁ m₂ := by
  have orders : ∀ x, Relevant m x →
      Swaps (Exchangeable m) (order env.inputs x) (order (reordered env m m₁ late).inputs x) := by
    intro x rel
    rw [ReorderOrders.splits hp reach going cover rel.1, reordered, order_readBack rel.1]
    refine Swaps.append ?_ _
    unfold origins
    rw [← orderedIn_origins, ← orderedIn_origins, is x rel, is₁ x rel]
    exact originsSwap swaps₁ fits rel.1
  have plain : ∀ x, x ≠ .inner → (∀ o, x ≠ .handleEnd o) → Relevant m x :=
    fun x hx no => ⟨hx, fun o eq => absurd eq (no o)⟩
  have distinct := distinct_of_reaches reach
  have distinct₂ := distinct_of_reaches reach₂
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, orders .host (plain _ (by simp) (by simp)),
    orders .shared (plain _ (by simp) (by simp)), orders .ending (plain _ (by simp) (by simp)),
    fun o shared => orders (.handleEnd o) ⟨by simp, fun o' eq ob found => ?_⟩⟩, ?_, aside, like.ended,
    like.states, fun o => ⟨holdingTo distinct₂ like, holdingTo distinct like.symm⟩,
    fun x h => (like.members x).mpr h, ?_, matched, history m₂.trace, ?_, rfl⟩
  · cases eq
    exact shared ob found
  · unfold reordered
    rw [StepOrders.readBack_append]
    exact serialBack quiet serial (.refl _) _
  · rintro e he o kind ⟨ob, found, shared⟩
    have rel : Relevant m (.handleEnd o) := by
      refine ⟨by simp, fun o' eq ob' found' => ?_⟩
      cases eq
      rw [(like.objects o ob shared).mp found] at found'
      cases found'
      exact shared
    have mem : e ∈ orderedIn (.handleEnd o) m₂.trace.toList :=
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [ordered, kind]⟩, clear_of_handleEnd kind⟩
    rw [is₂ _ rel] at mem
    obtain ⟨i, hi, hei⟩ := List.mem_flatMap.mp mem
    have mem' : e ∈ orderedIn (.handleEnd o) m.trace.toList := by
      rw [is _ rel]
      exact List.mem_flatMap.mpr ⟨i, swaps₂.mem i hi, hei⟩
    obtain ⟨e', he', _, same⟩ := mem_orderedIn mem'
    exact ⟨e', he', EvKind.of_clear (k := e'.kind) (k' := e.kind) (congrArg Event.kind same) (by simp [kind]),
      show e'.clear.origin = e.origin from congrArg (fun e : Event => e.origin) same⟩
  · have rel := plain .host (by simp) (by simp)
    show Swaps _ (m.trace.toList.filter Event.host) (m₂.trace.toList.filter Event.host)
    rw [← orderedIn_host, ← orderedIn_host, is _ rel, is₂ _ rel]
    exact hostsSwap swaps₂ fits

/-- The items of an execution that has not ended, in the serial order: those
of the serial part, which an execution takes, and the late ones. -/
structure Arranged (c : C) (env : Env) (b : Machine P) (w sl tl : List Item) (k n u : Machine P) : Prop where
  first : Confluence.Path (itemStep c env) (Machine.start c : Machine P).drain sl k
  second : Confluence.Path (itemStep c env) k tl n
  last : Machine.AlikeButCleanup b.drain n
  fits : ∀ i ∈ w, Fit i
  follows : ∀ x, Relevant b x → orderedIn x b.trace.toList = effects x w
  swaps : Swaps (fun i j : Item => i.label.MayExchange j.label ∧ Exchangeable b i.origin j.origin) w (sl ++ tl)
  late : ∀ i ∈ tl, ReorderTree.Late b i.origin
  serial : Serial c env b sl tl k u

theorem arranged (G : Given c env J T b) (going : ¬ HostTerminated b) :
    ∃ w sl tl k n u, Arranged c env b w sl tl k n u := by
  obtain ⟨w, d, path, alike, fits, follows⟩ := projected G.cleanup G.premises G.reach going
  obtain ⟨l, n, path', same, sorted, swaps⟩ :=
    arrange G.tree (itemExchanges G.cleanup G.premises) startDrained (G.allowed alike) path
  obtain ⟨sl, tl, rfl, early, late⟩ := parts sorted
  have last := alike.trans same
  obtain ⟨k, first, second⟩ := Confluence.Path.split sl _ _ _ path'
  obtain ⟨u, serial⟩ := Given.serialPart G first second last sorted early late
  exact ⟨w, sl, tl, k, n, u, first, second, last, fits, follows, swaps, late, serial⟩

theorem stillCalm (reach : Reaches c env.unordered (Machine.start c) u) (calm : u.OwesNothing) (t : StrandId) :
    ¬ Pend u t := (calm_iff (distinct_of_reaches reach).strands).mp calm t

/-! ## Where the execution goes on -/

/-- What is late at the end of an execution was late where it steps before. -/
theorem lateBack (reach : Reaches c env.unordered (Machine.start c) u) (path : Reaches c env.unordered u v)
    (look : u.strand? s = some r) (h : ReorderTree.Late v (u.originOf s)) : ReorderTree.Late u (u.originOf s) := by
  obtain ⟨a, z, ⟨k, k', ha, hz, taken, taken', origin, site, less⟩, op, pre⟩ := h
  have hz' := listed reach path look pre hz taken'
  have ha' := siblingBack path reach hz' ha taken' taken origin.symm site.symm
  exact ⟨a, z, ⟨k, k', ha', hz', taken, taken', origin, site, less⟩,
    openBack (keepsPath path reach) (present_of reach ha' taken) op, pre⟩

/-- A source that is not late and could step at the end of the serial part
could step at the end of the execution. -/
theorem noStep {w sl tl : List Item} {k : Machine P} {late : List Event} (G : Given c env J T m)
    (R : Arranged c env m w sl tl k n u) (A : After c env m tl n u v) (calm : m.OwesNothing)
    (final : Final c env m) (eq : v.trace.toList = u.trace.toList ++ late)
    (origins' : ∀ e ∈ late, ∀ x, x ≠ .inner → ordered x e = true → AfterIncomplete m e.origin) :
    NoSerialStep c (reordered env m u late) u u := by
  intro src early
  cases stepE : stepAt c (reordered env m u late) u src with
  | none => rfl
  | some f =>
    exfalso
    have S := R.serial
    have hp := G.premises
    have countU := ReorderItems.counted S.reach
    have countV := ReorderItems.counted A.reach
    have countM := ReorderItems.counted G.reach
    have hostDone : m.hostDone = u.hostDone + late.countP (ordered .host) := by
      rw [A.like.hostDone, countV.host, eq, List.countP_append, ← countU.host]
    by_cases no : src = .terminate
    · subst no
      have none := final .terminate
      simp only [stepAt] at stepE none
      split at stepE
      · have may : m.hostMay env = true := by
          simp [Machine.hostMay, G.live, StepOrders.not_exhausted G.quiet m]
        rw [ite_eq_left may] at none
        have same : (reordered env m u late).inputs.termination = env.inputs.termination := rfl
        unfold terminateStep at stepE none
        rw [same] at stepE
        split at stepE
        · rename_i at' status term
          split at stepE
          · rename_i less
            rw [term] at none
            dsimp only at none
            rw [ite_eq_left (by omega : at' ≤ m.hostDone)] at none
            cases none
          · cases stepE
        · cases stepE
      · cases stepE
    · have opened := openOrdersAllowEveryStep C P c (reordered env m u late) u f src stepE
      have step : stepAt c env.unordered u src = some f := opened
      have reachE : Reaches c (reordered env m u late) (Machine.start c) u := by
        unfold reordered
        rw [StepOrders.readBack_append]
        exact (serialBack G.quiet S.serial (.refl _) _).reaches
      have pathV := latePath A.late
      obtain ⟨_, _, mv⟩ := moves S.reach step no
      have notLate : ¬ ReorderTree.Late m (u.originOf src.concerns) := by
        intro bad
        rw [late_bare A.like] at bad
        exact early (late_iff.mp (lateBack S.reach pathV mv.before bad))
      -- The names the inputs have at the places of the step's effects.
      have named : ∀ x, x ≠ .inner → 0 < (stepEvents u f).countP (ordered x) →
          late.filter (ordered x) = [] ∧ ∀ i, i < (stepEvents u f).countP (ordered x) →
            namesNext (u.originOf src.concerns)
              ((order env.inputs x)[m.trace.toList.countP (ordered x) + i]?) = true := by
        intro x hx made
        have names := stepNames (E := reordered env m u late) hp rfl reachE stepE no hx
        have left : (order (reordered env m u late).inputs x).drop (u.trace.toList.countP (ordered x)) =
            origins x late ++ (order env.inputs x).drop (m.trace.toList.countP (ordered x)) := by
          rw [reordered, order_readBack hx, origins_append, List.append_assoc, ← origins_length,
            List.drop_left, order_rest hx]
        rw [left] at names
        have own : ∀ i, i < (stepEvents u f).countP (ordered x) →
            (origins x (stepEvents u f))[i]? = some (u.originOf src.concerns) := by
          intro i less
          rw [← origins_length] at less
          rw [List.getElem?_eq_getElem less]
          have mem := List.getElem_mem less
          obtain ⟨e, he, same⟩ := List.mem_map.mp mem
          obtain ⟨he, is⟩ := List.mem_filter.mp he
          rw [← same, (StepOrders.orderedOrigins S.reach step no he hx is).2]
        have empty : late.filter (ordered x) = [] := by
          cases found : late.filter (ordered x) with
          | nil => rfl
          | cons e es =>
            exfalso
            have here := names 0 _ (own 0 made)
            simp only [origins, found, List.map_cons, List.cons_append, List.getElem?_cons_zero, namesNext,
              beq_iff_eq] at here
            have mem : e ∈ late.filter (ordered x) := by
              rw [found]
              exact List.mem_cons_self
            obtain ⟨he, is⟩ := List.mem_filter.mp mem
            have bad := origins' e he x hx is
            rw [here] at bad
            exact notLate (late_iff.mpr bad)
        refine ⟨empty, fun i less => ?_⟩
        have here := names i _ (own i less)
        rw [origins, empty, List.map_nil, List.nil_append, List.getElem?_drop] at here
        exact here
      -- The step from the end of the serial part's drained path.
      obtain ⟨d', drained, _⟩ := (G.cleanup.2.2.1 C P c env u f src hp S.reach step).2
        (cleansOf (S.calm calm) src) no
      obtain ⟨j, labelJ, originJ⟩ : ∃ j : Item, j.label = drainedLabelOf u f src ∧
          j.origin = u.originOf src.concerns := ⟨⟨_, _⟩, rfl, rfl⟩
      have sourceJ : j.strand = src.concerns := by
        show j.label.source.concerns = _
        rw [labelJ]
        rfl
      have E := itemExchanges (P := P) G.cleanup hp
      have goodU : Drained c env u.drain := ⟨(drain_distinct (distinct_of_reaches S.reach)).1, u, S.reach, .refl _⟩
      have goodK : Drained c env k := ⟨S.distinct, u, S.reach, S.alike⟩
      have goodN : Drained c env n := ⟨A.distinct, v, A.reach, A.alike⟩
      have goodM : Drained c env m.drain := ⟨(drain_distinct (distinct_of_reaches G.reach)).1, m, G.reach, .refl _⟩
      have stepU : itemStep c env u.drain j = some d' := by
        refine itemStep_some.mpr ⟨?_, by rw [labelJ]; exact drained⟩
        rw [sourceJ, originJ, (bare_reached hp S.reach).origin]
      obtain ⟨f₁, stepK, _⟩ := E.bisim _ _ _ _ goodU goodK S.alike stepU
      have hostsJ : hosts j.label = (stepEvents u f).countP (ordered .host) := by
        rw [labelJ, List.countP_eq_length_filter]
        rfl
      have lateItems : orderedIn .host late = effects .host tl := by
        have h := A.follows .host ⟨by simp, fun o eq => by cases eq⟩
        rw [eq, orderedIn_append] at h
        exact List.append_cancel_left h
      have alone : ∀ i ∈ tl, hosts i.label = 0 ∨ hosts j.label = 0 := by
        intro i hi
        by_cases zero : hosts j.label = 0
        · exact .inr zero
        · left
          have empty := (named .host (by simp) (by omega)).1
          have empty : orderedIn .host late = [] := by rw [orderedIn, empty, List.map_nil]
          rw [lateItems] at empty
          have none := List.flatMap_eq_nil_iff.mp empty i hi
          show (i.label.events.filter Event.host).length = 0
          rw [← orderedIn_host]
          exact congrArg List.length none
      obtain ⟨f₂, stepN⟩ := G.goOn R.second S.reach S.distinct S.alike R.last R.late
        (by rw [originJ]; exact notLate) alone stepK
      obtain ⟨f₃, stepM, _⟩ := E.bisim _ _ _ _ goodN goodM R.last.symm stepN
      rw [drain_of_owesNothing calm] at stepM
      obtain ⟨originM, stepM⟩ := itemStep_some.mp stepM
      rw [labelJ] at stepM
      obtain ⟨_, g, stepG, label, _⟩ := drainedStep_some.mp stepM
      have stepG : stepAt c env.unordered m src = some g := stepG
      have originM : m.originOf src.concerns = u.originOf src.concerns := by
        rw [← originJ, ← sourceJ]
        exact originM
      have counts : ∀ x, (stepEvents m g).countP (ordered x) = (stepEvents u f).countP (ordered x) := by
        intro x
        have same : EventsAlike (stepEvents m g) (stepEvents u f) := label.1.2.1
        rw [← orderedIn_length, ← orderedIn_length, same.ordered x]
      have again := stepAt_named G.quiet countM stepG no fun x i hx less => by
        rw [counts x] at less
        obtain ⟨empty, names⟩ := named x hx (by omega)
        refine ⟨by rw [originM]; exact names i less, fun host => ?_⟩
        subst host
        have room := stepRoom reachE stepE no less
        have zero : late.countP (ordered .host) = 0 := by
          rw [List.countP_eq_length_filter, empty]
          rfl
        rw [hostDone, zero, Nat.add_zero]
        exact room
      rw [final src] at again
      cases again

theorem running (G : Given c env J T m) (reach : Reaches c env (Machine.start c) m) (cover : OrdersCover env m)
    (going : ¬ HostTerminated m) :
    ∃ (env' : Env) (m₁ m₂ : Machine P), Rearranged c env env' m m₁ m₂ ∧
      (Final c env m → (m.ended = none → m.OwesNothing) → NoSerialStep c env' m₁ m₁) := by
  obtain ⟨w, sl, tl, k, n, u, R⟩ := arranged G going
  have S := R.serial
  obtain ⟨v, A⟩ := Given.latePart G S.reach S.alike S.distinct R.second R.last R.late
    fun calm t owes => absurd owes (stillCalm S.reach (S.calm calm) t)
  obtain ⟨late, eq, origins'⟩ := lateEvents A.late S.reach (A.like.ended.symm.trans G.live)
  have is : ∀ x, Relevant m x → orderedIn x v.trace.toList = effects x (sl ++ tl) := by
    intro x rel
    rw [A.follows x rel, S.follows x rel]
    exact List.flatMap_append.symm
  refine ⟨reordered env m u late, u, v, rearrangedOf G.premises G.quiet reach going cover A.reach A.like.symm
    R.fits R.follows (fun x rel => by rw [← eq]; exact is x rel) is (R.swaps.mono fun _ _ h => h.2) R.swaps S.serial
    (.inl A.late) fun calm => ?_, fun final owes => noStep G R A (owes G.live) final eq origins'⟩
  have alike := A.alike.trans R.last.symm
  rw [drain_of_owesNothing (A.calm calm), drain_of_owesNothing calm] at alike
  exact matchesOf (distinct_of_reaches A.reach) (distinct_of_reaches G.reach) alike (A.calm calm) calm

/-! ## Where a step ended the execution -/

theorem lateUp {a d : Machine P} (up : ∀ x, AfterIncomplete u x → AfterIncomplete m x)
    (h : LateReaches c env u a d) : LateReaches c env m a d := by
  induction h with
  | refl => exact .refl _
  | step a a' d s late step _ ih => exact .step a a' d s (up _ late) step ih

theorem stopped (G : Given c env J T u) (reach : Reaches c env (Machine.start c) u)
    (stepE : stepAt c env u src = some m) (ended : m.ended ≠ none) (cover : OrdersCover env m)
    (going : ¬ HostTerminated m) :
    ∃ (env' : Env) (m₁ m₂ : Machine P), Rearranged c env env' m m₁ m₂ ∧
      (Final c env m → (m.ended = none → m.OwesNothing) → NoSerialStep c env' m₁ m₁) := by
  obtain ⟨no, before⟩ := notTermination reach stepE going
  have hp := G.premises
  have step := openOrdersAllowEveryStep C P c env u m src stepE
  have reachM := G.reach.tail step
  have strands := (Invariants.endKeeps step G.live ended).1
  have keeps := keepsAny G.reach step
  have up : ∀ x y, Exchangeable u x y → Exchangeable m x y := by
    rintro x y (⟨z, k, mem, h⟩ | ⟨z, k, mem, h⟩)
    · exact .inl ⟨z, k, keeps.members _ mem, h⟩
    · exact .inr ⟨z, k, keeps.members _ mem, h⟩
  have lateUp' : ∀ x, AfterIncomplete u x → AfterIncomplete m x := by
    rintro x ⟨k, ⟨z, pre, mem⟩, taken, a, k', st, ha, taken', origin, site, less, look, active⟩
    exact ⟨k, ⟨z, pre, keeps.members _ mem⟩, taken, a, k', st, keeps.members _ ha, taken', origin, site, less,
      (StrandOrigins.strand?_same strands a).trans look, active⟩
  obtain ⟨w, sl, tl, k, n, u₀, R⟩ := arranged G before
  have S := R.serial
  -- The step that ended the execution, as an item.
  obtain ⟨y, labelY, originY⟩ : ∃ y : Item, y.label = drainedLabelOf u m src ∧ y.origin = u.originOf src.concerns :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  have sourceY : y.label.source = src := by rw [labelY]; rfl
  have earlyY : ¬ ReorderTree.Late u y.origin := by
    intro late
    rw [originY] at late
    have known : Known c env.unordered u u :=
      ⟨G.reach, G.live, fun z k taken => (memberState G.all G.reach G.live).taken z k taken⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, live⟩ := lateStep G.all known G.reach (.refl _) (late_iff.mp late) step
    exact ended live
  have E := itemExchanges (P := P) G.cleanup hp
  have endM := (bare_reached hp reachM).ended
  obtain ⟨cleans, projects⟩ := G.cleanup.2.2.1 C P c env u m src hp G.reach step
  have own : u.sourceCleans src = false := by
    cases h : u.sourceCleans src with
    | false => rfl
    | true =>
      have same := (cleans h).ended
      rw [← endM, ← (bare_reached hp G.reach).ended, G.live] at same
      exact absurd same.symm ended
  obtain ⟨d', drained, alikeD⟩ := projects own no
  have stepY : itemStep c env u.drain y = some d' := by
    refine itemStep_some.mpr ⟨?_, by rw [labelY]; exact drained⟩
    show u.drain.originOf y.label.source.concerns = y.origin
    rw [sourceY, originY, (bare_reached hp G.reach).origin]
  have goodU : Drained c env u.drain := ⟨(drain_distinct (distinct_of_reaches G.reach)).1, u, G.reach, .refl _⟩
  have goodN : Drained c env n := E.goodPath (R.first.append R.second) startDrained
  obtain ⟨f, stepN, alikeF⟩ := E.bisim _ _ _ _ goodU goodN R.last stepY
  obtain ⟨f', stepK, sameEnd, apart⟩ := G.goBack R.second S.reach S.distinct S.alike R.last R.late earlyY stepN
  -- It is taken at the end of the serial part, from `a`.
  obtain ⟨a, m₁, l₁, ex⟩ := G.expandItem S.reach S.distinct S.alike stepK
  have liveA := live_of_step ex.takes.step
  have live₀ := liveBefore ex.clean liveA
  have endF : f.ended = m.ended := alikeF.ended.symm.trans (alikeD.ended.symm.trans endM.symm)
  have end₁ : m₁.ended = m.ended :=
    (bare_reached hp ex.reach₂).ended.trans (ex.alike.ended.trans (sameEnd.trans endF))
  have source : l₁.source = src := ex.label.1.1.trans sourceY
  have alikeA : Machine.AlikeButCleanup a.drain k :=
    (cleaned hp ex.clean S.reach live₀).2.1.symm.trans S.alike
  obtain ⟨v, A⟩ := Given.latePart G ex.reach₁ alikeA S.distinct R.second R.last R.late
    fun calm t owes => absurd (pendClean ex.clean S.reach owes) (stillCalm S.reach (S.calm calm) t)
  have pathV := latePath A.late
  have step₁ := ex.takes.step
  have originA := ex.origin
  rw [source] at step₁ originA
  obtain ⟨r, _, mv⟩ := moves ex.reach₁ step₁ no
  have lookA := mv.before
  have earlyS : ¬ ReorderTree.Late u src.concerns := by
    intro late
    have under := (MemberBeside.ownerOf ex.reach₁ lookA).under
    rw [originA] at under
    exact earlyY (late_above late under)
  have future : ∀ v' : Machine P, Bare u₀ v' → v'.originOf src.concerns = y.origin → ∀ a z, Sib u a z →
      z <+: v'.originOf src.concerns → Open v' a → ¬ Open u a → False := by
    intro v' like origin a z sib pre op done
    obtain ⟨j, hj, sub⟩ := S.opens a (open_of_bare like.symm op) done
    rw [origin] at pre
    exact earlyY (G.tree.lateAfter sib sub pre (R.late j hj))
  have serialA : SerialReaches c env.unordered u₀ a := cleanSerial ex.clean fun v' s p own next path => by
    have own : s = src.concerns := by
      rw [← source]
      exact own
    subst own
    obtain ⟨_, look, _⟩ := pend_of_cleans next
    have like := (cleaned hp p S.reach live₀).2.2
    exact serialAt A.like (reaches_append S.reach p.reaches) (reaches_append path pathV) look earlyS
      (future v' like (by rw [← like.origin, ex.same.origin, originA]))
  have serial : SerialReaches c env.unordered (Machine.start c) a := S.serial.trans serialA
  have serial₁ : SerialReaches c env.unordered (Machine.start c) m₁ := serial.trans
    (.step a m₁ m₁ src (serialAt A.like ex.reach₁ pathV lookA earlyS (future a ex.same originA)) step₁ (.refl _))
  -- It is taken after the late steps, from `v`.
  have owes : r.pending = [] := by
    rcases endsOnlyByItsSource C P c env.unordered a m₁ src step₁ liveA (by rw [end₁]; exact ended) with
      bad | ⟨s, _, _, eq, ⟨st, _, _, _, look, pending, _⟩, _⟩
    · exact absurd bad no
    · have id : src.concerns = s := by rw [eq]; rfl
      rw [id, look] at lookA
      cases lookA
      exact pending
  have lookV := late_kept A.like A.late ex.reach₁ (.refl _) earlyS lookA
  have ownV : v.cleansNext y.label.source.concerns = false := by
    rw [sourceY]
    simp [Machine.cleansNext, lookV, owes]
  obtain ⟨_, m₂, l₂, takes₂, label₂, alike₂⟩ :=
    expandHere G.cleanup hp A.reach A.distinct A.alike (itemStep_some.mp stepN).2 ownV
  have source₂ : l₂.source = src := label₂.1.1.trans sourceY
  have step₂ := takes₂.step
  rw [source₂] at step₂
  have reach₂ := A.reach.tail step₂
  have events₂ : l₂.events = stepEvents v m₂ := congrArg (fun z : DrainedLabel => z.events) takes₂.label
  have back : Machine.AlikeButCleanup m₂.drain m.drain := alike₂.trans (alikeF.symm.trans alikeD.symm)
  have like : Bare m₂ m :=
    (bare_reached hp reach₂).trans ((bare_of_alike back).trans (bare_reached hp reachM).symm)
  have liveV : v.ended = none := A.like.ended.symm.trans G.live
  obtain ⟨late, eq, _⟩ := lateEvents A.late ex.reach₁ liveV
  -- The ordered effects of the three executions.
  have some₁ : m₁.ended.isSome = true := by
    cases h : m₁.ended with
    | none => exact absurd (end₁.symm.trans h) ended
    | some _ => rfl
  have tail : ∀ x, effects x [y] = orderedIn x (stepEvents u m) := by
    intro x
    simp only [effects, List.flatMap_cons, List.flatMap_nil, List.append_nil, labelY]
    rfl
  have relU : ∀ {x}, Relevant m x → Relevant u x := fun rel => rel.back G.reach (.step _ _ _ _ step (.refl _))
  have isA : ∀ x, Relevant m x → orderedIn x a.trace.toList = effects x sl := by
    intro x rel
    rw [cleanupQuiet hp ex.clean S.reach live₀ (((relU rel).bare A.like).back ex.reach₁ pathV)]
    exact S.follows x (relU rel)
  have same₁ : ∀ x, orderedIn x (stepEvents a m₁) = effects x [y] := by
    intro x
    rw [← ex.events, ex.label.1.2.1.ordered x]
    simp only [effects, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have same₂ : ∀ x, orderedIn x (stepEvents v m₂) = effects x [y] := by
    intro x
    rw [← events₂, label₂.1.2.1.ordered x]
    simp only [effects, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have swaps₂ : Swaps (fun i j : Item => i.label.MayExchange j.label ∧ Exchangeable m i.origin j.origin)
      (w ++ [y]) ((sl ++ tl) ++ [y]) := (R.swaps.append [y]).mono fun _ _ h => ⟨h.1, up _ _ h.2⟩
  have swaps₁ : Swaps (fun i j : Item => Exchangeable m i.origin j.origin) (w ++ [y]) (sl ++ ([y] ++ tl)) := by
    refine (swaps₂.mono fun _ _ h => h.2).trans ?_
    have move := Swaps.blocks (ok := fun i j : Item => Exchangeable m i.origin j.origin) tl [y] sl []
      fun i hi j hj => by
        rw [List.mem_singleton.mp hj]
        exact up _ _ (apart i hi)
    simpa using move
  have within : Reaches c (reordered env m m₁ late) (Machine.start c) a := by
    unfold reordered
    rw [trace_step ex.reach₁ step₁, List.append_assoc, StepOrders.readBack_append]
    exact (serialBack G.quiet serial (.refl _) _).reaches
  have last₁ : stepAt c (reordered env m m₁ late) a src = some m₁ := by
    unfold reordered
    rw [StepOrders.readBack_append]
    exact StepOrders.stepAt_readBack G.quiet (ReorderItems.counted ex.reach₁) step₁ _
  have alikeEvents : EventsAlike (stepEvents v m₂) (stepEvents a m₁) := by
    have alike := label₂.1.2.1.trans ex.label.1.2.1.symm
    rw [events₂, ex.events] at alike
    exact alike
  have aside : LateAside c (reordered env m m₁ late) m m₁ m₂ :=
    .inr ⟨a, v, src, within, lateUp lateUp' A.late, last₁, step₂, some₁, like.ended.trans end₁.symm, alikeEvents⟩
  refine ⟨reordered env m m₁ late, m₁, m₂, rearrangedOf (w := w ++ [y]) (w₁ := sl ++ ([y] ++ tl))
    (w₂ := (sl ++ tl) ++ [y]) hp G.quiet (reach.tail stepE) going cover reach₂ like ?_ ?_ ?_ ?_ swaps₁ swaps₂ serial₁
    aside ?_,
    fun _ _ s _ => endedTakesNoStep C P c _ m₁ s some₁⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact R.fits i hi
    · have fit := fit_of G.reach step no
      rw [List.mem_singleton.mp hi]
      refine ⟨?_, ?_⟩
      · rw [labelY, originY]
        exact fit.origin
      · rw [labelY]
        exact fit.hosts
  · intro x rel
    rw [trace_step G.reach step, orderedIn_append, R.follows x (relU rel), ← tail x]
    exact List.flatMap_append.symm
  · intro x rel
    have after := A.follows x (relU rel)
    rw [eq, orderedIn_append] at after
    rw [trace_step ex.reach₁ step₁, orderedIn_append, orderedIn_append, isA x rel, same₁ x,
      List.append_cancel_left after]
    simp only [effects, List.flatMap_append, List.append_assoc]
  · intro x rel
    rw [trace_step A.reach step₂, orderedIn_append, A.follows x (relU rel), isA x rel, same₂ x]
    simp only [effects, List.flatMap_append]
  · intro calm
    have calmV := A.calm fun st h => calm st (by rw [strands]; exact h)
    have strands₂ := (Invariants.endKeeps step₂ liveV (by rw [like.ended]; exact ended)).1
    have calm₂ : m₂.OwesNothing := fun st h => calmV st (by rw [← strands₂]; exact h)
    rw [drain_of_owesNothing calm₂, drain_of_owesNothing calm] at back
    exact matchesOf (distinct_of_reaches reach₂) (distinct_of_reaches reachM) back calm₂ calm

theorem lastStep (reach : Reaches c env (Machine.start c) m) : m.ended ≠ none →
    ∃ u src, Reaches c env (Machine.start c) u ∧ stepAt c env u src = some m := by
  refine reaches_invariant (fun m : Machine P => m.ended ≠ none →
    ∃ u src, Reaches c env (Machine.start c) u ∧ stepAt c env u src = some m) ?_ ?_ reach
  · exact fun ended => absurd rfl ended
  · exact fun u _ src reach _ step _ => ⟨u, src, reach, step⟩

end Reorder

/-- An overlapped execution is rearranged into a serial one followed by late
steps. -/
theorem takenReordersToSerial_of (cleanup : CleanupTransfers) (apart : MemberStepsApart)
    (spare : MemberStepsSpare) (hRace : ChapterTwelveRaceFree) : TakenReordersToSerial := by
  intro C P Q _ c env J T m h
  have hp := cleanupPremises_of hRace h.facts h.handles
  have quiet : NoExhaustion env := by
    obtain ⟨⟨_, _, facts⟩, _⟩ := h.facts env (Machine.start c) (.refl env) (.refl _)
    exact facts.inexhaustible
  have given : ∀ b : Machine P, Reaches c env (Machine.start c) b → b.ended = none →
      ReorderPairs.Given c env J T b := fun b reach live =>
    ⟨cleanup, apart, spare, h.facts, h.handles, hp, quiet, reaches_unordered reach, live⟩
  by_cases live : m.ended = none
  · exact Reorder.running (given m h.reached live) h.reached h.covered h.notTerminated
  · obtain ⟨u, src, reach, step⟩ := Reorder.lastStep h.reached live
    exact Reorder.stopped (given u reach (live_of_step step)) reach step live h.covered h.notTerminated

end Kernel
