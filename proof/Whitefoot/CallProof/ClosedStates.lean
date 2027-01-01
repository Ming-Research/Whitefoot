module

public import Whitefoot.CallProof.Launches
public import Whitefoot.ViewsProof.Typed
public import Whitefoot.WaitingForm
public import Whitefoot.CallProof.Climb

/-!
# What a taken member calls opens no state [SHARE-2, WAIT-1, PAR-1]

A function with a state open waits, and so does one that calls a function that
waits [WAIT-1]. A run whose permission was taken has no member that may wait
[PAR-1], so the function a member calls does not (`callee_waits_not`), nor does
any function run below it: a call from a function that does not wait is to
another such, and a run launched there stays in its function. None of them has a
state open (`calleesOpenNoState`).
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

variable {T K C P Q : Type}

/-- A member of a permitted run of two statements or more does not wait. -/
theorem run_calm {J : Judges Q} {xs : List (Member Q)} {i : Nat} (permits : (SiteView.run xs).permits J = true)
    (two : 2 ≤ xs.length) (hi : i < xs.length) : ((SiteView.run xs).member i).mayWait = false := by
  have free := (SiteView.run xs).unbarred J (n := xs.length) (by simp [SiteView.fitsLaunch]; omega) permits hi
  cases waits : ((SiteView.run xs).member i).mayWait with
  | false => rfl
  | true => simp [Member.barred, waits] at free

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {n : Nat} {J : Judges Q} {R : RunReading P Q T}

/-- The function a member of a taken run calls does not wait. -/
theorem member_calls_calm (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn) (run : RunTo c env ms n)
    (launched : ∀ j st g members cells next, j < n → AtSite c (ms j) st g members cells next →
      env.overlap g.origin ((ms j).counts g.origin).sites = true →
      stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) → (R.views g.point).permits J = true)
    (reads : RunsRead c env prog r J R ms n) {j t : Nat} {s₀ s : StrandId} {st₀ st : Strand P} {g fr : Frame P}
    {y : StrandId} {key : MemberKey} {act : ActId} {fn : String} {i : Nat} {f callee : Fn T K} {b : BodyView T}
    {site : CallSite} (begins : MemberBegins c env ms n j s₀ st₀ g y key) (lt : t < n)
    (begins' : BeginsAt c env (ms t) s st fr (ms (t + 1)) act) (own : fr.act = (y, 0))
    (at_ : AtNode prog r fr.point fn i f b) (node : (b.node i).callSite? = some site)
    (found : prog.fn? site.callee = some callee) : callee.boundary.waits = false := by
  cases waits : callee.boundary.waits with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨⟨xs, view, two⟩, may⟩ :=
      reads.waits j t s₀ s st₀ st g fr y key act fn i f callee b site begins lt begins' own at_ node found waits
    obtain ⟨j', st', g', members, cells, next, launch⟩ :=
      member_launched (run.before begins.lt) begins.listed begins.taken
    have upto : j' < n := Nat.lt_of_lt_of_le launch.begins.lt begins.lt
    obtain ⟨rfl, _, rfl⟩ := begins_once run launch.begins.begins upto begins.begins begins.lt
    have running := launch.begins.begins.running
    obtain ⟨_, _, look, _, _, rest, frames⟩ := id running
    obtain ⟨gn, there, _⟩ := (laid.frames_known self run j' (Nat.le_of_lt upto) st'
      (List.mem_of_find?_eq_some look)).1 g' (by rw [frames]; exact List.mem_cons_self)
    obtain ⟨_, _, _, _, store, evs, ran⟩ := id launch.site
    obtain ⟨k, gf, gb, at₀, _⟩ := laid.overlaps there ⟨_, _, _, _, ran⟩
      (List.mem_map.mpr ⟨members[key.index]'launch.index, List.getElem_mem launch.index, rfl⟩)
    obtain ⟨⟨xs', view', length⟩, _⟩ :=
      reads.viewed j' upto st'.id st' g' members cells next gn k gf gb running launch.site launch.choice at₀
    obtain rfl : xs = xs' := SiteView.run.inj (view.symm.trans view')
    have permits := launched j' st' g' members cells next upto launch.site launch.choice launch.begins.begins.step
    rw [view] at permits may
    rw [run_calm permits two (by rw [length]; exact launch.index)] at may
    cases may

/-- Every function that the run identifies as the function of `a` is
declared not to wait. -/
def DoesNotWait (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n : Nat)
    (a : ActId) : Prop :=
  ∀ {t : Nat} {fn : String} {f : Fn T K}, t ≤ n → Began prog r c env ms t a fn → prog.fn? fn = some f →
    f.boundary.waits = false

/-- A call propagates the declaration by WAIT-1, a direct tail transfer
and a newly launched member keep the same function. -/
private theorem calm_step (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn) (run : RunTo c env ms n)
    {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {next : ActId}
    (begins' : BeginsAt c env (ms j) s st g (ms (j + 1)) next) (lt : j < n)
    (prior : DoesNotWait prog r c env ms n g.act) : DoesNotWait prog r c env ms n next := by
  intro t fn f le began found
  rcases began.how with first | ⟨_, _, st₁, _, gn, k, gf, gb, site, begins₁, at₀, reached, node, lt', rfl⟩ |
      ⟨_, _, st₁, _, k, gf, gb, begins₁, at₀, reached, node, lt'⟩
  · exact absurd first (begun_not_first run begins' lt)
  · obtain ⟨rfl, rfl, rfl⟩ := begins_once run begins' lt begins₁ (Nat.lt_of_lt_of_le lt' le)
    have calm := prior (Nat.le_of_lt lt)
      (laid.began self (run.before (Nat.le_of_lt lt)) begins₁.running at₀.site).1 at₀.fn
    have ok := (laid.node at₀.fn at₀.body reached).2
    cases form : gb.node k with
    | call site' x =>
      rw [form] at ok node
      obtain rfl : site' = site := Option.some.inj node
      cases waits : f.boundary.waits with
      | false => rfl
      | true => exact absurd (call_waits ok found waits) (by rw [calm]; exact Bool.false_ne_true)
    | tail site' facts =>
      have direct : facts.directSelf = true := by
        rw [form] at ok
        cases d : facts.directSelf with
        | true => rfl
        | false =>
          exfalso
          simp [nodeCheck, fn10Check, d] at ok
      have eq := self gn gf gb k site' facts at₀.fn at₀.body form direct
      rw [form] at node
      obtain rfl : site' = site := Option.some.inj node
      rw [eq, at₀.fn] at found
      obtain rfl := Option.some.inj found
      exact calm
    | _ =>
      rw [form] at node
      cases node
  · obtain ⟨rfl, rfl, rfl⟩ := begins_once run begins' lt begins₁ (Nat.lt_of_lt_of_le lt' le)
    exact prior (Nat.le_of_lt lt)
      (laid.began self (run.before (Nat.le_of_lt lt)) begins₁.running at₀.site).1 found

/-- No descendant of a nonwaiting activation waits. -/
theorem calm_below (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn) (run : RunTo c env ms n)
    {A a : ActId} (h : BegunFrom c env ms n A a) (initial : DoesNotWait prog r c env ms n A) :
    DoesNotWait prog r c env ms n a := by
  induction h with
  | self => exact initial
  | step _ begins lt ih => exact calm_step laid self run begins lt ih

/-- No activation begun below a member of a taken run is of a function that
waits. -/
theorem callee_waits_not (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn) (run : RunTo c env ms n)
    (launched : ∀ j st g members cells next, j < n → AtSite c (ms j) st g members cells next →
      env.overlap g.origin ((ms j).counts g.origin).sites = true →
      stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) → (R.views g.point).permits J = true)
    (reads : RunsRead c env prog r J R ms n) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {y : StrandId} {key : MemberKey} (begins : MemberBegins c env ms n j s₀ st₀ g₀ y key) {a : ActId}
    (h : BegunFrom c env ms n (y, 0) a) : a ≠ (y, 0) → ∀ {t : Nat} {fn : String} {f : Fn T K}, t ≤ n →
      Began prog r c env ms t a fn → prog.fn? fn = some f → f.boundary.waits = false := by
  induction h with
  | self => exact fun no => absurd rfl no
  | @step j' s' st' g next before begins' lt ih =>
    intro _ t fn f le began found
    by_cases own : g.act = (y, 0)
    · rcases began.how with first | ⟨_, _, st₁, _, gn, k, gf, gb, site, begins₁, at₀, reached, node, lt', rfl⟩ |
          ⟨_, _, st₁, _, k, gf, gb, begins₁, at₀, reached, node, lt'⟩
      · exact absurd first (begun_not_first run begins' lt)
      · obtain ⟨rfl, rfl, rfl⟩ := begins_once run begins' lt begins₁ (Nat.lt_of_lt_of_le lt' le)
        exact member_calls_calm laid self run launched reads begins lt begins₁ own at₀ node found
      · obtain ⟨rfl, rfl, rfl⟩ := begins_once run begins' lt begins₁ (Nat.lt_of_lt_of_le lt' le)
        exact (reads.calls j j' s₀ s' st₀ st₁ g₀ g y key next fn k gf gb begins lt begins₁ own at₀ node).elim
    · exact calm_step laid self run begins' lt (ih own) le began found

/-- No activation begun below a member of a taken run runs a node at which its
function has a state open. -/
theorem calleesOpenNoState (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn) (run : RunTo c env ms n)
    (launched : ∀ j st g members cells next, j < n → AtSite c (ms j) st g members cells next →
      env.overlap g.origin ((ms j).counts g.origin).sites = true →
      stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) → (R.views g.point).permits J = true)
    (reads : RunsRead c env prog r J R ms n) : CalleesOpenNoStateAt c env r ms n := by
  intro j t s₀ s st₀ st g fr y key fn i a begins le running from_ no site
  obtain ⟨began, f, b, at_, reached⟩ := laid.began self (run.before le) running site
  have calm := callee_waits_not laid self run launched reads begins from_ no le began at_.fn
  cases opened : (r.states fn i).openedNames.contains a with
  | false => rfl
  | true =>
    rw [reads.opens fn i f b a at_.fn at_.body reached opened] at calm
    cases calm

end

/-- Where the two views of a program agree, a function with a state open at a
node of chapter 7's body waits, if the assignment that chapter 7's bodies fit
[WAIT-1] is what the boundaries declare. -/
theorem opensWait_of_views [DecidableEq T] [TypeSys T] [ContractReads K] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}
    (va : ViewsAgree tc pr bodies prog states vm) {waits : Nat → Bool} (formed : WaitsFormed waits bodies)
    (declared : ∀ k f, prog.fn? (vm.name k) = some f → waits k = f.boundary.waits) {k j : Nat} {b : Body T}
    {f : Fn T K} {a : String} (hb : bodies[k]? = some b) (hj : j < b.nodes.length)
    (hf : prog.fn? (vm.name k) = some f)
    (opened : (states (vm.name k) (vm.node k j)).openedNames.contains a = true) : f.boundary.waits = true := by
  have views := va.program
  have views := (Bool.and_eq_true_iff.mp views).1
  simp only [Bool.and_eq_true] at views
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨functions, _⟩, numbered⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := views
  obtain ⟨g, v, hg, hv, _⟩ := ViewsProof.view_exists functions numbered hb (List.getElem?_eq_getElem hj)
  obtain rfl := Option.some.inj (hg.symm.trans hf)
  have num := ViewsProof.functionsAll_at numbered hb hg
  try dsimp only at num
  rw [hv] at num
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp num).2 j (List.mem_range.mpr hj)
  rw [of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp here).2).1] at opened
  obtain ⟨node, hn, bound⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp opened)
  obtain ⟨ev, he, eq⟩ := List.mem_flatMap.mp bound
  rw [← declared k g hg]
  refine formed.begin_waits hb hn he ?_
  cases ev <;> first
    | rfl
    | simp [Ev.begun] at eq

end CallProof
end Kernel
