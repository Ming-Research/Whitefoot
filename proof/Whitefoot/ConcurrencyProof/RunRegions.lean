module

public import Whitefoot.ConcurrencyProof.AtomicInside
public import Whitefoot.ConcurrencyProof.SourceJoins

/-!
# No activation stands inside a run it launches

Where control comes to the first statement of a run, the run is launched: each
statement is a member's from then on, and the activation goes on past the last
one. So an activation is never inside a statement of a run, but inside the one
it is a member of (`Outside`, `Stay`). Every point an execution of an accepted
source's code reaches is so (`rowsStay`).

Two sites of a code can cover one statement. The one that starts first is
launched, and control goes on past it, so what is said is of the runs that no
such earlier run reaches into (`Lead`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.RunRegions

open DescribeProof.Formed OwedJoins RunChains SourceJoins RowReasons

/-! ## The runs of a code -/

/-- The run a launch finds at a position. -/
def runAt (ss : List SourceSite) (fn : String) (p : SPos) : Option SourceSite :=
  ss.find? fun s => s.fn == fn && s.first == p && s.form == .run

/-- A run is launched at index `n` of the block at `b`. -/
structure Run (ss : List SourceSite) (fn : String) (body : List Tree) (b : SPos) (n : Nat) (s : SourceSite) : Prop where
  found : runAt ss fn (b ++ [n]) = some s
  runs : Runnable body (b ++ [n])

/-- No run that leads itself reaches past index `n` from before it. -/
def Lead (size : Nat → Nat → Prop) (n : Nat) : Prop :=
  ∀ m, m < n → Lead size m → ∀ k, size m k → m + k ≤ n
termination_by n

theorem lead_iff {size : Nat → Nat → Prop} {n : Nat} :
    Lead size n ↔ ∀ m, m < n → Lead size m → ∀ k, size m k → m + k ≤ n := by
  constructor
  · intro h
    rw [Lead] at h
    exact h
  · intro h
    rw [Lead]
    exact h

/-- How many statements the run launched at an index has. -/
def Size (ss : List SourceSite) (fn : String) (body : List Tree) (b : SPos) (n k : Nat) : Prop :=
  ∃ s, Run ss fn body b n s ∧ s.count = k

/-- A run that no other leads into. -/
structure Led (ss : List SourceSite) (fn : String) (body : List Tree) (b : SPos) (n : Nat) (s : SourceSite) : Prop
    extends Run ss fn body b n s where
  lead : Lead (Size ss fn body b) n

variable {ss : List SourceSite} {fn : String} {body : List Tree} {b : SPos} {n k : Nat} {s : SourceSite}

theorem runAt_mem {p : SPos} (h : runAt ss fn p = some s) :
    s ∈ ss ∧ s.fn = fn ∧ s.first = p ∧ s.form = .run := by
  have at_ := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  exact ⟨List.mem_of_find?_eq_some h, at_.1.1, at_.1.2, at_.2⟩

/-- Two such runs of a block have no statement in common. -/
theorem Led.same {n' k' : Nat} {s' : SourceSite} (h : Led ss fn body b n s) (h' : Led ss fn body b n' s')
    (lt : k < s.count) (lt' : k' < s'.count) (eq : n + k = n' + k') : n = n' ∧ s = s' := by
  rcases Nat.lt_trichotomy n n' with less | same | more
  · have := lead_iff.mp h'.lead n less h.lead s.count ⟨s, h.toRun, rfl⟩
    omega
  · subst same
    exact ⟨rfl, Option.some.inj (h.found.symm.trans h'.found)⟩
  · have := lead_iff.mp h.lead n' more h'.lead s'.count ⟨s', h'.toRun, rfl⟩
    omega

/-! ## Being outside each run -/

/-- Where an activation of the member whose region is `r`, or of none, stands in
a function: in a statement of a run only inside its own region, or at the run's
first point or its end. -/
structure Outside (ss : List SourceSite) (fn : String) (body : List Tree) (r : Option SPos) (q : SPos × Nat) :
    Prop where
  runs : ∀ b n s, Led ss fn body b n s → ∀ k, k < s.count → b ++ [n + k] <+: q.1 →
    (∃ g, r = some g ∧ b ++ [n + k] <+: g) ∨ (q.1 = b ++ [n + k] ∧ ((k = 0 ∧ q.2 = 0) ∨ (k + 1 = s.count ∧
      ((prodAt body (b ++ [n + k]) = some "expr_stmt" ∧ RunChains.Later q.2) ∨ q.2 = runLeavePhase))))
  fit : AtomicInside.Fit body q
  stands : ∀ s, runAt ss fn q.1 = some s → Runnable body q.1

variable {c : SiteCode} {f : SourceFn} {r : Option SPos}

theorem run_member (h : runAt ss fn (b ++ [n]) = some s) (k : Nat) : s.member k = b ++ [n + k] := by
  obtain ⟨_, _, first, _⟩ := runAt_mem h
  unfold SourceSite.member
  rw [first, List.dropLast_concat, List.getLast?_concat, Option.getD_some]

theorem run_mem (h : runAt ss fn (b ++ [n]) = some s) (lt : k < s.count) : b ++ [n + k] ∈ s.positions :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr lt, run_member h k⟩

theorem mem_run (h : runAt ss fn (b ++ [n]) = some s) {p : SPos} (mem : p ∈ s.positions) :
    ∃ k, k < s.count ∧ p = b ++ [n + k] := by
  obtain ⟨k, lt, eq⟩ := List.mem_map.mp mem
  exact ⟨k, List.mem_range.mp lt, eq.symm.trans (run_member h k)⟩

theorem run_in (h : runAt c.sites fn (b ++ [n]) = some s) (lt : k < s.count) : c.inRun fn (b ++ [n + k]) = true := by
  obtain ⟨hs, name, _, form⟩ := runAt_mem h
  rw [← name]
  exact inRun_of hs form (run_mem h lt)

/-- The statements of a run follow each other, and none starts a context. -/
theorem chain_of (formed : SitesFormed c) (found : c.base.source.fn? fn = some f)
    (run : Run c.sites fn f.body b n s) : RunChains.Chain f.body b n s.count := by
  have follow := sitesFollow_of_formed formed
  obtain ⟨hs, name, first, form⟩ := runAt_mem run.found
  have found' : c.base.source.fn? s.fn = some f := by rw [name]; exact found
  refine ⟨?_, run.runs, fun k lt t at_ => ?_, fun k lt => ?_⟩
  · obtain ⟨t, at_, _⟩ := run.runs
    have odd := stmtAt_length _ _ _ at_
    simp only [List.length_append, List.length_singleton] at odd
    omega
  · obtain ⟨t', at', none_⟩ := run_statement formed follow (run_in run.found lt) found
    rw [at_] at at'
    cases at'
    exact none_
  · have next := follow.next s hs form f found' k lt
    rw [run_member run.found, run_member run.found] at next
    exact next

/-- No statement of a run is atomic. -/
theorem run_plain (formed : SitesFormed c) (found : c.base.source.fn? fn = some f)
    (run : runAt c.sites fn (b ++ [n]) = some s) (lt : k < s.count) :
    prodAt f.body (b ++ [n + k]) ≠ some "atomic_stmt" := by
  obtain ⟨hs, name, _, form⟩ := runAt_mem run
  obtain ⟨f', found', quiet, _⟩ := formed s hs
  rw [name, found] at found'
  cases found'
  intro is
  unfold prodAt at is
  obtain ⟨t, at_, eq⟩ := Option.map_eq_some_iff.mp is
  refine (quiet (.statement s.first (b ++ [n + k])) ?_ (b ++ [n + k]) t (List.prefix_refl _) at_).2 eq
  unfold SourceSite.solo
  rw [form]
  exact List.mem_map.mpr ⟨_, run_mem run lt, rfl⟩

/-- A loop that is a site is a counted one. -/
theorem loop_prod (formed : SitesFormed c) {q : SPos} (loop : c.isLoop fn q = true)
    (found : c.base.source.fn? fn = some f) : prodAt f.body q = some "for_stmt" := by
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp loop
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
  obtain ⟨⟨name, form⟩, first⟩ := at_
  obtain ⟨f', found', _, sound⟩ := formed s hs
  rw [name, found] at found'
  cases found'
  have there : ∃ pi, posInfo f q = some pi ∧ pi.stmt.prod = "for_stmt" := by
    rw [← first]
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified =>
      simp only [kind] at sound
      obtain ⟨pi, info, prod, _⟩ := sound
      exact ⟨pi, info, prod⟩
  obtain ⟨pi, info, prod⟩ := there
  unfold posInfo at info
  obtain ⟨t, at', eq⟩ := Option.map_eq_some_iff.mp info
  subst eq
  have prod : t.stmt.prod = "for_stmt" := prod
  rw [prodAt, at', Option.map_some, prod]

theorem next_apart {i j : Nat} (h : b ++ [i + j] <+: b ++ [i + (j + 1)]) : False := by
  have eq := (List.append_inj' (h.eq_of_length (by simp only [List.length_append, List.length_singleton])) rfl).2
  have := (List.cons.inj eq).1
  omega

/-! ## What keeps an activation outside -/

namespace Outside

/-- Control that enters a run at a later statement comes from the statement
before it, where the activation is only as a member of a run, which then ends. -/
private theorem entered {q p : SPos × Nat} (H : Outside ss fn body r q) (L : Led ss fn body b n s) (lt : k < s.count)
    (free : q.2 = 0 → ∀ s, runAt ss fn q.1 = some s → r = some q.1) (within : ∀ g, r = some g → g <+: p.1)
    (enters : RunChains.Enters b n k q.1 p) : k = 0 ∧ p = (b ++ [n + k], 0) := by
  obtain ⟨at_, zero | ⟨j, eq, low⟩⟩ := enters
  · exact ⟨zero, at_⟩
  subst eq
  exfalso
  have there : p.1 = b ++ [n + (j + 1)] := by rw [at_]
  rcases H.runs b n s L j (by omega) low with ⟨g, region, inner⟩ | ⟨here, ⟨zero, phase⟩ | ⟨last, _⟩⟩
  · exact next_apart (inner.trans (by rw [← there]; exact within g region))
  · subst zero
    have region := free phase s (by rw [here]; exact L.found)
    have under := within _ region
    rw [here, there] at under
    exact next_apart under
  · omega

/-- A row of the source keeps an activation outside. -/
theorem step (formed : SitesFormed c) (found : c.base.source.fn? fn = some f) {begun : Prop} {q p : SPos × Nat}
    (goes : AtomicInside.Goes f.body begun q p)
    (sits : q.2 = 6 → ∃ t x, stmtAt f.body q.1 = some t ∧ spawnBinding? t = some x)
    (H : Outside c.sites fn f.body r q)
    (free : q.2 = 0 → ∀ s, runAt c.sites fn q.1 = some s → r = some q.1)
    (leave : q.2 = runLeavePhase → c.inRun fn q.1 = false)
    (within : ∀ g, r = some g → g <+: p.1) : Outside c.sites fn f.body r p := by
  refine ⟨fun b n s L k lt under => ?_, goes.fit, fun s run => ?_⟩
  · rcases goes.near sits b n s.count (chain_of formed found L.toRun) k lt under with ⟨keep, later⟩ | enters
    · rcases H.runs b n s L k lt keep with inner | ⟨here, ⟨zero, phase⟩ | ⟨last, ⟨expr, phase⟩ | phase⟩⟩
      · exact .inl inner
      · subst zero
        exact .inl ⟨q.1, free phase s (by rw [here]; exact L.found), keep⟩
      · rcases later here.symm phase with ⟨same, phase⟩ | other
        · exact .inr ⟨same.trans here, .inr ⟨last, .inl ⟨expr, phase⟩⟩⟩
        · exact absurd (by rw [here]; exact expr) other
      · have run := run_in L.found lt
        rw [← here, leave phase] at run
        cases run
    · obtain ⟨zero, at_⟩ := entered H L lt free within enters
      exact .inr ⟨by rw [at_], .inl ⟨zero, by rw [at_]⟩⟩
  · rcases goes.stands with runs | same
    · exact runs
    · rw [same] at run ⊢
      exact H.stands s run

/-- An activation outside stays so at another phase of a statement that is
neither a call nor atomic. -/
theorem phase {p : SPos} {ph ph' : Nat} (H : Outside ss fn body r (p, ph)) (begun : ph ≠ 0) (leave : ph ≠ runLeavePhase)
    {kind : String} (is : prodAt body p = some kind) (call : kind ≠ "expr_stmt") (atomic : kind ≠ "atomic_stmt") :
    Outside ss fn body r (p, ph') := by
  refine ⟨fun b n s L k lt under => ?_, fun is' => ?_, H.stands⟩
  · rcases H.runs b n s L k lt under with inner | ⟨here, ⟨_, zero⟩ | ⟨_, ⟨expr, _⟩ | eq⟩⟩
    · exact .inl inner
    · exact absurd zero begun
    · have here : p = b ++ [n + k] := here
      rw [← here, is] at expr
      exact absurd (Option.some.inj expr) call
    · exact absurd eq leave
  · have is' : prodAt body p = some "atomic_stmt" := is'
    rw [is] at is'
    exact absurd (Option.some.inj is') atomic

/-- What follows a statement begun is outside as the statement is. -/
theorem past (formed : SitesFormed c) (found : c.base.source.fn? fn = some f) {p : SPos} {ph : Nat}
    (H : Outside c.sites fn f.body r (p, ph)) (begun : ph ≠ 0) {t : Tree} (at' : stmtAt f.body p = some t)
    {a : Arrival} (next : followingWith f.body p = some a) (within : ∀ g, r = some g → g <+: a.1.1) :
    Outside c.sites fn f.body r a.1 := by
  obtain ⟨whole, even⟩ := snoc_of_statement at'
  refine ⟨fun b n s L k lt under => ?_, AtomicInside.walk_fit _ _ _ _ _ even next, fun _ _ => walk_runs even next⟩
  rcases following_leaves at' next (chain_of formed found L.toRun) lt under with low | enters
  · rcases H.runs b n s L k lt (low.trans (List.dropLast_prefix p)) with inner | ⟨here, _⟩
    · exact .inl inner
    · have here : p = b ++ [n + k] := here
      have le := low.length_le
      have len := congrArg List.length whole
      simp only [List.length_append, List.length_singleton] at len
      rw [← here] at le
      omega
  · obtain ⟨zero, at_⟩ := entered H L lt (fun no => absurd no begun) within enters
    exact .inr ⟨by rw [at_], .inl ⟨zero, by rw [at_]⟩⟩

/-- A member stands outside each run at its own statement. -/
theorem region {p : SPos} {ph : Nat} (runs : Runnable body p) (plain : prodAt body p ≠ some "atomic_stmt") :
    Outside ss fn body (some p) (p, ph) :=
  ⟨fun _ _ _ _ _ _ under => .inl ⟨p, rfl, under⟩, fun is => absurd is plain, fun _ _ => runs⟩

/-- An iteration starts outside each run of the loop's body. -/
theorem iteration (formed : SitesFormed c) (found : c.base.source.fn? fn = some f) {l : SPos} {t : Tree}
    (at' : stmtAt f.body l = some t) {a : Arrival} (enter : enterWith f.body l 0 = some a)
    (within : l ++ [0] <+: a.1.1) : Outside c.sites fn f.body (some (l ++ [0])) a.1 := by
  have even : (l ++ [0]).length % 2 = 0 := AtomicInside.enter_even at'
  refine ⟨fun b n s L k lt under => ?_, AtomicInside.walk_fit _ _ _ _ _ even enter, fun _ _ => walk_runs even enter⟩
  rcases walk_enters (chain_of formed found L.toRun) lt even enter under with low | ⟨at_, enters⟩
  · exact .inl ⟨_, rfl, low⟩
  · have zero : k = 0 := by
      rcases enters with zero | ⟨_, zero⟩ | ⟨j, eq, before⟩
      · exact zero
      · omega
      · subst eq
        have there : a.1.1 = b ++ [n + (j + 1)] := by rw [at_]
        exact (next_apart (before.trans (by rw [← there]; exact within))).elim
    exact .inr ⟨by rw [at_], .inl ⟨zero, by rw [at_]⟩⟩

/-- An activation starts outside each run. -/
theorem start (formed : SitesFormed c) (found : c.base.source.fn? fn = some f) {p : SPos}
    (starts : AtomicInside.BodyStart f.body p) : Outside c.sites fn f.body none (p, 0) := by
  refine ⟨fun b n s L k lt under => ?_, fun _ => .inl rfl, fun s run => ?_⟩
  · have under : b ++ [n + k] <+: p := under
    rcases starts with ⟨rfl, _⟩ | ⟨ph, more, h⟩
    · have same := under.eq_of_length (Nat.le_antisymm under.length_le (by simp))
      have tail := (List.append_inj' (show b ++ [n + k] = [] ++ [0] from same) rfl).2
      have zero := (List.cons.inj tail).1
      exact .inr ⟨same.symm, .inl ⟨by omega, rfl⟩⟩
    · obtain ⟨zero, at_⟩ := entry_enters h (chain_of formed found L.toRun) lt under
      subst zero
      exact .inr ⟨congrArg Prod.fst at_, .inl ⟨rfl, rfl⟩⟩
  · rcases starts with ⟨rfl, none_⟩ | ⟨ph, more, h⟩
    · exfalso
      obtain ⟨hs, name, first, form⟩ := runAt_mem run
      obtain ⟨f', found', _, shape⟩ := formed s hs
      simp only [form] at shape
      have two := shape.1
      have next := (sitesFollow_of_formed formed).next s hs form f (by rw [name]; exact found) 0 (by omega)
      rw [run_member (b := []) (n := 0) run, run_member (b := []) (n := 0) run] at next
      obtain ⟨a, walk, at_⟩ := Option.map_eq_some_iff.mp next
      have block : blockAt f.body [] = some f.body := rfl
      obtain ⟨t, there, runs⟩ : Runnable f.body ([] ++ [0 + (0 + 1)]) := lands_runs rfl block walk at_
      rw [stmtAt_snoc [] f.body _ rfl, block, Option.bind_some] at there
      have mem := List.mem_of_getElem? there
      cases key : firstRunnable f.body 0 with
      | none => exact runs (none_found key t mem)
      | some j =>
        have none_ : resumeCore f.body (7 + 1) true [] 0 = none := none_
        rw [resumeCore] at none_
        simp only [block, List.drop_zero, key, ↓reduceIte] at none_
        split at none_ <;> cases none_
    · exact walk_runs (a := ((p, ph), more)) rfl h

/-- The activation that launched a run goes on from its last statement outside. -/
theorem last (formed : SitesFormed c) (found : c.base.source.fn? fn = some f) {ph ph' : Nat}
    (H : Outside c.sites fn f.body r (b ++ [n], ph)) (L : Led c.sites fn f.body b n s) (final : k + 1 = s.count)
    (kind : (prodAt f.body (b ++ [n + k]) = some "expr_stmt" ∧ RunChains.Later ph') ∨ ph' = runLeavePhase) :
    Outside c.sites fn f.body r (b ++ [n + k], ph') := by
  have C := chain_of formed found L.toRun
  refine ⟨fun b' n' s' L' k' lt under => ?_, fun is => absurd is (run_plain formed found L.found (by omega)),
    fun _ _ => C.runs (by omega)⟩
  rcases List.prefix_concat_iff.mp under with same | low
  · obtain ⟨rfl, tail⟩ := List.append_inj' same rfl
    have eq := (List.cons.inj tail).1
    obtain ⟨rfl, rfl⟩ := L'.same L lt (show k < s.count by omega) eq
    obtain rfl : k' = k := by omega
    exact .inr ⟨rfl, .inr ⟨final, kind⟩⟩
  · rcases H.runs b' n' s' L' k' lt (low.trans (List.prefix_append b [n])) with inner | ⟨here, _⟩
    · exact .inl inner
    · have here : b ++ [n] = b' ++ [n' + k'] := here
      have le := low.length_le
      rw [← here] at le
      simp only [List.length_append, List.length_singleton] at le
      omega

end Outside

/-! ## Every point of an execution -/

/-- What holds of each point an execution reaches: an activation is outside each
run but the member it is of. A loop's launch holds the range at its phase. -/
structure Stay (ss : List SourceSite) (src : Source) (pt : SourcePt) : Prop where
  outside : ∀ f, src.fn? pt.fn = some f → pt.callAct? = none → pt.phase ≠ memberReturnPhase →
    Outside ss pt.fn f.body (pt.inside.map (·.region)) (pt.pos, pt.phase)
  launch : ∀ range refs inside, pt.caller = some (.launch (some range) refs inside) → pt.phase = loopLaunchPhase

/-- A point of the source, or the launch of a counted loop outside any member. -/
def Bare (pt : SourcePt) : Prop :=
  pt.caller = none ∨ ∃ range refs, pt.caller = some (.launch (some range) refs none) ∧ pt.phase = loopLaunchPhase

variable {src : Source} {pt q : SourcePt} {act : ActId}

theorem same_name {x y : String} (hx : src.fn? x = some f) (hy : src.fn? y = some f) : x = y := by
  have hx : f.name = x := by simpa using List.find?_some hx
  have hy : f.name = y := by simpa using List.find?_some hy
  exact hx.symm.trans hy

theorem bare_stays (bare : Bare q)
    (out : ∀ f, src.fn? q.fn = some f → Outside ss q.fn f.body none (q.pos, q.phase)) : Stay ss src q := by
  have none_ : q.inside = none := by
    rcases bare with plain | ⟨_, _, role, _⟩
    · simp only [SourcePt.inside, plain]
    · simp only [SourcePt.inside, role]
  refine ⟨fun f found _ _ => ?_, fun range refs inside role => ?_⟩
  · rw [none_]
    exact out f found
  · rcases bare with plain | ⟨_, _, _, phase⟩
    · rw [plain] at role
      cases role
    · exact phase

theorem call_stays {a : ActId} (role : q.caller = some (.call a)) : Stay ss src q := by
  refine ⟨fun f _ called _ => ?_, fun range refs inside other => ?_⟩
  · unfold SourcePt.callAct? at called
    rw [role] at called
    cases called
  · rw [role] at other
    cases other

/-- Where a transfer of a member goes. -/
theorem next_stays {w : MemberAt} (near : src.fn? w.fn = some f) (found : src.fn? q.fn = some f) (bare : Bare q)
    (out : w.region <+: q.pos → Outside ss q.fn f.body (some w.region) (q.pos, q.phase)) : Stay ss src (w.next q) := by
  have name := same_name found near
  unfold MemberAt.next
  split
  · rename_i within
    have out := out (List.isPrefixOf_iff_prefix.mp within)
    rcases bare with plain | ⟨range, refs, role, phase⟩
    · simp only [plain]
      refine ⟨fun f' found' _ _ => ?_, fun _ _ _ no => nomatch no⟩
      cases near.symm.trans found'
      rw [name] at out
      exact out
    · simp only [role]
      refine ⟨fun f' found' _ _ => ?_, fun _ _ _ _ => phase⟩
      cases found.symm.trans found'
      exact out
  · exact ⟨fun _ _ _ ne => absurd rfl ne, fun _ _ _ no => nomatch no⟩

theorem back_stays {inside : Option MemberAt} (near : ∀ w, inside = some w → src.fn? w.fn = some f)
    (found : src.fn? q.fn = some f) (plain : q.caller = none)
    (out : (∀ g, inside.map (·.region) = some g → g <+: q.pos) →
      Outside ss q.fn f.body (inside.map (·.region)) (q.pos, q.phase)) : Stay ss src (backTo inside q) := by
  cases inside with
  | none =>
    refine bare_stays (.inl plain) fun f' found' => ?_
    cases found.symm.trans found'
    exact out fun _ no => nomatch no
  | some w =>
    refine next_stays (near w rfl) found (.inl plain) fun within => out fun g eq => ?_
    cases eq
    exact within

theorem entry_stays (formed : SitesFormed c) (plain : q.caller = none) (aside : AtomicInside.Aside c.base.source q) :
    Stay c.sites c.base.source q :=
  bare_stays (.inl plain) fun f found => by
    obtain ⟨_, _, zero, starts⟩ := aside f found
    rw [zero]
    exact Outside.start formed found starts

/-! ## The rows outside any member -/

/-- Where a row outside any member goes on, for an activation of the region `r`,
and what it begins. -/
def Sends (ss : List SourceSite) (src : Source) (r : Option SPos) (fn : String) (body : List Tree)
    (ctl : Control SourcePt) : Prop :=
  (∀ n ∈ ctl.continuations, n.fn = fn ∧ Bare n ∧
    ((∀ g, r = some g → g <+: n.pos) → Outside ss fn body r (n.pos, n.phase))) ∧
    ∀ e ∈ AtomicInside.entries ctl, Stay ss src e

theorem onto_entries {G : SourcePt → Prop} {ctl : Control SourcePt} (h : ctl.Onto G) :
    ∀ e ∈ AtomicInside.entries ctl, G e := by
  cases ctl <;> first
    | exact fun _ mem => absurd mem List.not_mem_nil
    | exact fun _ mem => by
        rw [List.mem_singleton.mp mem]
        exact h.1
    | exact fun _ mem => by
        rw [List.mem_singleton.mp mem]
        exact h
    | exact fun _ mem => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
        exact h.1 e he

theorem onto_of {G : SourcePt → Prop} {ctl : Control SourcePt} (goes : ∀ n ∈ ctl.continuations, G n)
    (begins : ∀ e ∈ AtomicInside.entries ctl, G e) : ctl.Onto G := by
  cases ctl <;> first
    | exact trivial
    | exact goes _ (List.mem_singleton.mpr rfl)
    | exact ⟨begins _ (List.mem_singleton.mpr rfl), goes _ (List.mem_singleton.mpr rfl)⟩
    | exact ⟨fun e he => begins _ (List.mem_map.mpr ⟨e, he, rfl⟩), goes _ (List.mem_singleton.mpr rfl)⟩
    | exact begins _ (List.mem_singleton.mpr rfl)

theorem onto_and {G G' : SourcePt → Prop} {ctl : Control SourcePt} (h : ctl.Onto G) (h' : ctl.Onto G') :
    ctl.Onto fun pt => G pt ∧ G' pt := by
  cases ctl <;> first
    | exact trivial
    | exact ⟨h, h'⟩
    | exact ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩
    | exact ⟨fun e he => ⟨h.1 e he, h'.1 e he⟩, h.2, h'.2⟩

/-- A row of a member goes on in it, and begins what the source's row does. -/
theorem control_lists {w : MemberAt} {ctl : Control SourcePt} (straight : ctl.Straight) :
    (w.control act ctl).continuations = ctl.continuations.map w.next ∧
      AtomicInside.entries (w.control act ctl) = AtomicInside.entries ctl := by
  cases ctl <;> first
    | exact ⟨rfl, rfl⟩
    | exact False.elim straight

variable {ty : SourceTyping}

theorem plain_sends (accepts : sourceRejections c.base.params c.base.source ty = []) (formed : SitesFormed c)
    (texts : ReaderTexts c.base.params c.base.source) (steady : Steady c.base.source pt)
    (found : c.base.source.fn? pt.fn = some f) (H : Outside c.sites pt.fn f.body r (pt.pos, pt.phase))
    (free : pt.phase = 0 → ∀ s, runAt c.sites pt.fn pt.pos = some s → r = some pt.pos) :
    RowFinishes (Sends c.sites c.base.source r pt.fn f.body) (c.plainRow pt act) := by
  have plain := steady.1
  have one : ∀ {n : SourcePt}, n.fn = pt.fn → Bare n →
      ((∀ g, r = some g → g <+: n.pos) → Outside c.sites pt.fn f.body r (n.pos, n.phase)) →
        Sends c.sites c.base.source r pt.fn f.body (.goto n) := by
    intro n name bare out
    refine ⟨fun n' mem => ?_, fun _ no => nomatch no⟩
    rw [List.mem_singleton.mp mem]
    exact ⟨name, bare, out⟩
  simp only [SiteCode.plainRow, found]
  split
  · rename_i loop
    obtain ⟨two, loop⟩ := Bool.and_eq_true_iff.mp loop
    have two : pt.phase = 2 := beq_iff_eq.mp two
    have is := loop_prod formed loop found
    have at_ : ∀ ph, Outside c.sites pt.fn f.body r (pt.pos, ph) := fun ph =>
      H.phase (by rw [two]; decide) (by rw [two]; decide) is (by decide) (by decide)
    unfold loopHeaderRow
    split
    · exact .outside _
    · refine .read _ _ fun _ => .read _ _ fun _ => ?_
      split
      · split
        · refine readRefs_finishes _ (fun _ => .finish _ ?_) _ _
          refine one ?_ ?_ fun _ => at_ _
          · rfl
          · exact .inr ⟨_, _, rfl, rfl⟩
        · exact .finish _ (one rfl (.inl plain) fun _ => at_ _)
      · exact .outside _
  · split
    · rename_i loop
      obtain ⟨phase, loop⟩ := Bool.and_eq_true_iff.mp loop
      have phase : pt.phase = loopLaunchPhase := beq_iff_eq.mp phase
      have is := loop_prod formed loop found
      unfold loopEndRow
      split
      · exact .outside _
      · refine .read _ _ fun _ => ?_
        split
        · exact .write _ _ _ (.finish _ (one rfl (.inl plain) fun _ =>
            H.phase (by rw [phase]; decide) (by rw [phase]; decide) is (by decide) (by decide)))
        · exact .outside _
    · split
      · rename_i leave
        obtain ⟨phase, run⟩ := Bool.and_eq_true_iff.mp leave
        have phase : pt.phase = runLeavePhase := beq_iff_eq.mp phase
        obtain ⟨t, at', _⟩ := run_statement formed (sitesFollow_of_formed formed) run found
        have name : f.name = pt.fn := by simpa using List.find?_some found
        unfold edge
        cases next : followingWith f.body pt.pos with
        | none => exact .outside _
        | some a =>
          obtain ⟨⟨to, ph⟩, passed⟩ := a
          simp only [Option.map_some, DescribeProof.Formed.stays at' (.inl next)]
          have good : f.name = pt.fn ∧ Bare { fn := f.name, pos := to, phase := ph } ∧
              ((∀ g, r = some g → g <+: to) → Outside c.sites pt.fn f.body r (to, ph)) :=
            ⟨name, .inl rfl, fun within => H.past formed found (by rw [phase]; decide) at' next within⟩
          split
          · exact .finish _ (one good.1 good.2.1 good.2.2)
          · refine .finish _ ⟨fun n' mem => ?_, fun _ no => nomatch no⟩
            rw [List.mem_singleton.mp mem]
            exact good
      · rename_i header after leave
        have row : RowFinishes (fun ctl => AtomicInside.Follows c.base.source f pt ctl ∧
            Kernel.Onward c.base.source pt act ctl) (sourceRowOf c.base.params c.base.source posInfo pt act) :=
          finishes_and (AtomicInside.sourceRow_follows texts found plain H.fit)
            (OwedRows.sourceRow_onward accepts texts steady)
        refine row.mono fun ctl h => ⟨fun n mem => ?_, fun e mem => ?_⟩
        · obtain ⟨name, bare, goes⟩ := h.1.1 n mem
          refine ⟨name, .inl bare, fun within => ?_⟩
          refine Outside.step formed found goes (fun six => ?_) H free (fun phase => ?_) within
          · obtain ⟨t, x, at', starts⟩ := (steady.2.2 f found).joins (.inr six)
            exact ⟨t, x, at', starts⟩
          · have phase : pt.phase = runLeavePhase := phase
            cases run : c.inRun pt.fn pt.pos with
            | false => rfl
            | true => exact absurd (by simp [phase, run]) leave
        · exact entry_stays formed (onto_entries h.2.2 e mem).1 (h.1.2 e mem)

/-! ## Where a run is launched -/

/-- The site launched at a point is the run found at its position. -/
theorem runAt_of_site (site : c.siteAt pt = some s) (form : s.form = .run) :
    runAt c.sites pt.fn pt.pos = some s := by
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  obtain ⟨⟨_, first⟩, tag⟩ := at_
  rw [form, first] at tag
  suffices goal : runAt c.sites pt.fn pt.pos = c.siteAt pt by rw [goal, site]
  clear site
  unfold runAt SiteCode.siteAt
  refine congrArg (List.find? · c.sites) (funext fun x => ?_)
  cases same : (x.fn == pt.fn && x.first == pt.pos) with
  | false => simp only [Bool.false_and]
  | true =>
    have here : x.first = pt.pos := beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2
    simp only [Bool.true_and, here]
    cases kind : x.form <;> cases role : pt.caller with
    | none => simp_all
    | some who =>
      cases who with
      | call => simp_all
      | member => simp_all
      | launch range =>
        cases range <;> simp_all

/-- A run found at the first point of a statement is launched there, but by the
member the statement is. -/
theorem site_of_run (run : runAt c.sites pt.fn pt.pos = some s) (zero : pt.phase = 0)
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ w.region ≠ pt.pos) :
    (c.siteAt pt).isSome = true := by
  obtain ⟨hs, name, first, form⟩ := runAt_mem run
  unfold SiteCode.siteAt
  rw [List.find?_isSome]
  refine ⟨s, hs, ?_⟩
  rcases role with role | ⟨w, role, ne⟩
  · simp [name, first, form, role, zero]
  · simp [name, first, form, role, zero, ne]

theorem site_uncalled (site : c.siteAt pt = some s) : pt.callAct? = none := by
  have at_ := List.find?_some site
  unfold SourcePt.callAct?
  cases role : pt.caller with
  | none => rfl
  | some who =>
    cases who with
    | call a => cases form : s.form <;> simp [form, role] at at_
    | _ => rfl

/-- The run an activation launches is one no other leads into. -/
theorem launched (stay : Stay c.sites c.base.source pt) (good : c.Good pt) (site : c.siteAt pt = some s)
    (form : s.form = .run) (found : c.base.source.fn? pt.fn = some f) :
    ∃ b n, pt.pos = b ++ [n] ∧ Led c.sites pt.fn f.body b n s ∧
      Outside c.sites pt.fn f.body (pt.inside.map (·.region)) (b ++ [n], 0) := by
  have zero := SiteCode.siteAt_run site form
  have H := stay.outside f found (site_uncalled site) (by rw [zero]; decide)
  rw [zero] at H
  have run := runAt_of_site site form
  have runs := H.stands s run
  obtain ⟨b, n, whole⟩ : ∃ b n, pt.pos = b ++ [n] := by
    obtain ⟨_, at', _⟩ := runs
    exact ⟨_, _, (snoc_of_statement at').1⟩
  rw [whole] at run runs H
  refine ⟨b, n, whole, ⟨⟨run, runs⟩, lead_iff.mpr fun m less lead k size => ?_⟩, H⟩
  obtain ⟨s', run', rfl⟩ := size
  refine Nat.le_of_not_lt fun over => ?_
  have at_ : b ++ [n] = b ++ [m + (n - m)] := by
    rw [show m + (n - m) = n by omega]
  rcases H.runs b m s' ⟨run', lead⟩ (n - m) (by omega) ⟨[], by rw [List.append_nil]; exact at_.symm⟩ with
    ⟨g, region, inner⟩ | ⟨_, ⟨first, _⟩ | ⟨_, ⟨_, later⟩ | leave⟩⟩
  · obtain ⟨w, inside, rfl⟩ := Option.map_eq_some_iff.mp region
    have under := ((launching site good).inside w inside).2.2
    refine run_strict site good form w inside (under.eq_of_length (Nat.le_antisymm under.length_le ?_))
    have long := inner.length_le
    rw [← at_, ← whole] at long
    exact long
  · omega
  · exact later.1 rfl
  · exact absurd (show 0 = runLeavePhase from leave) (by decide)

/-! ## The rows of a site -/

theorem run_stays (formed : SitesFormed c) (stay : Stay c.sites c.base.source pt) (good : c.Good pt)
    (site : c.siteAt pt = some s) (form : s.form = .run) :
    RowFinishes (fun ctl => ctl.Onto (Stay c.sites c.base.source))
      (siteRow c.base.params c.base.source s pt act) := by
  have L := launching site good
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  have name : s.fn = pt.fn := at_.1.1
  have found : c.base.source.fn? pt.fn = some f := by rw [← name]; exact fn
  obtain ⟨b, n, _, led, H⟩ := launched stay good site form found
  have C := chain_of formed found led.toRun
  simp only [form] at sound
  obtain ⟨ms, launch, each⟩ := mapM_ok_each (sound.2.2.1 pt.inside act pt.refs)
  have near : ∀ w, pt.inside = some w → c.base.source.fn? w.fn = some f := fun w here =>
    (L.inside w here).2.1.symm.trans found
  simp only [siteRow, fn, form, launch]
  split
  rotate_left
  · refine readRefs_finishes _ (fun _ => .finish _ ?_) _ _
    exact ⟨fun f' found' _ ten => stay.outside f' found' (site_uncalled site) ten, fun _ _ _ no => nomatch no⟩
  split
  · exact .outside _
  rename_i last target follows
  obtain ⟨p, final, eq⟩ := Option.bind_eq_some_iff.mp follows
  obtain ⟨a, next, eq⟩ := Option.map_eq_some_iff.mp eq
  cases eq
  refine .finish _ ⟨fun e he => ?_, ?_⟩
  · obtain ⟨p, hp, made⟩ := each e he
    obtain ⟨k, lt, rfl⟩ := mem_run led.found hp
    obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := siteMember_entry made
    · rw [entry]
      exact call_stays rfl
    · rw [entry]
      exact next_stays (f := f) fn fn (.inl rfl) fun _ =>
        Outside.region (C.runs lt) (run_plain formed found led.found lt)
  · obtain ⟨m, count⟩ : ∃ m, s.count = m + 1 := ⟨s.count - 1, by omega⟩
    have there : last = b ++ [n + m] := by
      unfold SourceSite.positions at final
      rw [count, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat] at final
      exact (Option.some.inj final).symm.trans (run_member led.found m)
    subst there
    obtain ⟨t, at', _⟩ := C.runs (show m < s.count by omega)
    refine back_stays near fn rfl fun within => ?_
    have within : ∀ g, pt.inside.map (·.region) = some g →
        g <+: (stmtContinuation posInfo f (b ++ [n + m]) target).1.1 := within
    show Outside c.sites s.fn f.body _ ((stmtContinuation posInfo f (b ++ [n + m]) target).1.1,
      if (stmtContinuation posInfo f (b ++ [n + m]) target).1 == (b ++ [n + m], 1) &&
          !((posInfo f (b ++ [n + m])).any fun pi => callStatement c.base.params c.base.source pi.stmt)
        then runLeavePhase else (stmtContinuation posInfo f (b ++ [n + m]) target).1.2)
    rw [name]
    by_cases stays_ : (stmtContinuation posInfo f (b ++ [n + m]) target).1 = (b ++ [n + m], 1)
    · rw [stays_]
      cases called : (posInfo f (b ++ [n + m])).any fun pi => callStatement c.base.params c.base.source pi.stmt with
      | false =>
        simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact H.last formed found led count.symm (.inr rfl)
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine H.last (ph' := 1) formed found led count.symm (.inl ⟨?_, by decide⟩)
        unfold posInfo at called
        rw [at', Option.map_some, Option.any_some] at called
        have prod := beq_iff_eq.mp (Bool.and_eq_true_iff.mp called).1
        rw [prodAt, at', Option.map_some]
        exact congrArg some prod
    · have same : (stmtContinuation posInfo f (b ++ [n + m]) target).1 = target.1 := by
        unfold stmtContinuation at stays_ ⊢
        split
        · rfl
        · rename_i leaves
          rw [ite_eq_right leaves] at stays_
          exact absurd rfl stays_
      rw [same] at stays_ within ⊢
      have off : (target.1 == (b ++ [n + m], 1)) = false := beq_eq_false_iff_ne.mpr stays_
      simp only [off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (H.last (ph' := runLeavePhase) formed found led count.symm (.inr rfl)).past formed found (by decide)
        at' next within

theorem loop_stays (formed : SitesFormed c) (stay : Stay c.sites c.base.source pt) (good : c.Good pt)
    (site : c.siteAt pt = some s) (form : s.form ≠ .run) :
    RowFinishes (fun ctl => ctl.Onto (Stay c.sites c.base.source))
      (siteRow c.base.params c.base.source s pt act) := by
  have L := launching site good
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  obtain ⟨f, fn, _, _⟩ := formed s hs
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  have name : s.fn = pt.fn := at_.1.1
  have first : s.first = pt.pos := at_.1.2
  have found : c.base.source.fn? pt.fn = some f := by rw [← name]; exact fn
  have near : ∀ w, pt.inside = some w → c.base.source.fn? w.fn = some f := fun w here =>
    (L.inside w here).2.1.symm.trans found
  have row : RowFinishes (fun ctl => ctl.Onto (Stay c.sites c.base.source))
      (match posInfo f s.first, enterWith f.body s.first 0, pt.caller with
        | some pi, some (first, _), some (.launch (some (lower, upper)) _ _) =>
          let w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))
          .finish (.overlap ((List.range (upper - lower).toNat).map fun (k : Nat) =>
              (w.next { fn := s.fn, pos := first.1, phase := first.2 },
                (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) :: (w.inputs ++ pt.refs)))
            (s.launchCells c.base.params c.base.source pt act)
            (backTo pt.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }))
        | _, _, _ => .outside whyNormalExit) := by
    split
    · rename_i pi arrives passed lower upper refs inside info enter role
      unfold posInfo at info
      obtain ⟨t, at', _⟩ := Option.map_eq_some_iff.mp info
      refine .finish _ ⟨fun e he => ?_, ?_⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact next_stays (f := f) fn fn (.inl rfl) fun within => by
          show Outside c.sites s.fn f.body (some (s.first ++ [0])) arrives
          rw [name]
          exact Outside.iteration (a := (arrives, passed)) formed found at' enter within
      · refine back_stays near fn rfl fun _ => ?_
        have phase := stay.launch _ _ _ role
        have H := stay.outside f found (site_uncalled site) (by rw [phase]; decide)
        rw [phase] at H
        show Outside c.sites s.fn f.body _ (s.first, loopLaunchPhase)
        rw [name, first]
        exact H
    · exact .outside _
  cases kind : s.form with
  | run => exact absurd kind form
  | loop | certified =>
    simp only [siteRow, fn, kind]
    exact row

/-! ## Every row -/

theorem memberCall_stays (formed : SitesFormed c) {caller : ActId} :
    RowFinishes (fun ctl => ctl.Onto (Stay c.sites c.base.source))
      (memberCallRow c.base.params c.base.source pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  · split
    · split
      · exact .outside _
      · split
        · rename_i callee
          obtain ⟨_, _, callee⟩ := Option.bind_eq_some_iff.mp callee
          refine OwedRows.callRow_ends_at fun e ps args r entry resumed => ?_
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
          exact ⟨entry_stays formed (OwedRows.entry_steady (src := c.base.source) entry).1
            (AtomicInside.entry_aside (OwedRows.callOf_fn callee) entry), call_stays rfl⟩
        · exact .outside _
    · exact .outside _

theorem rowAt_stays (accepts : sourceRejections c.base.params c.base.source ty = []) (formed : SitesFormed c)
    (texts : ReaderTexts c.base.params c.base.source) (good : c.Good pt) (stay : Stay c.sites c.base.source pt) :
    RowFinishes (fun ctl => ctl.Onto (Stay c.sites c.base.source)) (Code.rowAt c pt act) := by
  show RowFinishes _ (c.rowAt pt act)
  cases site : c.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site]
    by_cases form : s.form = .run
    · exact run_stays formed stay good site form
    · exact loop_stays formed stay good site form
  | none =>
    have whole := good
    unfold SiteCode.Good at good
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role]
      have steady := good_steady whole role
      cases found : c.base.source.fn? pt.fn with
      | none =>
        simp only [SiteCode.plainRow, found]
        show RowFinishes _ (sourceRowWith (fun q _ => q) c.base.params c.base.source posInfo pt act)
        simp only [sourceRowWith, role, found]
        exact .outside _
      | some f =>
        have inside : pt.inside.map (·.region) = none := by simp [SourcePt.inside, role]
        have H := stay.outside f found (by simp only [SourcePt.callAct?, role]) steady.2.1
        rw [inside] at H
        refine (plain_sends accepts formed texts steady found H fun zero s run => ?_).mono fun ctl h =>
          onto_of (fun n mem => ?_) h.2
        · have some_ := site_of_run run zero (.inl role)
          rw [site] at some_
          cases some_
        · obtain ⟨name, bare, out⟩ := h.1 n mem
          refine bare_stays bare fun f' found' => ?_
          rw [name] at found' ⊢
          cases found.symm.trans found'
          exact out fun _ no => nomatch no
    | some who =>
      cases who with
      | call a =>
        simp only [role] at good
        have run := (Bool.and_eq_true_iff.mp good.2).1
        simp only [SiteCode.rowAt, site, role, run, ↓reduceIte]
        rcases good.1 with entry | returned
        · have on : pt.returnsMember = false := by
            simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
          have zero : (pt.phase == 0) = true := by rw [entry]; decide
          simp only [on, zero, Bool.false_eq_true, ↓reduceIte]
          exact memberCall_stays formed
        · simp only [returned, ↓reduceIte]
          exact .finish _ trivial
      | member w =>
        simp only [role] at good
        simp only [SiteCode.rowAt, site, role, good.1, ↓reduceIte]
        split
        · exact w.handBack_finishes act trivial
        · rename_i on
          have on : pt.phase ≠ memberReturnPhase := by simpa using on
          obtain ⟨steady, _, near, _⟩ := good.2 on
          have inside : pt.inside.map (·.region) = some w.region := by simp [SourcePt.inside, role]
          cases found : c.base.source.fn? pt.fn with
          | none =>
            exfalso
            have there : ∃ s ∈ c.sites, s.fn = w.fn := by
              rcases Bool.or_eq_true_iff.mp good.1 with run | loop
              · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
                simp only [Bool.and_eq_true, beq_iff_eq] at at_
                exact ⟨s, hs, at_.1.1⟩
              · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp loop).2
                simp only [Bool.and_eq_true, beq_iff_eq] at at_
                exact ⟨s, hs, at_.1.1⟩
            obtain ⟨s, hs, name⟩ := there
            obtain ⟨f, fn, _⟩ := formed s hs
            rw [name, ← near, found] at fn
            cases fn
          | some f =>
            have H := stay.outside f found (by simp only [SourcePt.callAct?, role]) on
            rw [inside] at H
            have straight : RowFinishes Control.Straight (c.marking.plainRow { pt with caller := none } act) :=
              c.marking.plainRow_finishes _ act (sourceRowWith_straight _ _ _ _ _ _) (fun _ => True.intro)
                fun _ _ _ _ => True.intro
            have sends : RowFinishes (Sends c.sites c.base.source (some w.region) pt.fn f.body)
                (c.marking.plainRow { pt with caller := none } act) :=
              plain_sends (c := c.marking) (pt := { pt with caller := none }) (marking_accepts accepts) formed
                (RowReasons.marking_texts texts) steady found H fun zero s run => by
                  by_cases ne : w.region = pt.pos
                  · rw [ne]
                  · have some_ := site_of_run (c := c) (pt := pt) run zero (.inr ⟨w, role, ne⟩)
                    rw [site] at some_
                    cases some_
            refine w.row_finishes act (fun ctl h => ?_) (finishes_and sends straight)
            obtain ⟨goes, begins⟩ := control_lists (act := act) (w := w) h.2
            refine onto_of (fun n mem => ?_) (by rw [begins]; exact h.1.2)
            rw [goes] at mem
            obtain ⟨n', under, rfl⟩ := List.mem_map.mp mem
            obtain ⟨name, bare, out⟩ := h.1.1 n' under
            refine next_stays (near.symm.trans found) (by rw [name]; exact found) bare fun within => ?_
            rw [name]
            exact out fun g eq => by
              cases eq
              exact within
      | launch _ _ _ =>
        simp only [role] at good
        rw [site] at good
        exact absurd good.1 (by simp)

theorem first_stays (formed : SitesFormed c) : Stay c.sites c.base.source (Code.entry c) := by
  show Stay c.sites c.base.source c.base.source.entryPt
  unfold Source.entryPt
  cases main : c.base.source.fn? "main" with
  | none =>
    refine bare_stays (.inl rfl) fun f found => ?_
    have found : c.base.source.fn? "main" = some f := found
    rw [main] at found
    cases found
  | some f =>
    have name : f.name = "main" := by simpa using List.find?_some main
    exact entry_stays formed (OwedRows.entry_steady (src := c.base.source) (ps := (entryWith f).2) rfl).1
      (AtomicInside.entry_aside (ps := (entryWith f).2) (by rw [name]; exact main) rfl)

/-- Each point an execution of an accepted source's code reaches is outside the
runs its activation launches. -/
theorem rowsStay {b : Started SiteCode} (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) :
    RowsSettle b fun pt => b.code.Good pt ∧ Stay b.code.sites b.code.base.source pt := by
  have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
  refine ⟨⟨settle.entry, first_stays formed⟩, fun pt act h => ?_⟩
  refine settles_onto (settle.rows pt act h.1) ?_
  refine (finishes_and (rowAt_onward (c := b.code) (act := act) accepts formed (sitesFollow_of_formed formed) texts h.1)
    (rowAt_stays (c := b.code) (act := act) accepts formed texts h.1 h.2)).mono fun ctl both => ?_
  exact onto_and both.1.2 both.2

#print axioms rowsStay

end Kernel.RunRegions
