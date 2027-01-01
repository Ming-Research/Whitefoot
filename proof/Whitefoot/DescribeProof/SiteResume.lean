module

import all Init.Data.Repr
public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.DescribeProof.Formed.Released
public import Whitefoot.DescribeProof.SiteWays

/-!
# The edge a member's return takes in the symbolic code (part L8, #2024)

A member returns at the continuation of its statement's call or, where the
statement releases the results no name takes, at that release
(`SourcePt.returnsMember`). In the symbolic code the statement's one edge goes on
from there to where the statement's continuation is, and no root leaves scope on
it before its target (`continuation_ends`). So an arrival goes on from the
member's return to that point past transfers that make no act (`return_way`).
Where the next statement of the site follows, that point is its own
(`next_continuation`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteResume

open _root_.Kernel.DescribeProof.Formed SiteEdges

variable {σ : StateSetting}

/-! ## The points reached -/

private theorem filter_short {α : Type} {p q : α → Bool} {l : List α} (sub : ∀ a, q a = true → p a = true) {a : α}
    (mem : a ∈ l) (yes : p a = true) (no : q a = false) : (l.filter q).length < (l.filter p).length := by
  have same : l.filter q = (l.filter p).filter q := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases h : q x = true
    · simp [h, sub x h]
    · simp [h]
  rw [same]
  exact List.length_filter_lt_length_iff_exists.2 ⟨a, List.mem_filter.2 ⟨mem, yes⟩, by rw [no]; decide⟩

private theorem seen_more {seen more : List SourcePt} {a : SourcePt} :
    ((!(seen ++ more).contains a) = true → (!seen.contains a) = true) ∧
      (a ∈ more → (!(seen ++ more).contains a) = false) := by
  constructor
  · intro h
    simp only [List.contains_eq_mem, List.mem_append, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at h ⊢
    exact h.1
  · intro h
    rw [List.contains_iff_mem.2 (List.mem_append_right seen h)]
    rfl

/-- With a pass for each edge whose destination is not seen yet, and one more,
the points reached are closed under the edges. -/
theorem go_closed (edges : List (SourcePt × SourcePt)) : ∀ (n : Nat) (seen : List SourcePt),
    (edges.filter fun e => !seen.contains e.2).length < n → ∀ e ∈ edges, e.1 ∈ reachableGo edges n seen →
      e.2 ∈ reachableGo edges n seen
  | 0, _, lt, _, _, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, seen, lt, e, he, from_ => by
    simp only [reachableGo] at from_ ⊢
    split at from_
    · rename_i empty
      rw [ite_eq_left empty]
      by_cases there : e.2 ∈ seen
      · exact there
      · exfalso
        have more : e.2 ∈ ((edges.filter fun e => seen.contains e.1 && !seen.contains e.2).map (·.2)).eraseDups :=
          List.mem_eraseDups.2 (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [from_, there]⟩, rfl⟩)
        exact List.eq_nil_iff_forall_not_mem.1 (List.isEmpty_iff.1 empty) _ more
    · rename_i nonempty
      rw [ite_eq_right nonempty]
      refine go_closed edges n _ ?_ e he from_
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ fun h => nonempty (List.isEmpty_iff.2 h)
      obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hx)
      obtain ⟨mem, new⟩ := List.mem_filter.1 mem
      exact Nat.lt_of_lt_of_le (filter_short (p := fun e => !seen.contains e.2) (fun _ ha => seen_more.1 ha) mem
        (Bool.and_eq_true_iff.1 new).2 (seen_more.2 hx)) (Nat.le_of_lt_succ lt)

section Edges

variable (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)

/-- A function reaches its first point and each point an edge it reaches goes
to. -/
theorem reached_point {p : SourcePt} (h : p = entryOf f ∨ ∃ e ∈ liveEdges prm sp src f, e.dst = p) :
    (reachable (entryOf f) (fnEdges prm sp src f).2).contains p = true := by
  refine List.contains_iff_mem.2 ?_
  rcases h with rfl | ⟨e, he, rfl⟩
  · exact reachable_seen _ _ _ _ (List.mem_singleton.2 rfl)
  · obtain ⟨mem, live⟩ := List.mem_filter.1 he
    have live : (reachable (entryOf f) (fnEdges prm sp src f).2).contains e.src = true := live
    have pair : (e.src, e.dst) ∈ (fnEdges prm sp src f).2.map fun e => (e.src, e.dst) := List.mem_map.2 ⟨e, mem, rfl⟩
    have from_ := List.contains_iff_mem.1 live
    unfold reachable reachableVia at from_ ⊢
    exact go_closed _ _ _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) _ pair from_

/-- A call statement's third phase that the function reaches is of one of its
positions. -/
theorem released_position {pos : SPos} (kind : prodAt f.body pos = some "expr_stmt")
    (h : ({ fn := f.name, pos, phase := 3 } : SourcePt) = entryOf f ∨
      ∃ e ∈ liveEdges prm sp src f, e.dst = { fn := f.name, pos, phase := 3 }) : pos ∈ fnPositions f := by
  rcases h with h | ⟨e, he, dst⟩
  · have := congrArg SourcePt.phase h
    rw [entry_phase] at this
    have no : (3 : Nat) = 0 := this
    omega
  · have mem := (List.mem_filter.1 he).1
    rw [fnEdges_eq] at mem
    obtain ⟨mem, noExit⟩ := List.mem_filter.1 mem
    obtain ⟨here, _⟩ := edge_at prm sp src f mem
    have third := symEdges_third (f := f) (pt := e.src) prm sp src e here (by simpa using noExit)
      (by rw [dst])
    rw [dst] at third
    rcases third with same | counted
    · have same : pos = e.src.pos := same
      obtain ⟨pt, hpt, he'⟩ := List.mem_flatMap.1 mem
      have own : e.src = pt := ((symEdges_fine (f := f) (pt := pt) prm sp src).2.1 e he').1
      obtain ⟨q, hq, at'⟩ := List.mem_flatMap.1 hpt
      obtain ⟨phase, _, rfl⟩ := List.mem_map.1 at'
      rw [same, own]
      exact hq
    · have counted : prodAt f.body pos = some "for_stmt" := counted
      rw [kind] at counted
      exact absurd (Option.some.inj counted) (by decide)

end Edges

/-! ## The scope at a call statement -/

section Scope

variable {f : SourceFn} {pos : SPos} {s0 : Tree}

private theorem bare_stmt (kind : s0.stmt.prod = "expr_stmt") : bindsAfter s0 = [] ∧ bindsAfter s0.stmt = [] ∧
    valueForm? s0.stmt = none := by
  have again : s0.stmt.stmt = s0.stmt := by
    cases h : s0.stmt with
    | leaf t => rfl
    | node p kids =>
      rw [h] at kind
      have kind : p = "expr_stmt" := kind
      subst kind
      first
        | rfl
        | simp [Tree.stmt]
  refine ⟨?_, ?_, ?_⟩
  · simp [bindsAfter, kind]
  · simp [bindsAfter, again, kind]
  · simp [valueForm?, kind]

/-- What a call statement's position holds: the scope before it, at each of
its phases. -/
theorem call_scope (at_ : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt") :
    ∃ i, posInfo f pos = some i ∧ i.stmt = s0.stmt ∧ i.here = rootsBefore f pos ∧ i.header = rootsBefore f pos := by
  have binds := (bare_stmt kind).1
  unfold posInfo
  rw [at_]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · simp [scopeOfPoint, at_, kind, binds]
  · simp [scopeOfPoint, at_, kind, binds]

theorem point_scope (at_ : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt") {phase : Nat}
    (h : phase = 0 ∨ phase = 1 ∨ phase = 3) : pointScopeBy posInfo f pos phase = rootsBefore f pos := by
  obtain ⟨i, info, _, here, header⟩ := call_scope at_ kind
  rcases h with rfl | rfl | rfl <;> simp [pointScopeBy, info, here, header, leavePhase]

/-- The scope at the point an edge goes to, without what the statement there
has yet to bind. -/
def arriving (f : SourceFn) (toPos : SPos) (toPhase : Nat) : List String :=
  if toPhase == 0 then
    match posInfo f toPos with
    | some i =>
      let entering := (bindsAfter i.stmt).map (binderName · toPos)
      i.here.filter fun b => !entering.contains b
    | none => rootsBefore f toPos
  else pointScopeBy posInfo f toPos toPhase

theorem leaving_call (at_ : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt") {phase : Nat}
    (h : phase = 0 ∨ phase = 3) (toPos : SPos) (toPhase : Nat) :
    leavingRootsBy posInfo f pos phase toPos toPhase =
      (if toPos == pos && (phase == 0 && toPhase == 1) then [] else rootsBefore f pos).filter
        fun b => !(arriving f toPos toPhase).contains b := by
  obtain ⟨i, info, stmt, _, _⟩ := call_scope at_ kind
  obtain ⟨_, binds, value⟩ := bare_stmt kind
  have scope := point_scope at_ kind (phase := phase) (by omega)
  have early : ¬ leavePhase 0 ≤ phase := by unfold leavePhase; omega
  have own : (phase == 0 && toPhase == 1 || phase == 12) = (phase == 0 && toPhase == 1) := by
    rcases h with rfl | rfl <;> simp
  unfold leavingRootsBy arriving
  simp only [info, early, stmt, value, binds, kind, scope, own, ↓reduceIte, List.length_nil, List.drop_zero, ite_self,
    show ("expr_stmt" == "give_stmt") = false by decide, Bool.false_eq_true, List.nil_append]
  first
    | done
    | rfl

private theorem none_leave (l : List String) : (l.filter fun b => !l.contains b) = [] :=
  List.filter_eq_nil_iff.2 fun b hb => by simp [hb]

/-- No root leaves scope on the way from a call statement's call, or from the
release of its results, to its continuation. -/
theorem continuation_ends (at_ : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt")
    (target : Arrival) {phase : Nat} (h : phase = 0 ∨ phase = 3) :
    leavingRootsBy posInfo f pos phase (stmtContinuation posInfo f pos target).1.1
      (stmtContinuation posInfo f pos target).1.2 = [] := by
  have own : arriving f pos 1 = rootsBefore f pos := point_scope at_ kind (.inr (.inl rfl))
  unfold stmtContinuation
  split
  · rename_i empty
    have empty := List.isEmpty_iff.1 empty
    rw [leaving_call at_ kind (.inl rfl)] at empty
    rw [leaving_call at_ kind h]
    by_cases back : target.1.1 = pos ∧ target.1.2 = 1
    · rw [back.1, back.2, own]
      split
      · rfl
      · exact none_leave _
    · have no : (target.1.1 == pos && ((0 : Nat) == 0 && target.1.2 == 1)) = false := by
        simpa using back
      rw [no] at empty
      have no' : (target.1.1 == pos && (phase == 0 && target.1.2 == 1)) = false := by
        rcases h with rfl | rfl
        · exact no
        · simp
      rw [no']
      exact empty
  · show leavingRootsBy posInfo f pos phase pos 1 = []
    rw [leaving_call at_ kind h, own]
    split
    · rfl
    · exact none_leave _

/-- A call statement's continuation leaves no atomic statement's block but at
its end. -/
theorem continuation_stays (at_ : stmtAt f.body pos = some s0) {target : Arrival}
    (next : followingWith f.body pos = some target) (phase : Nat) :
    throughCompletion f.body pos phase (stmtContinuation posInfo f pos target) =
      stmtContinuation posInfo f pos target := by
  unfold stmtContinuation
  split
  · exact stays at_ (.inl next)
  · exact stays_here at_

/-! ## Two call statements in a row -/

theorem lets_keep : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    ∀ x ∈ env, x ∈ letsBefore ss b j i env
  | [], _, _, _, _, _, h => by simpa only [letsBefore] using h
  | s :: ss, b, j, i, env, x, h => by
    simp only [letsBefore]
    split
    · exact lets_keep ss b (j + 1) i _ x (List.mem_append_right _ h)
    · exact h

private theorem lets_more : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    ∀ x ∈ letsBefore ss b j i env, x ∈ letsBefore ss b j (i + 1) env
  | [], _, _, _, _, _, h => by simpa only [letsBefore] using h
  | s :: ss, b, j, i, env, x, h => by
    by_cases lt : j < i
    · have lt' : j < i + 1 := Nat.lt_succ_of_lt lt
      simp only [letsBefore, lt, lt', ↓reduceIte] at h ⊢
      exact lets_more ss b (j + 1) i _ x h
    · simp only [letsBefore, lt, ↓reduceIte] at h
      exact lets_keep _ _ _ _ _ x h

private theorem scope_more (keeps : Tree → SPos → List (String × String)) : ∀ (pre : SPos) (ss : List Tree) (b : SPos)
    (i : Nat) (env : List (String × String)), pre.length % 2 = 0 → ∀ x ∈ scopeIn keeps ss b (pre ++ [i]) env,
      x ∈ scopeIn keeps ss b (pre ++ [i + 1]) env
  | [], ss, b, i, env, _, x, h => by
    simp only [List.nil_append, scopeIn] at h ⊢
    exact lets_more ss b 0 i env x h
  | [_], _, _, _, _, even, _, _ => by simp at even
  | p :: k :: rest, ss, b, i, env, even, x, h => by
    have even : rest.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    simp only [List.cons_append, scopeIn] at h ⊢
    cases hs : ss[p]? with
    | none =>
      simp only [hs] at h ⊢
      exact h
    | some s =>
      cases hb : (blocksOf s)[k]? with
      | none =>
        simp only [hs, hb] at h ⊢
        exact h
      | some ss' =>
        simp only [hs, hb] at h ⊢
        exact scope_more keeps rest ss' _ i _ even x h

/-- The roots before a statement are before the next one of its block. -/
theorem roots_more (f : SourceFn) {pre : SPos} (even : pre.length % 2 = 0) (i : Nat) :
    ∀ x ∈ rootsBefore f (pre ++ [i]), x ∈ rootsBefore f (pre ++ [i + 1]) := by
  intro x h
  unfold rootsBefore at h ⊢
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨e, scope_more _ pre f.body [] i _ even e he, rfl⟩

/-- A call statement that a call statement follows in its block goes on
there. -/
theorem next_continuation {pre : SPos} {i : Nat} {s1 : Tree} (at_ : stmtAt f.body (pre ++ [i]) = some s0)
    (kind : s0.stmt.prod = "expr_stmt") (at1 : stmtAt f.body (pre ++ [i + 1]) = some s1)
    (kind1 : s1.stmt.prod = "expr_stmt") :
    stmtContinuation posInfo f (pre ++ [i]) ((pre ++ [i + 1], 0), []) = ((pre ++ [i + 1], 0), []) := by
  have odd := stmtAt_length _ _ _ at_
  have even : pre.length % 2 = 0 := by
    rw [List.length_append, List.length_singleton] at odd
    omega
  obtain ⟨i1, info, stmt, here, _⟩ := call_scope at1 kind1
  have empty : leavingRootsBy posInfo f (pre ++ [i]) 0 (pre ++ [i + 1]) 0 = [] := by
    rw [leaving_call at_ kind (.inl rfl)]
    have there : arriving f (pre ++ [i + 1]) 0 = rootsBefore f (pre ++ [i + 1]) := by
      unfold arriving
      rw [info]
      simp [stmt, here, (bare_stmt kind1).2.1]
    rw [there]
    refine List.filter_eq_nil_iff.2 fun b hb => ?_
    have mem : b ∈ rootsBefore f (pre ++ [i]) := by
      split at hb
      · cases hb
      · exact hb
    simp [roots_more f even i b mem]
  unfold stmtContinuation
  simp only [empty, List.isEmpty_nil, ↓reduceIte]

end Scope

/-! ## The statement's edge -/

/-- An edge from the point `pt` of a call statement to its continuation, where
`target` follows the statement. -/
structure Continued (f : SourceFn) (pt : SourcePt) (target : Arrival) (e : SymEdge σ) : Prop where
  src : e.src = pt
  k : e.k = 0
  exit : e.exit = none
  dst : e.dst = { fn := pt.fn, pos := (stmtContinuation posInfo f pt.pos target).1.1,
                  phase := (stmtContinuation posInfo f pt.pos target).1.2 }
  passed : e.passed = (stmtContinuation posInfo f pt.pos target).2

theorem continued_made {f : SourceFn} {pt : SourcePt} {s0 : Tree} (at_ : stmtAt f.body pt.pos = some s0)
    (kind : s0.stmt.prod = "expr_stmt") (phase : pt.phase = 0 ∨ pt.phase = 3) {target : Arrival}
    (next : followingWith f.body pt.pos = some target) {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} {e : SymEdge σ}
    (he : e ∈ mkEdge f pt [] 0 (some (stmtContinuation posInfo f pt.pos target)) acts call owns) :
    Continued f pt target e ∧ (call = none → e.call = none ∧ e.acts = acts) ∧
      ∀ c, call = some c → ∃ info, e.call = some { info, after := c.after, applies := c.applies } := by
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, ph⟩, passed⟩, there, he⟩ := List.mem_map.1 he
  have there := Option.mem_toList.1 there
  have there : throughCompletion f.body pt.pos pt.phase (stmtContinuation posInfo f pt.pos target) =
      ((pos, ph), passed) := Option.some.inj there
  rw [continuation_stays at_ next] at there
  have ends := continuation_ends at_ kind target phase
  rw [there] at ends
  have ends : leavingRootsBy posInfo f pt.pos pt.phase pos ph [] = [] := ends
  have dst : ({ fn := pt.fn, pos := pos, phase := ph } : SourcePt) =
      { fn := pt.fn, pos := (stmtContinuation posInfo f pt.pos target).1.1,
        phase := (stmtContinuation posInfo f pt.pos target).1.2 } := by rw [there]
  have same : passed = (stmtContinuation posInfo f pt.pos target).2 := by rw [there]
  cases call with
  | none =>
    subst he
    refine ⟨⟨rfl, rfl, rfl, dst, same⟩, fun _ => ⟨rfl, ?_⟩, fun _ h => by cases h⟩
    show acts ++ (leavingRootsBy posInfo f pt.pos pt.phase pos ph []).map Act.leave = acts
    rw [ends, List.map_nil, List.append_nil]
  | some c =>
    subst he
    refine ⟨⟨rfl, rfl, rfl, dst, same⟩, (fun h => by cases h), fun c' h => ?_⟩
    cases h
    refine ⟨c.info, ?_⟩
    show some ({ c with after := c.after ++ (leavingRootsBy posInfo f pt.pos pt.phase pos ph []).map Act.leave } :
      SymCall σ) = _
    rw [ends, List.map_nil, List.append_nil]

private theorem mkEdge_uncalled {f : SourceFn} {pt : SourcePt} {est : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {owns : List (String × String)} {e : SymEdge σ}
    (he : e ∈ mkEdge f pt est k q acts none owns) : e.call = none := by
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  subst he
  rfl

section Statement

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {name : String} {pos : SPos}
  {s0 : Tree}

/-- The edge that makes the call of a call statement whose results it does not
release goes on to the statement's continuation. -/
theorem call_edge {rd : ActReads σ} {fuel : Nat} (at_ : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "expr_stmt") {c : Tree} {rest : List Tree} (kids : s0.stmt.kids = c :: rest)
    {g : SourceFn} {args : List (String × Tree)} (call : callOf prm src (.node "expr" [c]) = some (g, args))
    (kept : prm.discarded { fn := name, pos := pos } g = none) {target : Arrival}
    (next : followingWith f.body pos = some target) {e : SymEdge σ}
    (he : e ∈ stmtEdges prm sp src f { fn := name, pos := pos } s0.stmt rd fuel) (calls : e.call.isSome = true) :
    Continued f { fn := name, pos := pos } target e ∧ ∃ info, e.call = some { info, after := [] } := by
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  cases declared : declaredCall? prm sp src f.name (.node "expr" [c]) with
  | some dc =>
    obtain ⟨_, way, _⟩ := _root_.Kernel.DescribeProof.declared_body call declared
    simp only [stmtEdges, early0, test, kind, kids, declared, DeclaredCall.applies, way, call, kept, next,
      Option.getD_none, Option.bind_some, Option.bind_none, ↓reduceIte] at he
    split at he
    · rename_i acts info _
      obtain ⟨made, _, given⟩ := continued_made (pt := { fn := name, pos := pos }) at_ kind (.inl rfl) next
        (acts := acts) (call := some { info, after := [] }) he
      exact ⟨made, given _ rfl⟩
    · cases he
  | none =>
    exfalso
    cases spawn : startedCall? prm src f.name (.node "expr" [c]) with
    | some _ =>
      simp only [stmtEdges, early0, test, kind, kids, declared, spawn, Option.getD_none, ↓reduceIte] at he
      split at he
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        have none_ := mkEdge_uncalled he'
        have calls : e'.call.isSome = true := calls
        rw [none_] at calls
        cases calls
      · cases he
    | none =>
      cases object : objectOf prm src (.node "expr" [c]) with
      | some p =>
        simp only [stmtEdges, early0, test, kind, kids, declared, spawn, object, Option.getD_none, Option.isSome_some,
          ↓reduceIte] at he
        split at he
        · split at he
          · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
            have none_ := mkEdge_uncalled he'
            have calls : e'.call.isSome = true := calls
            rw [none_] at calls
            cases calls
          · cases he
        · cases he
      | none =>
        simp only [stmtEdges, early0, test, kind, kids, declared, spawn, object, Option.getD_none, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at he
        split at he
        · rw [mkEdge_uncalled he] at calls
          cases calls
        · cases he

private theorem at_release : (leavePhase 0 ≤ 3) = False := eq_false (by decide)

/-- The release of a call statement's results has one edge, to the statement's
continuation, which makes no act. -/
theorem release_edge {rd : ActReads σ} {fuel : Nat} (at_ : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "expr_stmt") {target : Arrival} (next : followingWith f.body pos = some target) :
    ∃ e, e ∈ stmtEdges prm sp src f { fn := name, pos := pos, phase := 3 } s0.stmt rd fuel ∧
      Continued f { fn := name, pos := pos, phase := 3 } target e ∧ e.call = none ∧ e.acts = [] := by
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have edges : stmtEdges prm sp src f { fn := name, pos := pos, phase := 3 } s0.stmt rd fuel =
      mkEdge f { fn := name, pos := pos, phase := 3 } [] 0 (some (stmtContinuation posInfo f pos target)) [] none [] := by
    simp only [stmtEdges, at_release, test, kind, next, Option.getD_none, Option.map_some, ↓reduceIte]
  have some_ : ∃ e, e ∈ mkEdge (σ := σ) f { fn := name, pos := pos, phase := 3 } [] 0
      (some (stmtContinuation posInfo f pos target)) [] none [] := by
    unfold mkEdge
    exact ⟨_, List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩⟩
  obtain ⟨e, he⟩ := some_
  obtain ⟨made, bare, _⟩ := continued_made (pt := { fn := name, pos := pos, phase := 3 }) at_ kind (.inr rfl) next he
  exact ⟨e, edges ▸ he, made, bare rfl⟩

end Statement

/-! ## The way from a member's return -/

section Way

variable {R : Reader} {src : SourceProgram}

private theorem call_zero : s!"call {(0 : Nat)}" = "call 0" := by
  first
    | rfl
    | decide
    | exact String.toList_injective (by decide)

/-- The continuation of a call statement's call is that of an edge the
function reaches. -/
theorem call_point (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {pos : SPos} {s0 : Tree} (at_ : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt")
    (whole : partMove? (scopeAt f pos) s0.stmt = none) {c : Tree} {rest : List Tree}
    (kids : s0.stmt.kids = c :: rest) {g : SourceFn} {args : List (String × Tree)}
    (call : callOf (R.params src) (R.source src) (.node "expr" [c]) = some (g, args))
    (kept : (R.params src).discarded { fn := f.name, pos := pos } g = none) {target : Arrival}
    (next : followingWith f.body pos = some target) {st : State (R.setting src)}
    (state : R.stateAt src { fn := f.name, pos := pos, tag := "call 0" } = some st) :
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
      Continued f { fn := f.name, pos := pos } target e ∧ ∃ info, e.call = some { info, after := [] } := by
  have edges : ∀ e : SymEdge (R.setting src), e.src = { fn := f.name, pos := pos } →
      e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f e.src → e.call.isSome = true →
        Continued f { fn := f.name, pos := pos } target e ∧ ∃ info, e.call = some { info, after := [] } := by
    intro e own he calls
    rw [own] at he
    have listed : listStage? (R.params src) (R.source src) f.name s0.stmt 0 = none := by simp [listStage?, kind]
    simp only [symEdgesOf, at_, listed, whole] at he
    exact call_edge at_ kind kids call kept next he calls
  obtain ⟨i, mem⟩ := stated_entry reads state
  have mem := in_part reads hf mem rfl
  obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
  rw [table, buildFn_table _ _ _ f settled entry] at mem
  have called : tagClass "call 0" = 2 := by decide
  have off : ∀ {x : SPt} {n : Nat}, ({ fn := f.name, pos := pos, tag := "call 0" } : SPt) = x → tagClass x.tag = n →
      n = 2 := by
    intro x n same tag
    rw [← tag, ← same]
    exact called
  have untagged : ∀ {p : SourcePt}, p.caller = none → tagClass (SPt.of p).tag = 0 := fun h =>
    (congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain h)).trans tagClass_empty
  have source : ∀ {e : SymEdge (R.setting src)}, e.src.caller = none → e.src.fn = f.name →
      ({ fn := f.name, pos := pos, tag := "call 0" } : SPt) = { SPt.of e.src with tag := "call 0" } →
        e.src = { fn := f.name, pos := pos } := by
    intro e caller fn eq
    refine of_inj caller rfl fn ?_
    rw [SPt.of_plain caller] at eq ⊢
    simp only [SPt.mk.injEq, and_true] at eq
    rw [← eq.2.1, ← eq.2.2, fn]
    rfl
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  · -- The entry's points.
    exfalso
    obtain ⟨_, e0caller, _⟩ := entry_point f
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · exact absurd (off (Prod.mk.inj same).1 tagClass_entry) (by decide)
      · obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := R.setting src) f ((R.stateParams src).localInvariant f)
            { fn := f.name, pos := [], tag := "entry" } "entry"
            (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        have mem : (({ fn := f.name, pos := pos, tag := "call 0" } : SPt), i) ∈ new := by
          unfold entryChain at mem
          rw [list, List.nil_append] at mem
          exact mem
        obtain ⟨n, _, eq⟩ := keys _ mem
        exact absurd (off eq (tagClass_entryInvariant n)) (by decide)
    · exact absurd (off (Prod.mk.inj (List.mem_singleton.1 mem)).1 (untagged e0caller)) (by decide)
  · -- The points of the chains.
    have key : ({ fn := f.name, pos := pos, tag := "call 0" } : SPt) ∈
        (fnPointsOnEdges (R.params src) (R.stateParams src) (R.source src) f).map (·.1) :=
      List.mem_map.mpr ⟨_, mem, rfl⟩
    unfold fnPointsOnEdges EdgeLayout.chainPoints at key
    obtain ⟨⟨x, raw⟩, row, eq⟩ := List.mem_map.mp ((assigned_keys _ _).subset key)
    change x = _ at eq
    subst x
    obtain ⟨c0, hc, mem⟩ := List.mem_flatMap.1 row
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    obtain ⟨here, fn, caller⟩ := live_at _ _ _ f he
    obtain ⟨t, eq, _⟩ := (chain_facts f ((R.stateParams src).localInvariant f) e).1 _ mem
    have text : t = "call 0" := (congrArg SPt.tag eq).symm
    subst text
    have own := source caller fn eq
    refine ⟨e, he, edges e own here ?_⟩
    cases calls : e.call with
    | some _ => rfl
    | none =>
      exfalso
      have shape : chainOf f ((R.stateParams src).localInvariant f) e =
          (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}"
            (SPt.of e.src, e.acts) e.passed 0 []) := by
        unfold chainOf
        rw [calls]
      obtain ⟨new, list, keys, _⟩ := passChain_facts f ((R.stateParams src).localInvariant f) (SPt.of e.src)
        s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 []
      have mem : (({ fn := f.name, pos := pos, tag := "call 0" } : SPt), raw) ∈ new := by
        rw [shape] at mem
        have mem : (({ fn := f.name, pos := pos, tag := "call 0" } : SPt), raw) ∈
          (passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}"
            (SPt.of e.src, e.acts) e.passed 0 []).1 := mem
        rw [list, List.nil_append] at mem
        exact mem
      obtain ⟨n, _, eq'⟩ := keys _ mem
      exact absurd (off eq' (tagClass_edgeInvariant e.k n)) (by decide)
  · -- A header's points.
    exfalso
    obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨e, he, _, rest', info, shape⟩ := headerPart_facts _ _ _ f settled found
    obtain ⟨new, list, keys, _⟩ :=
      passChain_facts (σ := R.setting src) f ((R.stateParams src).localInvariant f)
        { fn := f.name, pos := q, tag := "header" } "header"
        rest' ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
    rw [shape, list, List.nil_append] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · exact absurd (off (Prod.mk.inj same).1 tagClass_header) (by decide)
      · obtain ⟨n, _, eq⟩ := keys _ mem
        exact absurd (off eq (tagClass_headerInvariant n)) (by decide)
    · obtain ⟨_, _, dcaller, _⟩ := live_arrives _ _ _ f e he
      exact absurd (off (Prod.mk.inj (List.mem_singleton.1 mem)).1 (untagged dcaller)) (by decide)
  · -- A point that is no header's.
    exfalso
    obtain ⟨r, hr, eq⟩ := List.mem_map.1 mem
    obtain ⟨t, ht, is⟩ := List.mem_filterMap.1 hr
    obtain ⟨_, e, he, dst, _⟩ := target_facts _ _ _ f ht
    obtain ⟨_, _, dcaller, _⟩ := live_arrives _ _ _ f e he
    subst dst
    have key : ({ fn := f.name, pos := pos, tag := "call 0" } : SPt) = SPt.of e.dst := by
      rw [← joined_key (R.params src) (R.source src) f _ is, eq]
    exact absurd (off key (untagged dcaller)) (by decide)
  · -- The ends of the activations.
    exfalso
    obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    have inFn := (List.mem_filter.1 he).1
    rw [fnEdges_eq] at inFn
    obtain ⟨inFn, ends⟩ := List.mem_filter.1 inFn
    obtain ⟨here, fn, caller, _⟩ := edge_at _ _ _ f inFn
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases calls : e.call with
      | none =>
        simp only [calls, List.mem_singleton, Prod.mk.injEq] at mem
        exact absurd (off mem.1 (tagClass_exit e.k)) (by decide)
      | some c =>
        simp only [calls, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
        rcases mem with mem | mem
        · have at0 : ({ fn := f.name, pos := pos, tag := "call 0" } : SPt) =
              { SPt.of e.src with tag := "call 0" } := by
            have same := mem.1
            have tag := congrArg SPt.tag same
            have tag : "call 0" = s!"call {e.k}" := tag
            rw [same]
            show ({ SPt.of e.src with tag := s!"call {e.k}" } : SPt) = _
            rw [← tag]
          have made := (edges e (source caller fn at0) here (by rw [calls]; rfl)).1.exit
          rw [ex] at made
          cases made
        · exact absurd (off mem.1 (tagClass_exit e.k)) (by decide)

/-- The release of a call statement's results that the program reaches has an
edge the function reaches. -/
theorem release_point (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {pos : SPos} {s0 : Tree} (at_ : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt")
    (whole : partMove? (scopeAt f pos) s0.stmt = none) {target : Arrival}
    (next : followingWith f.body pos = some target) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of { fn := f.name, pos := pos, phase := 3 }) = some st) :
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
      Continued f { fn := f.name, pos := pos, phase := 3 } target e ∧ e.call = none ∧ e.acts = [] := by
  obtain ⟨f', hf', named, reached⟩ := point_reached reads (p := { fn := f.name, pos := pos, phase := 3 }) rfl state
  obtain rfl : f = f' := same_of_nodup_map reads.functionKeys f hf f' hf' named
  have placed := released_position _ _ _ f (by simp [prodAt, at_, kind]) reached
  have listed : listStage? (R.params src) (R.source src) f.name s0.stmt 3 = none := by simp [listStage?, kind]
  obtain ⟨e, he, made, bare⟩ := release_edge (prm := R.params src) (sp := R.stateParams src) (src := R.source src)
    (name := f.name) (rd :=
      { names := scopeAt f pos, referent := referentAt f pos, place := selectedReferent ((R.params src).storage (R.source src)) f pos,
        litTy := (R.stateParams src).litTy, exprTy := (R.stateParams src).exprTy f pos,
        measure := measured? (R.params src) (R.source src), key := (R.params src).key (R.source src),
        storage := (R.params src).storage (R.source src),
        fixed := knownReference f,
        constant := constantRoots (R.setting src) (R.params src) (R.source src) f })
    (fuel := s0.stmt.tokens.length * 4 + 8) at_ kind next
  refine ⟨e, ?_, made, bare⟩
  refine List.mem_filter.2 ⟨?_, ?_⟩
  rotate_left
  · have there := reached_point _ _ _ f reached
    rw [← made.src] at there
    exact there
  rw [fnEdges_eq]
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨{ fn := f.name, pos := pos, phase := 3 }, ?_, ?_⟩,
    by simp [made.exit]⟩
  · refine List.mem_flatMap.2 ⟨pos, placed, List.mem_map.2 ⟨3, ?_, rfl⟩⟩
    unfold stmtPhases
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.2 (by decide)))
  · simp only [symEdgesOf, at_, listed, whole]
    exact he

/-- An arrival goes on from a member's return to its statement's
continuation. -/
theorem return_way (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {site : SourceSite} {p : SourcePt} {s0 : Tree} (named : p.fn = f.name)
    (member : MemberStatement (R.params src) (R.source src) site f p.pos s0) (returns : p.returnsMember = true)
    (kept : p.phase = memberReturnPhase → ∀ c rest g args, s0.stmt.kids = c :: rest →
      callOf (R.params src) (R.source src) (.node "expr" [c]) = some (g, args) →
        (R.params src).discarded { fn := p.fn, pos := p.pos } g = none) {target : Arrival}
    (next : followingWith f.body p.pos = some target) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of p) = some st) :
    GoesOn (R.symbolic src) (R.derives src) (SPt.of p) (PointReading.statement p)
      { fn := p.fn, pos := (stmtContinuation posInfo f p.pos target).1.1,
        phase := (stmtContinuation posInfo f p.pos target).1.2 } := by
  obtain ⟨name, pos, phase, caller⟩ := p
  have named : name = f.name := named
  subst named
  have at_ : stmtAt f.body pos = some s0 := member.at_
  have next : followingWith f.body pos = some target := next
  -- The statement holds no loop, so no edge from it enters one.
  have outside : ∀ {e : SymEdge (R.setting src)} {pt : SourcePt}, pt.pos = pos → Continued f pt target e →
      e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f →
        ∀ q, Formed.headerOf e.passed = some q → entersOwn e q = false := by
    intro e pt own made he q headed
    have loop := header_kind ((live_arrives _ _ _ f e he).1.1.symm.trans headed)
    unfold entersOwn
    rw [made.src, own]
    refine Bool.and_eq_false_iff.2 (.inl (beq_false_of_ne fun same => ?_))
    subst same
    have here : prodAt f.body pos = some "expr_stmt" := by simp [prodAt, at_, member.kind]
    rw [here] at loop
    rcases loop with loop | loop <;> exact absurd (Option.some.inj loop) (by decide)
  obtain ⟨act, role⟩ : ∃ act, caller = some (.call act) := by
    cases caller with
    | none => simp [SourcePt.returnsMember, SourcePt.callAct?] at returns
    | some role =>
      cases role with
      | call act => exact ⟨act, rfl⟩
      | member _ | launch _ _ _ => simp [SourcePt.returnsMember, SourcePt.callAct?] at returns
  subst role
  · have cases_ : phase = memberReturnPhase ∨ phase = discardPhase := by
      simpa [SourcePt.returnsMember, SourcePt.callAct?] using returns
    rcases cases_ with rfl | rfl
    · obtain ⟨c, rest, kids, calls⟩ := member.call
      obtain ⟨⟨g, args⟩, call⟩ := Option.isSome_iff_exists.1 calls
      obtain ⟨e, he, made, info, given⟩ := call_point reads hf at_ member.kind member.whole kids call
        (kept rfl c rest g args kids call) next state
      have start : e.callPoint = SPt.of
          { fn := f.name, pos := pos, phase := memberReturnPhase, caller := some (.call act) } := by
        unfold SymEdge.callPoint
        rw [made.src, made.k, call_zero]
        first
          | done
          | rfl
      have chain : chainOf f ((R.stateParams src).localInvariant f) e =
          (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, [])
            e.passed 0 [(e.callPoint, .continuation (SPt.of e.src) e.acts info [])]) := by
        unfold chainOf
        rw [given]
        first | done | rfl
      have way := edge_way accepts reads hf he (outside rfl made he) (by simp [given]) rfl chain
      rw [start, made.src, made.dst] at way
      exact way
    · obtain ⟨e, he, made, called, acts⟩ := release_point reads hf at_ member.kind member.whole next state
      have chain : chainOf f ((R.stateParams src).localInvariant f) e =
          (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, [])
            e.passed 0 []) := by
        unfold chainOf
        rw [called, acts]
        first
          | done
          | rfl
      have way := edge_way accepts reads hf he (outside rfl made he) (by simp [called]) rfl chain
      rw [made.src, made.dst] at way
      exact way

end Way

end SiteResume
end DescribeProof
end Kernel
