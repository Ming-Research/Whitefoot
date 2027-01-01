module

public import Whitefoot.DescribeProof.Forms.ObjectStatements
public import Whitefoot.DescribeProof.Forms.Inside
public import Whitefoot.DescribeProof.Forms.Edges
public import Whitefoot.DescribeProof.Forms.StartScope
public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax
public import Whitefoot.ConcurrencyProof.AtomicInside

/-!
# Atomic state bindings at a delivery's destination (part L8, #2123)

A normal successor outside an atomic block has lost its state binding,
except at the statement's own completion. A join sees the scope at its
site, which is in the same block as the statement that started the call.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {c pos : SPos} {x : String}

private theorem odd_key {y : String} (odd : c.length % 2 = 1) (at_ : pos.length % 2 = 1)
    (eq : binderName y pos = binderName x (c ++ [0])) : False := by
  cases pos with
  | nil => cases at_
  | cons i l =>
    have same : i :: l = c ++ [0] := by cases c <;> exact binder_position eq
    rw [same, List.length_append, List.length_singleton] at at_
    omega

private theorem in_scope (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (odd : c.length % 2 = 1) (at_ : pos.length % 2 = 1) {ph : Nat}
    (mem : binderName x (c ++ [0]) ∈ scopeOfPoint fn pos ph) :
    (c ++ [0]) <+: pos ∨ pos = c ∧ 2 ≤ ph := by
  unfold scopeOfPoint at mem
  rcases List.mem_append.1 mem with own | before
  · have block : ∀ t, binderName x (c ++ [0]) ∈ (boundIn t 0 (pos ++ [0])).map (·.2) → pos = c := by
      intro t hit
      obtain ⟨pair, h, eq⟩ := List.mem_map.1 hit
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 h
      exact List.append_inj_left' (binder_snoc (x := y) (b := pos) (i := 0) eq) rfl
    split at own
    · split at own
      · next test =>
        rcases List.mem_append.1 own with hit | capture
        · exact .inr ⟨block _ hit, of_decide_eq_true (Bool.and_eq_true_iff.1 test).2⟩
        · simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at capture
          rcases capture with eq | eq <;> exact False.elim (odd_key odd at_ eq.symm)
      · split at own
        · next test => exact .inr ⟨block _ own, of_decide_eq_true (Bool.and_eq_true_iff.1 test).2⟩
        · obtain ⟨_, _, eq⟩ := List.mem_map.1 own
          exact False.elim (odd_key odd at_ eq)
    · cases own
  · exact .inl (block_of_roots reads hf odd before)

private theorem in_site (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (atomic : prodAt fn.body c = some "atomic_stmt") (at_ : pos.length % 2 = 1) {name : String}
    (mem : binderName x (c ++ [0]) ∈ siteScope fn pos name) : (c ++ [0]) <+: pos := by
  have odd := AtomicInside.atomic_odd atomic
  have even : pos.dropLast.length % 2 = 0 := by rw [List.length_dropLast]; omega
  have back : ∀ i, (c ++ [0]) <+: pos.dropLast ++ [i] → (c ++ [0]) <+: pos :=
    fun i under => (AtomicInside.inside_snoc (j := i) (ph := 0) atomic even (by decide)
      (.inl under)).trans (List.dropLast_prefix _)
  unfold siteScope at mem
  dsimp only at mem
  split at mem
  · cases mem
  · split at mem
    · exact back _ (block_of_roots reads hf odd mem)
    · have length : ∀ i : Nat, (pos.dropLast ++ [i]).length % 2 = 1 := by
        intro i
        rw [List.length_append, List.length_singleton]
        omega
      rcases in_scope reads hf odd (length _) mem with under | ⟨_, late⟩
      · exact back _ under
      · omega

/-- The only successor outside the block at which the state binding
can still be present is phase seven of the atomic statement itself. -/
theorem delivery_destination (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (atomic : prodAt fn.body c = some "atomic_stmt") {init : SPos} {name : String} {q : Arrival}
    (given : enclosingInit fn.body pos = some (init, name)) (next : followingWith fn.body init = some q)
    (mem : binderName x (c ++ [0]) ∈ leavingScope fn q.1.1 q.1.2) :
    ((c ++ [0]) <+: q.1.1 ∧ (c ++ [0]).length < q.1.1.length) ∨ q.1 = (c, 7) := by
  obtain ⟨t, stands, _⟩ := (following_good (enclosingInit_runs given) next).2
  have at_ := stmtAt_length _ _ _ stands
  have odd := AtomicInside.atomic_odd atomic
  have inside : (c ++ [0]) <+: q.1.1 → (c ++ [0]).length < q.1.1.length := by
    intro under
    have le := under.length_le
    rw [List.length_append, List.length_singleton] at le ⊢
    omega
  have came := following_came next
  by_cases join : q.1.2 = 5
  · simp [leavingScope, join, pointScopeBy, leavePhase, posInfo, stands] at mem
    split at mem
    · have under := in_site reads hf atomic at_ mem
      exact .inl ⟨under, inside under⟩
    · cases mem
  have scope : ∃ ph, (ph = 0 ∨ ph = 2 ∧ (q.1.2 = 7 ∨ prodAt fn.body q.1.1 = some "for_stmt")) ∧
      binderName x (c ++ [0]) ∈ scopeOfPoint fn q.1.1 ph := by
    rcases came with first | site | finish | ⟨loop, _⟩ | ⟨update, counted⟩
    · refine ⟨0, .inl rfl, ?_⟩
      simp [leavingScope, first, posInfo, stands] at mem
      exact mem.1
    · exact absurd site join
    · refine ⟨2, .inr ⟨rfl, .inl finish⟩, ?_⟩
      simpa [leavingScope, finish, pointScopeBy, leavePhase, posInfo, stands] using mem
    · refine ⟨0, .inl rfl, ?_⟩
      simpa [leavingScope, loop, pointScopeBy, leavePhase, posInfo, stands] using mem
    · refine ⟨2, .inr ⟨rfl, .inr counted⟩, ?_⟩
      simpa [leavingScope, update, pointScopeBy, leavePhase, posInfo, stands] using mem
  obtain ⟨ph, phases, there⟩ := scope
  rcases in_scope reads hf odd at_ there with under | ⟨same, late⟩
  · exact .inl ⟨under, inside under⟩
  rcases phases with zero | ⟨_, finish | counted⟩
  · omega
  · exact .inr (Prod.ext same finish)
  · rw [same, atomic] at counted
    simp at counted

private theorem delivered_keeps {r : String} (here outer : List String) (new : String) (mem : r ∈ here) :
    let inner := here.takeWhile fun root => !outer.contains root
    r ∈ inner ++ (new :: here.drop inner.length) := by
  let inner := here.takeWhile fun root => !outer.contains root
  have cut : inner ++ here.drop inner.length = here := by
    have pre : inner <+: here := List.takeWhile_prefix _
    exact (congrArg (· ++ here.drop inner.length) (List.prefix_iff_eq_take.1 pre)).trans (List.take_append_drop _ _)
  have hit : r ∈ inner ++ here.drop inner.length := by rw [cut]; exact mem
  exact List.mem_append.2 ((List.mem_append.1 hit).imp_right (List.mem_cons_of_mem _))

private theorem quiet_delivery {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (give : s0.stmt.prod = "give_stmt") {init : SPos} {name : String} {q : Arrival}
    (given : enclosingInit fn.body pos = some (init, name)) (other : q.1.1 ≠ pos)
    (quiet : leavingRootsBy posInfo fn pos 0 q.1.1 q.1.2 [] = []) :
    ∀ r ∈ rootsBefore fn pos, r ∈ leavingScope fn q.1.1 q.1.2 := by
  intro r mem
  have here : r ∈ scopeOfPoint fn pos 0 := List.mem_append_right _ mem
  have point : pointScopeBy posInfo fn pos 0 = scopeOfPoint fn pos 0 := by
    simp [pointScopeBy, posInfo, stands, leavePhase]
  have value : valueForm? s0.stmt = none := by simp [valueForm?, give]
  have diff : (q.1.1 == pos) = false := beq_eq_false_iff_ne.2 other
  unfold leavingRootsBy at quiet
  have kept := List.filter_eq_nil_iff.1 quiet r (by
    simp only [point, posInfo, stands, Option.map_some, diff, Bool.false_and, Bool.false_eq_true,
      show ¬ leavePhase 0 ≤ 0 by decide, value, Option.isSome_none, Bool.false_or, give, BEq.rfl,
      ↓reduceIte, given, List.nil_append]
    exact delivered_keeps _ _ _ here)
  apply List.contains_iff_mem.1
  cases has : (leavingScope fn q.1.1 q.1.2).contains r with
  | true => rfl
  | false =>
    apply False.elim
    apply kept
    rw [Bool.not_eq_true']
    exact has

/-- When the delivery leaves a block its state binding leaves too, so
the statement's continuation first visits its own phase one. -/
theorem deliveries_stay {R : Reader} {source : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {st0 : State (R.setting source)} {inputs : SValuation → Prop} {s0 : Tree}
    (h : DescribePremises w permits source env start received)
    (H : Here R source m prior s f strand fn s0 st0 inputs) : DeliveriesStay fn f.point.pos := by
  intro give init name q given next
  have kind : s0.stmt.prod = "give_stmt" := by simpa [prodAt, H.stands] using give
  unfold stmtContinuation
  split
  · next quiet =>
    by_cases same : q.1.1 = f.point.pos
    · obtain ⟨⟨p, ph⟩, more⟩ := q
      change p = f.point.pos at same
      subst p
      exact stays_here H.stands
    refine reached_stays H.stands fun a atomic odd under => ?_
    obtain ⟨t, at_, is⟩ := Option.map_eq_some_iff.1 atomic
    obtain ⟨⟨x, target⟩, targets⟩ :=
      List.exists_mem_of_ne_nil _ (KnownReferents.handle_named h.reads H.mem at_ is)
    have binds : x ∈ bindsIn t 0 := by
      have there : x ∈ (atomicTargets t.stmt).map (·.1) := List.mem_map.2 ⟨_, targets, rfl⟩
      simpa [bindsIn, is] using there
    have kept := quiet_delivery H.stands kind given same (List.isEmpty_iff.1 quiet)
    exact delivery_destination h.reads H.mem atomic given next (kept _ (block_in_roots at_ binds under))
  · exact stays_here H.stands

end Kernel.FormsProof
