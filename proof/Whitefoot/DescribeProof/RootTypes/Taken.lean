module

public import Whitefoot.DescribeProof.RootTypes.Stmt

/-!
# Where a call's result is taken (#2031)

A propagating `let` and a `match` that enter a call go on at phase 1 of their
own, where they take the call's result by the name phase 0 gives it. No other
edge of their first row goes there (`stmtEdges_back`), so a state at that phase
has the result (`Returned`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (production_mem kid_ref)
open StateProof StateProof.Extend
open _root_.Kernel.DescribeProof.Formed (To to_nil to_flat to_mk stays_here prodAt)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn} {pt : SourcePt}
  {s : Tree}

/-! ## The tree a statement has -/

theorem stmt_production : ∀ p ∈ grammar, p.name = "stmt" → "stmt" ∉ DeliveryProof.refsE p.rhs := by decide +kernel

/-- A statement's own tree is no statement's wrapper. -/
theorem stmt_bare {t : Tree} (h : Each Derived t) : t.stmt.prod ≠ "stmt" := by
  unfold Tree.stmt
  split
  · next k ks =>
    obtain ⟨pr, hp, shape⟩ := h.self
    have hm := production_mem hp
    intro is
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    exact stmt_production pr hm.1 hm.2 (kid_ref shape List.mem_cons_self)
  · next other =>
    intro is
    cases t with
    | leaf _ =>
      have is : ("" : String) = "stmt" := is
      exact absurd is (by decide)
    | node p ks =>
      have is : p = "stmt" := is
      subst is
      cases ks with
      | cons k ks => exact other k ks rfl
      | nil =>
        obtain ⟨pr, hp, shape⟩ := h.self
        have rhs := DeliveryProof.rhs_of (n := "stmt") (e := .alt [.ref "let_stmt", .ref "set_stmt", .ref "expr_stmt",
          .ref "return_stmt", .ref "loop_stmt", .ref "for_stmt", .ref "invariant_stmt", .ref "break_stmt",
          .ref "continue_stmt", .ref "if_stmt", .ref "match_stmt", .ref "give_stmt", .ref "atomic_stmt"])
          (by decide +kernel) hp
        rw [rhs] at shape
        obtain ⟨y, hy, g⟩ := DeliveryProof.inv_alt shape
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (obtain ⟨_, e⟩ := ref_one g; cases e)

/-- A `let` that propagates a failure lists no results. -/
theorem propagates_alone {t : Tree} (d : Derived t) (is : t.prod = "let_stmt")
    (kids : ∀ k ∈ s.kids, ∃ k0 ∈ t.kids, k0.prod = k.prod) {c : Tree}
    (found : s.kids.find? (·.prod == "call") = some c) : propagated? s = none := by
  unfold propagated?
  cases h : s.kids.find? (·.prod == "propagate_let_rhs") with
  | none => rfl
  | some rhs =>
    obtain ⟨c0, hc, e⟩ := kids c (List.mem_of_find?_eq_some found)
    obtain ⟨r0, hr, e'⟩ := kids rhs (List.mem_of_find?_eq_some h)
    rw [found_prod found] at e
    rw [found_prod h] at e'
    exact absurd (beq_iff_eq.2 e') (List.find?_eq_none.1
      (let_alone d is hc (by rw [e]; decide) (q := "propagate_let_rhs") (by decide) (by rw [e]; decide)) r0 hr)

/-- A part move's second statement keeps the parts of a `let`. -/
theorem let_kids {scope : List (String × String)} {t : Tree} {m : PartMove} (R : Root t)
    (moves : partMove? scope t = some m) (is : t.prod = "let_stmt") : ∀ k ∈ m.stmt.kids, ∃ k0 ∈ t.kids, k0.prod = k.prod := by
  obtain ⟨_, es', stmt, _, _⟩ := partMove_restored moves fun e he => row_written R he
  rw [stmt]
  unfold withRowExprs
  rw [is]
  intro k hk
  obtain ⟨k0, h0, rfl⟩ := List.mem_map.1 hk
  refine ⟨k0, h0, ?_⟩
  have pick : ∀ (l : List Tree) (q : String), k0.prod = q → k0.prod = ((l.find? (·.prod == q)).getD k0).prod := by
    intro l q e
    cases h : l.find? (·.prod == q) with
    | none => rfl
    | some x => rw [Option.getD_some, found_prod h, e]
  split
  · next call => exact pick _ _ (eq_of_beq call)
  · split
    · rfl
    · split
      · next place => exact pick _ _ (eq_of_beq place)
      · rfl

/-! ## The edges of its first row -/

/-- The statement goes on at phase 1 with a call's result, or may. -/
def Taking (s : Tree) : Prop :=
  (testKind? s).getD s.prod = "let_stmt" ∧
      ((∃ e, propagated? s = some e) ∨ (formOf s).any (·.2 == "tuple") = true) ∨
    (testKind? s).getD s.prod = "match_stmt"

/-- An edge that enters a call whose result the statement takes at phase 1. -/
def Takes (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (pos : SPos)
    (e : SymEdge σ) : Prop :=
  e.passed = [] ∧ ∃ c, e.call = some c ∧ c.info.result = takenName pos ∧
    ∀ t : State σ, valueTy t (takenName pos) = some c.info.resultTy → Returned prm sp src caller s pos t

/-- Each edge that goes to phase 1 of its own statement takes a call's
result. -/
def Backs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (pt : SourcePt)
    (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, e.exit = none → e.dst.pos = pt.pos → e.dst.phase = 1 → Takes prm sp src caller s pt.pos e

/-- An edge that goes elsewhere. -/
def Off (pt : SourcePt) (pos : SPos) (phase : Nat) : Prop := ¬(pos = pt.pos ∧ phase = 1)

theorem off_back {caller : String} {es : List (SymEdge σ)} (h : To (Off pt) es) : Backs prm sp src caller s pt es :=
  fun e he none_ here one => absurd ⟨here, one⟩ (h e he none_)

theorem backs_append {caller : String} {xs ys : List (SymEdge σ)} (h : Backs prm sp src caller s pt xs)
    (h' : Backs prm sp src caller s pt ys) : Backs prm sp src caller s pt (xs ++ ys) := fun e he => (List.mem_append.1 he).elim (h e) (h' e)

/-- An arrival that is elsewhere. -/
def AimsOff (pt : SourcePt) (q : Option Arrival) : Prop := ∀ a, q = some a → Off pt a.1.1 a.1.2

theorem off_phase {pos : SPos} {phase : Nat} (ne : phase ≠ 1) : Off pt pos phase := fun h => ne h.2

theorem off_ite {c : Prop} [Decidable c] {a b : Arrival} (h : Off pt a.1.1 a.1.2) (h' : Off pt b.1.1 b.1.2) :
    Off pt (if c then a else b).1.1 (if c then a else b).1.2 := by
  split
  · exact h
  · exact h'

theorem off_through {a : Arrival} (h : Off pt a.1.1 a.1.2) : Off pt (throughCompletion f.body pt.pos pt.phase a).1.1
    (throughCompletion f.body pt.pos pt.phase a).1.2 := by
  unfold throughCompletion
  split
  · exact off_phase (show (12 : Nat) ≠ 1 by decide)
  · exact h

theorem off_between {q : Option Arrival} (still : prodAt f.body pt.pos ≠ some "loop_stmt")
    (h : ∀ a, q = some a → Between f.body a.1.1 a.1.2) : AimsOff pt q := fun a e ⟨here, one⟩ =>
  still (here ▸ (h a e).2 one)

theorem off_mk {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (h : AimsOff pt q) :
    To (Off pt) (mkEdge f pt established k q acts call owns) := to_mk fun a e => off_through (h a e)

set_option maxHeartbeats 1000000 in
/-- What the first row of a statement that takes a call's result at phase 1
has of edges that go there. -/
theorem stmtEdges_back (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ) (fuel : Nat)
    (still : prodAt f.body pt.pos ≠ some "loop_stmt") (zero : pt.phase = 0) (taking : Taking s)
    (single : ∀ c, s.kids.find? (·.prod == "call") = some c → (testKind? s).getD s.prod = "let_stmt" →
      propagated? s = none) : Backs prm sp src f.name s pt (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNext : AimsOff pt next := off_between still fun a h => resume_between _ _ _ _ _ a h
  have hEdge : ∀ (k : Nat) q acts call owns, AimsOff pt q → To (Off pt) (edge k q acts call owns) :=
    fun _ _ _ _ _ h => off_mk h
  have hWith : ∀ est (k : Nat) q dc after, AimsOff pt q → To (Off pt) (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · exact off_mk h
    · exact to_nil
  have hCall : ∀ (k : Nat) q dc after, AimsOff pt q → To (Off pt) (callEdge k q dc after) :=
    fun k q dc after h => hWith [] k q dc after h
  have hOnEdge : ∀ est (k : Nat), AimsOff pt (onEdge est k) := by
    intro est k a e
    simp only [onEdge] at e
    unfold testTarget at e
    obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 e
    have aims : Off pt t.1.1 t.1.2 := by
      unfold testEdge at found
      split at found
      · exact off_between still (fun a h => resume_between _ _ _ _ _ a h) t found
      · exact hNext t found
    dsimp only at eq
    subst eq
    refine off_ite (off_through aims) (off_phase fun e => ?_)
    have e : 20 + k = 1 := e
    omega
  have hArms : ∀ acts after v m, To (Off pt) (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact to_flat fun _ _ => off_mk (hOnEdge _ _)
  have hReturned : ∀ x ∈ returned, AimsOff pt (some x.1) := by
    intro x hx a e
    cases e
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    rcases Formed.leavesVia_cases via with h | h | h | h | h <;> subst h
    · exact off_phase (show (13 : Nat) ≠ 1 by decide)
    · exact off_phase (show (14 : Nat) ≠ 1 by decide)
    · exact off_phase (show (9 : Nat) ≠ 1 by decide)
    · exact off_phase (show (4 : Nat) ≠ 1 by decide)
    · exact off_phase (show (12 : Nat) ≠ 1 by decide)
  have hEnding : ∀ (k : Nat) acts call, To (Off pt) (ending k acts call) := by
    intro k acts call e he none1
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    cases none1
  have hReturning : ∀ (k : Nat) acts, To (Off pt) (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact to_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx)
  have hReturningCall : ∀ (k : Nat) dc after, To (Off pt) (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact to_nil
    · exact to_flat fun x hx => hCall _ _ _ _ (hReturned x hx)
  have hApart : ∀ es, apart = some es → To (Off pt) es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact to_nil
        | exact hEdge _ _ _ _ _ hNext
        | split
        | (dsimp only)
    · cases h
  have hAgain : ∀ dc, (∀ t : State σ, valueTy t (takenName pt.pos) = some dc.decl.resultTy →
      Returned prm sp src f.name s pt.pos t) → Backs prm sp src f.name s pt (callEdge 0 again dc []) := by
    intro dc gives
    simp only [callEdge, callEdgeWith]
    split
    · next made =>
      intro e he _ _ _
      unfold mkEdge at he
      obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
      have found : (some ((pt.pos, 1), []) : Option Arrival) = some a := found
      cases found
      obtain ⟨result, ty⟩ := info_result made
      refine ⟨?_, _, rfl, result, fun t v => gives t (v.trans (congrArg some ty))⟩
      unfold throughCompletion at goes
      split at goes <;> (cases goes; rfl)
    · intro e he
      cases he
  -- A call of a function of the source comes back at phase 1 only where bindings
  -- leave scope as the statement goes on.
  have hResumed : ∀ dc after, (∀ t : State σ, valueTy t (takenName pt.pos) = some dc.decl.resultTy →
      Returned prm sp src f.name s pt.pos t) → Backs prm sp src f.name s pt (callEdge 0 resume dc after) := by
    intro dc after gives
    simp only [callEdge, callEdgeWith]
    split
    · next made =>
      intro e he _ here one
      unfold mkEdge at he
      obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
      have found : next.map (stmtContinuation posInfo f pt.pos) = some a := found
      obtain ⟨b, goesOn, rfl⟩ := Option.map_eq_some_iff.1 found
      obtain ⟨result, ty⟩ := info_result made
      refine ⟨?_, _, rfl, result, fun t v => gives t (v.trans (congrArg some ty))⟩
      unfold throughCompletion at goes
      split at goes
      · cases goes
        rfl
      · unfold stmtContinuation at goes
        split at goes
        · have off := hNext b goesOn
          rw [goes] at off
          exact absurd (show pos = pt.pos ∧ phase = 1 from ⟨here, one⟩) off
        · cases goes
          rfl
    · intro e he
      cases he
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone armSteps
  have early : ¬leavePhase 0 ≤ pt.phase := by
    rw [zero]
    decide
  rw [ite_eq_right early]
  clear early
  rcases taking with ⟨kind, taking⟩ | kind
  · generalize dispatched : (testKind? s).getD s.prod = d
    generalize at_ : pt.phase = phase
    split
    all_goals first
      | exact absurd (at_.symm.trans zero) (by decide)
      | exact absurd (dispatched.symm.trans kind) (by decide)
      | (with_reducible exact off_back to_nil)
      | skip
    · split
      · next es => exact off_back (hApart es rfl)
      · split
        · split
          · next dc called =>
            obtain ⟨c, found, _⟩ := Option.bind_eq_some_iff.1 called
            split
            · refine hResumed dc _ fun t _ => ⟨fun _ e' he' => ?_, fun other => ?_, fun _ _ dc' called' t way => ?_,
                fun _ _ => by rw [called]; rfl⟩
              · cases (single c found kind).symm.trans he'
              · exact absurd (kind.symm.trans other) (by decide)
              · cases called.symm.trans called'
                exact absurd (‹dc.way = CallWay.body›.symm.trans way) (by simp)
            · refine hAgain dc fun t val => ⟨fun _ e' he' => ?_, fun other => ?_, fun _ _ dc' called' _ _ => ?_,
                fun _ _ => by rw [called]; rfl⟩
              · cases (single c found kind).symm.trans he'
              · exact absurd (kind.symm.trans other) (by decide)
              · cases called.symm.trans called'
                exact val
            · exact off_back to_nil
          · exact off_back to_nil
        · next plain =>
          split
          · next e he =>
            split
            · next dc called =>
              split
              · rename_i enters
                refine hAgain dc fun t val => ⟨fun _ e' he' => ?_, fun other => ?_, fun _ tuple => absurd tuple plain,
                  fun _ tuple => absurd tuple plain⟩
                · cases he.symm.trans he'
                  exact ⟨dc, called, enters, val⟩
                · exact absurd (kind.symm.trans other) (by decide)
              · exact backs_append (off_back (hCall _ _ _ _ hNext)) (off_back (hReturningCall _ _ _))
            · split
              · exact backs_append (off_back (hEdge _ _ _ _ _ hNext)) (off_back (hReturning _ _))
              · exact off_back to_nil
          · next no =>
            rcases taking with ⟨_, taken_⟩ | tuple
            · exact (no _ taken_).elim
            · exact absurd tuple plain
  · generalize dispatched : (testKind? s).getD s.prod = d
    generalize at_ : pt.phase = phase
    split
    all_goals first
      | exact absurd (at_.symm.trans zero) (by decide)
      | exact absurd (dispatched.symm.trans kind) (by decide)
      | (with_reducible exact off_back to_nil)
      | skip
    · split
      · next c found =>
        split
        · next dc called =>
          split
          · refine hAgain dc fun t val =>
              ⟨fun other => ?_, fun _ => ⟨c, dc, found, called, val⟩, fun other => ?_, fun other => ?_⟩
            all_goals exact absurd (kind.symm.trans other) (by decide)
          · exact off_back (to_flat fun _ _ => hWith _ _ _ _ _ (hOnEdge _ _))
        · split
          · exact off_back (hArms _ _ _ _)
          · exact off_back to_nil
      · exact off_back to_nil

end Kernel.DescribeProof.RootTypes
