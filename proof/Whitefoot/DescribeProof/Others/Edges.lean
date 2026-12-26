import Whitefoot.DescribeProof.Forms.Opening
import Whitefoot.DescribeProof.Others.Nesting
import Whitefoot.DescribeProof.RootTypes.Edges

/-!
# The edges of a point while an atomic statement is open

An edge of the symbolic code from a point inside an atomic statement's block
arrives where the statement is open (`symEdges_inside`), but for the two that
complete it: the edge of the block's end (`symEdges_seven`) and the edge of a
statement's completion on its way out of the block (`symEdges_twelve`). Each of
those lets the root of the statement's object leave the state. The edge of the
statement's first row, which gives the state that root, enters the block
(`symEdges_first`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the acts `symEdgesOf` gives.
-/

namespace Kernel.DescribeProof.AtomicPoints

open _root_.Kernel.DescribeProof.Formed hiding Plain Goes
open Opening (opening Closed HoldsClosed opening_binder closed_append closed_nil closed_cons closed_map closed_flat
  closed_rootless value_holds matched_holds bind_closed openedAt)

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {a : SPos}

/-! ## Where an edge arrives -/

/-- An arrival, before a completion on the way, at which the atomic statement at
`a` is open where it is around the edge's source and the edge does not leave
it. -/
def Aims (f : SourceFn) (a : SPos) (q : Option Arrival) : Prop :=
  ∀ r, q = some r → closedPhase r.1.2 = false ∧ (Plain f.body r.1.1 r.1.2 ∨ Around f.body a r.1.1)

theorem aims_open (flat : Flat f.body) (around : Around f.body a pt.pos) (live : pt.phase ≠ 13) {r : Arrival}
    (h : closedPhase r.1.2 = false ∧ (Plain f.body r.1.1 r.1.2 ∨ Around f.body a r.1.1)) :
    Open f.body a (throughCompletion f.body pt.pos pt.phase r).1.1
      (throughCompletion f.body pt.pos pt.phase r).1.2 := by
  unfold throughCompletion
  split
  · exact ⟨rfl, .inl around⟩
  · rename_i no
    have stays : leavesAtomic f.body pt.pos r.1.1 r.1.2 = false := by
      cases eq : leavesAtomic f.body pt.pos r.1.1 r.1.2 with
      | false => rfl
      | true => exact absurd (by simp [live, eq]) no
    rcases h.2 with plain | inside
    · exact stays_open (flat.innermost around) stays plain
    · exact ⟨h.1, .inl inside⟩

/-- Each edge of a list that goes on arrives where the atomic statement at `a` is
open, and the acts that take a call's result open none. -/
def Inner (f : SourceFn) (a : SPos) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, (e.exit = none → Open f.body a e.dst.pos e.dst.phase) ∧ ∀ c, e.call = some c → Closed c.after

theorem inner_nil : Inner (σ := σ) f a [] := fun _ h => by cases h

theorem inner_append {xs ys : List (SymEdge σ)} (h : Inner f a xs) (h' : Inner f a ys) : Inner f a (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem inner_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Inner f a (g x)) :
    Inner f a (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem inner_zip {α : Type _} {l : List α} {g : α × Nat → List (SymEdge σ)}
    (h : ∀ x ∈ l, ∀ k, Inner f a (g (x, k))) : Inner f a (l.zipIdx.flatMap g) :=
  inner_flat fun ⟨x, k⟩ mem => h x (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 mem)) k

theorem inner_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ}
    (same : ∀ e, (g e).dst = e.dst ∧ (g e).exit = e.exit ∧ (g e).call = e.call) (h : Inner f a es) :
    Inner f a (es.map g) := by
  intro e mem
  obtain ⟨e', there, rfl⟩ := List.mem_map.1 mem
  obtain ⟨dst, exit, call⟩ := same e'
  rw [dst, exit, call]
  exact h e' there

/-- What an edge made to an arrival is. -/
theorem mkEdge_is {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} {e : SymEdge σ}
    (he : e ∈ mkEdge f pt established k q acts call owns) :
    ∃ r, q = some r ∧ e.dst.pos = (throughCompletion f.body pt.pos pt.phase r).1.1 ∧
      e.dst.phase = (throughCompletion f.body pt.pos pt.phase r).1.2 ∧ e.exit = none ∧ ∃ left,
        (call = none → e.call = none ∧ e.acts = acts ++ RootTypes.leaving left) ∧
        ∀ c, call = some c → e.call = some { c with after := c.after ++ RootTypes.leaving left } := by
  unfold mkEdge at he
  obtain ⟨t, at_, he⟩ := List.mem_map.1 he
  obtain ⟨r, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  subst goes
  cases call with
  | none =>
    subst he
    exact ⟨r, found, rfl, rfl, rfl, _, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  | some c =>
    subst he
    exact ⟨r, found, rfl, rfl, rfl, _, fun h => by cases h, fun _ h => by cases h; rfl⟩

theorem closed_leaving (left : List String) : Closed (RootTypes.leaving (σ := σ) left) := closed_map fun _ => rfl

theorem no_call {c : SymCall σ} (h : (none : Option (SymCall σ)) = some c) : Closed c.after := by cases h

theorem mkEdge_inner (flat : Flat f.body) (around : Around f.body a pt.pos) (live : pt.phase ≠ 13)
    {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} (goes : Aims f a q) (after : ∀ c, call = some c → Closed c.after) :
    Inner f a (mkEdge f pt established k q acts call owns) := by
  intro e he
  obtain ⟨r, found, pos, phase, _, left, none_, some_⟩ := mkEdge_is he
  refine ⟨fun _ => ?_, fun c called => ?_⟩
  · rw [pos, phase]
    exact aims_open flat around live (goes r found)
  · cases call with
    | none =>
      rw [(none_ rfl).1] at called
      cases called
    | some c' =>
      rw [some_ c' rfl] at called
      cases called
      exact closed_append (after c' rfl) (closed_leaving left)

theorem aims_none : Aims f a none := fun _ h => by cases h

theorem aims_plain {r : Arrival} (h : Plain f.body r.1.1 r.1.2) : closedPhase r.1.2 = false ∧
    (Plain f.body r.1.1 r.1.2 ∨ Around f.body a r.1.1) := ⟨h.notClosed, .inl h⟩

theorem aims_own (around : Around f.body a pt.pos) {phase : Nat} {passed : List Passed}
    (h : closedPhase phase = false) : Aims f a (some ((pt.pos, phase), passed)) := fun _ e => by
  cases e
  exact ⟨h, .inr around⟩

theorem aims_follow (q : SPos) : Aims f a (followingWith f.body q) := fun _ h => aims_plain (follow_lands h).1

theorem aims_enter (q : SPos) (k : Nat) : Aims f a (enterWith f.body q k) := fun _ h => aims_plain (enter_lands h).1

theorem aims_join (b : SPos) (ss : List Tree) (key : Option Nat) : Aims f a (joinTarget f.body b ss key) :=
  fun _ h => aims_plain (resume_lands _ _ _ _ _ h).1

/-- Another statement of the block. -/
theorem aims_beside (around : Around f.body a pt.pos) {t : Tree} (at' : stmtAt f.body pt.pos = some t) (j : Nat) :
    Aims f a (some ((pt.pos.dropLast ++ [j], 5), [])) := fun _ e => by
  cases e
  refine ⟨rfl, .inr ⟨around.1, ?_, fun e => ?_⟩⟩
  · exact ((List.prefix_append a [0]).trans (around.inBlock at')).trans (List.prefix_append _ _)
  · have le := (around.inBlock at').length_le
    rw [e] at le
    simp only [List.length_append, List.length_singleton] at le
    omega

theorem aims_map {q : Option Arrival} {g : Arrival → Arrival} (h : Aims f a q)
    (each : ∀ r, closedPhase r.1.2 = false ∧ (Plain f.body r.1.1 r.1.2 ∨ Around f.body a r.1.1) →
      closedPhase (g r).1.2 = false ∧ (Plain f.body (g r).1.1 (g r).1.2 ∨ Around f.body a (g r).1.1)) :
    Aims f a (q.map g) := fun r e => by
  obtain ⟨r', found, rfl⟩ := Option.map_eq_some_iff.1 e
  exact each r' (h r' found)

theorem aims_resume (around : Around f.body a pt.pos) {q : Option Arrival} (h : Aims f a q) :
    Aims f a (q.map (stmtContinuation posInfo f pt.pos)) := aims_map h fun r hr => by
  unfold stmtContinuation
  split
  · exact hr
  · exact ⟨rfl, .inr around⟩

theorem aims_test {s : Tree} {k : Nat} : Aims f a (testEdge f.body pt.pos s (followingWith f.body pt.pos) k) := by
  unfold testEdge
  split
  · exact aims_enter _ _
  · exact aims_follow _

theorem leavePhase_live (k : Nat) : closedPhase (leavePhase k) = false := by
  simp [closedPhase, leavePhase] <;> omega

theorem aims_target (flat : Flat f.body) (around : Around f.body a pt.pos) (live : pt.phase ≠ 13)
    {established : List String} {s : Tree} {k : Nat} {q : Option Arrival} (h : Aims f a q) :
    Aims f a (testTarget posInfo f pt.pos pt.phase established s k q) := by
  unfold testTarget
  refine aims_map h fun r hr => ?_
  dsimp only
  split
  · unfold throughCompletion
    split
    · exact ⟨rfl, .inr around⟩
    · exact hr
  · exact ⟨leavePhase_live k, .inr around⟩

/-- A return from inside an atomic statement goes to its completion. -/
theorem leavesVia_twelve {prm : RowParams} {s : Tree} {taken : List String} {p : Nat}
    (around : Around f.body a pt.pos) (live : closedPhase pt.phase = false) (twelve : pt.phase ≠ 12)
    (h : leavesVia prm f s pt taken = some p) : p = 12 := by
  have inside : (atomicAround f.body pt.pos).isSome = true := by
    obtain ⟨b, found⟩ := around_some around
    rw [found]
    rfl
  simp only [closedPhase, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at live
  unfold leavesVia at h
  dsimp only at h
  split at h
  · exact absurd (by assumption) twelve
  · exact absurd (by assumption) live.1.2
  · exact absurd (by assumption) live.2
  · exact absurd (by assumption) live.1.1.2
  · rw [ite_eq_left inside] at h
    exact (Option.some.inj h).symm

/-! ## The edges of a statement's row -/

set_option maxHeartbeats 2000000 in
/-- A statement's edges from inside an atomic statement's block stay in it, but at a
completion. -/
theorem stmtEdges_inside (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) (flat : Flat f.body) (around : Around f.body a pt.pos) {t : Tree}
    (stands : stmtAt f.body pt.pos = some t) (live : closedPhase pt.phase = false) (twelve : pt.phase ≠ 12) :
    Inner f a (stmtEdges prm sp src f pt s rd fuel) := by
  have thirteen : pt.phase ≠ 13 := fun e => by rw [e] at live; cases live
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have hNext : Aims f a next := aims_follow _
  have hResume : Aims f a resume := aims_resume around hNext
  have hAgain : Aims f a again := aims_own around rfl
  have hEdge : ∀ (k : Nat) q acts call owns, Aims f a q → (∀ c, call = some c → Closed c.after) →
      Inner f a (edge k q acts call owns) := fun _ _ _ _ _ h h' => mkEdge_inner flat around thirteen h h'
  have hWith : ∀ est (k : Nat) q dc after holder, Aims f a q → Closed after →
      Inner f a (callEdgeWith est k q dc after holder) := by
    intro est k q dc after holder h h'
    simp only [callEdgeWith]
    split
    · exact mkEdge_inner flat around thirteen h fun _ e => by cases e; exact h'
    · exact inner_nil
  have hCall : ∀ (k : Nat) q dc after holder, Aims f a q → Closed after →
      Inner f a (callEdge k q dc after holder) := fun k q dc after holder h h' => hWith [] k q dc after holder h h'
  have hOnEdge : ∀ est (k : Nat), Aims f a (onEdge est k) := by
    intro est k
    simp only [onEdge]
    exact aims_target flat around thirteen aims_test
  have hBranches : ∀ acts c, Inner f a (branches acts c) := fun acts c =>
    inner_append (hEdge _ _ _ _ _ (hOnEdge _ _) fun _ => no_call) (hEdge _ _ _ _ _ (hOnEdge _ _) fun _ => no_call)
  have hSteps : ∀ after v m, Closed after → HoldsClosed m → ∀ y ∈ armSteps after v m, Closed y.1 := by
    intro after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))}, (Gives o fun ys => ∀ y ∈ ys, Closed y.1) →
        ∀ y ∈ o.getD [], Closed y.1 := by
      intro o h
      cases o with
      | none => exact fun _ no => absurd no List.not_mem_nil
      | some ys => exact h ys rfl
    refine getD_all (gives_bind (gives_any _) fun pats _ => gives_mapM _ fun ⟨a, k⟩ _ => ?_)
    dsimp only
    cases m with
    | none =>
      cases armBinders a with
      | nil => exact gives_some (closed_cons rfl ha)
      | cons _ _ => exact gives_none
    | some m => exact gives_map (bind_closed (hm m rfl) ha) fun _ h => closed_cons rfl h
  have hArms : ∀ acts after v m, Inner f a (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact inner_zip fun ⟨steps, est⟩ _ k => mkEdge_inner flat around thirteen (hOnEdge _ _) fun _ => no_call
  have hReturned : ∀ x ∈ returned, Aims f a (some x.1) ∧ Closed x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    obtain rfl := leavesVia_twelve around live twelve via
    exact ⟨aims_own around rfl, closed_nil⟩
  have hSucceeded : ∀ v, Closed (succeeded v) := fun v => closed_flat fun x _ =>
    closed_cons rfl (closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl
      (closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl closed_nil))))
  have hFailed : ∀ v, Closed (failed v) := by
    intro v
    simp only [failed]
    refine closed_cons rfl ?_
    cases failure with
    | none => exact closed_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl (closed_cons rfl (closed_cons rfl closed_nil)))
  have hEnding : ∀ (k : Nat) acts call, (∀ c, call = some c → Closed c.after) → Inner f a (ending k acts call) := by
    intro k acts call h e he
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    exact ⟨fun no => by cases no, h⟩
  have hReturning : ∀ (k : Nat) acts, Inner f a (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _ fun _ => no_call
    · exact inner_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx).1 fun _ => no_call
  have hReturningCall : ∀ (k : Nat) dc after holder, Closed after → Inner f a (returningCall k dc after holder) := by
    intro k dc after holder h
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ fun _ e => by cases e; exact h
      · exact inner_nil
    · exact inner_flat fun x hx => hCall _ _ _ _ _ (hReturned x hx).1 (closed_append h (hReturned x hx).2)
  have hObject : ∀ q e name holder after, Aims f a q → Inner f a (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact inner_map (fun _ => ⟨rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h fun _ => no_call)
      · exact inner_nil
    · exact inner_nil
  have hStart : ∀ q e, Aims f a q → Inner f a (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · exact inner_map (fun _ => ⟨rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h fun _ => no_call)
    · exact inner_nil
  have hListed : ∀ acts, listed = some acts → Closed acts := by
    intro acts h
    suffices Gives listed Closed from this _ h
    simp only [listed]
    refine gives_bind (gives_any _) fun _ _ => gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => gives_some ?_
    refine closed_cons (opening_binder _ _ _ _ _) (closed_append (closed_flat fun ⟨_, _⟩ _ => ?_)
      (closed_cons rfl closed_nil))
    exact closed_cons rfl (closed_cons (opening_binder _ _ _ _ _) closed_nil)
  have hUpdate : ∀ {dc : DeclaredCall σ} {u : UpdateCall} {ver : String} {acts : List (Act σ)} {info : CallInfo σ}
      {put : Act σ}, updateActs rd fuel dc u nm (nm0 "result") (nm0 "call") ver = some (acts, info, put) →
      ∀ c : SymCall σ, some { info, after := [put] } = some c → Closed c.after := by
    intro dc u ver acts info put h c e
    cases e
    exact closed_rootless (rootless_one (RootTypes.update_rootless h).2)
  have hApart : ∀ es, apart = some es → Inner f a es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact inner_nil
        | exact hEdge _ _ _ _ _ hNext fun _ => no_call
        | split
        | (dsimp only)
    · cases h
  have hDiscarding : ∀ c, Aims f a (discarding c) := by
    intro c r h
    simp only [discarding] at h
    obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, .inr around⟩
  have hOr : ∀ c, Aims f a ((discarding c).orElse fun _ => resume) := by
    intro c
    cases eq : discarding c with
    | none => exact hResume
    | some r =>
      have := hDiscarding c
      rw [eq] at this
      exact this
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding succeeded failed returned
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ aims_test fun _ => no_call
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    repeat' first
      | with_reducible exact inner_nil
      | with_reducible exact closed_nil
      | with_reducible exact hBranches _ _
      | with_reducible exact hArms _ _ _ _
      | with_reducible exact hReturning _ _
      | with_reducible exact hApart _ rfl
      | with_reducible exact hApart _ (by assumption)
      | with_reducible exact hSucceeded _
      | with_reducible exact hFailed _
      | with_reducible exact hListed _ (by assumption)
      | with_reducible exact fun _ => no_call
      | with_reducible exact hUpdate (by assumption)
      | with_reducible exact closed_rootless (target_rootless (by assumption))
      | with_reducible exact hNext
      | with_reducible exact hResume
      | with_reducible exact hAgain
      | with_reducible exact hOnEdge _ _
      | with_reducible exact hOr _
      | with_reducible exact aims_none
      | with_reducible exact aims_follow _
      | with_reducible exact aims_enter _ _
      | with_reducible exact aims_join _ _ _
      | exact aims_beside around stands _
      | exact aims_own around (by decide)
      | exact aims_resume around (aims_follow _)
      | exact fun _ e => by
          cases e
          exact aims_plain (.inr (.inl ⟨.inr (.inr (.inl rfl)), (enclosingLoop_around (by assumption)).2.2.2⟩))
      | exact fun _ e => by
          cases e
          exact closed_cons (opening_binder _ _ _ _ _) closed_nil
      | (intro r e
         obtain ⟨⟨_, _⟩, _, e⟩ := Option.bind_eq_some_iff.1 e
         exact aims_follow _ r e)
      | exact inner_zip fun ⟨_, _⟩ there _ => hWith _ _ _ _ _ _ (hOnEdge _ _)
          (hSteps _ _ _ closed_nil (value_holds _ _ _) _ there)
      | with_reducible refine hEnding _ _ _ ?_
      | with_reducible refine hReturningCall _ _ _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hStart _ _ ?_
      | with_reducible refine hCall _ _ _ _ _ ?_ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_
      | with_reducible refine inner_append ?_ ?_
      | exact closed_cons (opening_binder _ _ _ _ _) closed_nil
      | exact closed_cons rfl closed_nil
      | split
      | (dsimp only)
      | (exfalso; exact twelve at_)

theorem listEdges_inside (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) (flat : Flat f.body) (around : Around f.body a pt.pos)
    (thirteen : pt.phase ≠ 13) : Inner f a (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Inner f a (value rd e leaves) := by
    intro rd e leaves
    have made : ∀ acts owns, Inner f a
        (mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns) :=
      fun acts owns => mkEdge_inner flat around thirteen (aims_own around (by
        unfold afterListed
        split
        · simp [closedPhase] <;> omega
        · rfl)) fun _ => no_call
    simp only [value]
    split
    · split
      · exact inner_map (fun _ => ⟨rfl, rfl, rfl⟩) (made _ _)
      · exact inner_nil
    · exact inner_nil
    · split
      · exact made _ _
      · exact inner_nil
  split
  · exact inner_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact mkEdge_inner flat around thirteen (aims_own around (by simp [closedPhase] <;> omega)) fun _ => no_call
        · exact inner_nil

/-! ## The edges of a point -/

/-- An edge from inside an atomic statement's block that goes on arrives where the
statement is open, but at a completion; and the acts that take its call's result
open no state. -/
theorem symEdges_inside (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (flat : Flat f.body)
    (around : Around f.body a pt.pos) (live : closedPhase pt.phase = false) (twelve : pt.phase ≠ 12) :
    Inner f a (symEdgesOf prm sp src f pt) := by
  have thirteen : pt.phase ≠ 13 := fun e => by rw [e] at live; cases live
  unfold symEdgesOf
  split
  · exact inner_nil
  · rename_i s0 at'
    dsimp only
    split
    · exact listEdges_inside _ _ _ _ _ _ _ _ flat around thirteen
    · split
      · exact stmtEdges_inside _ _ _ _ _ _ flat around at' live twelve
      · rename_i m moved
        split
        · split
          · intro e he
            obtain rfl := List.mem_singleton.1 he
            exact ⟨fun _ => ⟨rfl, .inl around⟩, fun _ => no_call⟩
          · exact inner_nil
        · split
          · intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            have inner := stmtEdges_inside (f := f) (a := a) (pt := { pt with phase := 0 }) prm sp src m.stmt
              { names := m.names pt.pos ++ scopeAt f pt.pos, referent := referentAt f pt.pos,
                place := referentPlaceAt f pt.pos, litTy := sp.litTy,
                exprTy := fun e => sp.exprTy f pt.pos (m.written e), measure := measured? prm src }
              (s0.stmt.tokens.length * 4 + 8) flat around at' rfl (by decide) e0 mem
            split
            · rename_i c called
              refine ⟨inner.1, fun c' e => ?_⟩
              cases e
              exact closed_append (inner.2 c called) (closed_map fun _ => rfl)
            · rename_i called
              exact ⟨inner.1, fun c e => by rw [show e0.call = some c from e] at called; cases called⟩
          · exact stmtEdges_inside _ _ _ _ _ _ flat around at' live twelve

/-! ## The edges that complete an atomic statement -/

/-- An edge that lets the root `r` leave the state, by acts that let roots leave and
do nothing else. -/
structure Lets (r : String) (e : SymEdge σ) : Prop where
  call : e.call = none
  acts : ∃ left, e.acts = RootTypes.leaving left ∧ r ∈ left

theorem mkEdge_lets {established : List String} {k : Nat} {q : Option Arrival} {r : String}
    {owns : List (String × String)} : ∀ e ∈ mkEdge (σ := σ) f pt established k q [.leave r] none owns, Lets r e := by
  intro e he
  obtain ⟨_, _, _, _, _, left, none_, _⟩ := mkEdge_is he
  exact ⟨(none_ rfl).1, r :: left, (none_ rfl).2, List.mem_cons_self⟩

/-- The root of the object of the atomic statement at a position, named by what the
statement binds it to. -/
def rootOf (a : SPos) (x : String) : String := (openedAt a x).1

/-- The completion of a statement on its way out of an atomic statement's block lets
the root of that statement's object leave. -/
theorem stmtEdges_twelve {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s : Tree} {rd : ActReads σ}
    {fuel : Nat} (twelve : pt.phase = 12) : ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, ∃ b t x target,
      atomicAround f.body pt.pos = some b ∧ stmtAt f.body b = some t ∧ atomicTargets t.stmt = [(x, target)] ∧
        Lets (rootOf b x) e := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at twelve ⊢
  subst twelve
  intro e he
  have early : (leavePhase 0 ≤ 12) = False := eq_false (by decide)
  simp only [stmtEdges, early, ↓reduceIte] at he
  split at he
  all_goals first
    | contradiction
    | skip
  all_goals first
    | (split at he
       · rename_i b x target found
         obtain ⟨c, around, found⟩ := Option.bind_eq_some_iff.1 found
         obtain ⟨t, stands, same⟩ := Option.map_eq_some_iff.1 found
         obtain ⟨rfl, targets⟩ := Prod.mk.inj same
         exact ⟨c, t, x, target, around, stands, targets, mkEdge_lets e he⟩
       · cases he)
    | (exfalso; simp_all; done)

theorem symEdges_twelve {prm : RowParams} {sp : SourceStateParams σ} {src : Source} (twelve : pt.phase = 12) :
    ∀ e ∈ symEdgesOf prm sp src f pt, ∃ b t x target,
      atomicAround f.body pt.pos = some b ∧ stmtAt f.body b = some t ∧ atomicTargets t.stmt = [(x, target)] ∧
        Lets (rootOf b x) e := by
  intro e he
  unfold symEdgesOf at he
  split at he
  · cases he
  · rename_i s0 at'
    have listed : listStage? prm src f.name s0.stmt pt.phase = none := by
      rw [twelve]
      simp [listStage?]
    dsimp only at he
    rw [listed] at he
    dsimp only at he
    split at he
    · exact stmtEdges_twelve twelve e he
    · rw [twelve] at he
      have no : ((12 : Nat) == 0) = false := rfl
      have no' : ((12 : Nat) == afterPartMove) = false := rfl
      simp only [no, no', Bool.false_eq_true, ↓reduceIte] at he
      exact stmtEdges_twelve twelve e he

/-- The end of an atomic statement's block lets the root of its object leave. -/
theorem symEdges_seven {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (seven : pt.phase = 7) (kind : s0.stmt.prod = "atomic_stmt") :
    ∀ e ∈ symEdgesOf prm sp src f pt, ∃ x target, atomicTargets s0.stmt = [(x, target)] ∧ Lets (rootOf pt.pos x) e := by
  intro e he
  have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [symEdgesOf, stands, listed, Opening.whole_atomic kind] at he
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at seven he ⊢
  subst seven
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ 7) = False := eq_false (by decide)
  simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i x target targets
    exact ⟨x, target, targets, mkEdge_lets e he⟩
  · cases he

/-! ## The edge of an atomic statement's first row -/

/-- The edge of an atomic statement's first row enters the block. Of its acts, one
alone gives the state a root of another place, that of the statement's object. -/
theorem symEdges_first {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (phase : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt") :
    ∀ e ∈ symEdgesOf prm sp src f pt, e.call = none ∧ (∀ a, Around f.body a pt.pos ∨ a = pt.pos →
        Open f.body a e.dst.pos e.dst.phase) ∧
      ∃ x target, atomicTargets s0.stmt = [(x, target)] ∧
        ∀ act ∈ e.acts, opening act = false ∨ ∃ v ty ver, act = .atomic (rootOf pt.pos x) v ty ver := by
  have atomic : AtomicAt f.body pt.pos := by
    unfold AtomicAt prodAt
    rw [stands, Option.map_some, kind]
  intro e he
  have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [symEdgesOf, stands, listed, Opening.whole_atomic kind] at he
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase stands atomic he ⊢
  subst phase
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i x target entry targets enters
    split at he
    · split at he
      · obtain ⟨r, found, at1, at2, _, left, none_, _⟩ := mkEdge_is he
        cases found
        have stays : throughCompletion f.body pos 0 entry = entry := by
          unfold throughCompletion
          rw [OwedJoins.enter_stays stands enters]
          rfl
        dsimp only at at1 at2
        rw [stays] at at1 at2
        refine ⟨(none_ rfl).1, fun a around => ?_, x, target, targets, fun act mem => ?_⟩
        · rw [at1, at2]
          exact enter_inside stands (around.imp_right fun e => ⟨e, e ▸ atomic⟩) enters
        · rw [(none_ rfl).2] at mem
          have quiet : ∀ {l : List (Act σ)}, Closed l → act ∈ l → opening act = false := fun h m => h act m
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with ((mem | mem | mem | mem | mem) | mem) | mem
          · exact .inl (quiet (closed_rootless (place_rootless (by assumption))) mem)
          · subst mem
            exact .inl rfl
          · exact .inr ⟨_, _, _, mem⟩
          · subst mem
            exact .inl rfl
          · subst mem
            exact .inl (opening_binder _ _ _ _ _)
          · refine .inl (quiet (Opening.gives_use (Q := Closed) (by assumption) ?_) mem)
            split
            · exact gives_map (Q := fun x => Closed x.1) (fun ⟨_, _⟩ found => closed_rootless (expr_rootless found))
                fun ⟨_, _⟩ h => closed_append h (closed_cons rfl closed_nil)
            · exact gives_some closed_nil
          · exact .inl (quiet (closed_leaving left) mem)
      · cases he
    · cases he
  · cases he

end Kernel.DescribeProof.AtomicPoints
