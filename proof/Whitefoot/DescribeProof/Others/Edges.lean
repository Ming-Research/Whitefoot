module

public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Others.Nesting
public import Whitefoot.DescribeProof.RootTypes.Edges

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

@[expose] public section


namespace Kernel.DescribeProof.AtomicPoints

open _root_.Kernel.DescribeProof.Formed hiding Plain Goes opening
open Opening (opening HoldsClosed opening_binder closed_append closed_nil closed_cons closed_map closed_flat
  closed_rootless value_holds matched_holds bind_closed openedAt)

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {a : SPos}

/-! ## Where an edge arrives -/

/-- The point is inside the block of the atomic statement at `a`, at no phase of a
completion. -/
structure Live (f : SourceFn) (pt : SourcePt) (a : SPos) : Prop where
  around : Around f.body a pt.pos
  live : closedPhase pt.phase = false
  twelve : pt.phase ≠ 12

theorem Live.thirteen (h : Live f pt a) : pt.phase ≠ 13 := fun e => by
  have := h.live
  rw [e] at this
  cases this

/-- An arrival at which the atomic statement at `a` is open where the edge does not
leave it. -/
def Fits (f : SourceFn) (a : SPos) (r : Arrival) : Prop :=
  closedPhase r.1.2 = false ∧ (Plain f.body r.1.1 r.1.2 ∨ Around f.body a r.1.1)

/-- Where an edge goes, before a completion on the way, each atomic statement around
its source is open, but for one the edge leaves. -/
def Aims (f : SourceFn) (pt : SourcePt) (q : Option Arrival) : Prop :=
  ∀ a, Live f pt a → ∀ r, q = some r → Fits f a r

theorem aims_open (flat : Flat f.body) (l : Live f pt a) {r : Arrival} (h : Fits f a r) :
    Open f.body a (throughCompletion f.body pt.pos pt.phase r).1.1
      (throughCompletion f.body pt.pos pt.phase r).1.2 := by
  unfold throughCompletion
  split
  · exact ⟨rfl, .inl l.around⟩
  · rename_i no
    have stays : leavesAtomic f.body pt.pos r.1.1 r.1.2 = false := by
      cases eq : leavesAtomic f.body pt.pos r.1.1 r.1.2 with
      | false => rfl
      | true => exact absurd (by simp [l.thirteen, eq]) no
    rcases h.2 with plain | inside
    · exact stays_open (flat.innermost l.around) stays plain
    · exact ⟨h.1, .inl inside⟩

/-- Each edge of a list that goes on arrives where the atomic statement around the
point is open, and the acts that take a call's result open none. -/
def Inner (f : SourceFn) (pt : SourcePt) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, (e.exit = none → ∀ a, Live f pt a → Open f.body a e.dst.pos e.dst.phase) ∧
    ∀ c, e.call = some c → Opening.Closed c.after

theorem inner_nil : Inner (σ := σ) f pt [] := fun _ h => by cases h

theorem inner_append {xs ys : List (SymEdge σ)} (h : Inner f pt xs) (h' : Inner f pt ys) : Inner f pt (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem inner_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Inner f pt (g x)) :
    Inner f pt (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem inner_zip {α : Type _} {l : List α} {g : α × Nat → List (SymEdge σ)}
    (h : ∀ x ∈ l, ∀ k, Inner f pt (g (x, k))) : Inner f pt (l.zipIdx.flatMap g) :=
  inner_flat fun ⟨x, k⟩ mem => h x (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 mem)) k

theorem inner_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ}
    (same : ∀ e, (g e).dst = e.dst ∧ (g e).exit = e.exit ∧ (g e).call = e.call) (h : Inner f pt es) :
    Inner f pt (es.map g) := by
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
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, he⟩ := List.mem_map.1 he
  obtain ⟨r, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  refine ⟨r, found, ?_⟩
  rw [goes]
  dsimp only at he ⊢
  cases call with
  | none =>
    subst he
    exact ⟨rfl, rfl, rfl, leavingRootsBy posInfo f pt.pos pt.phase pos phase established, fun _ => ⟨rfl, rfl⟩,
      fun _ h => by cases h⟩
  | some c =>
    subst he
    refine ⟨rfl, rfl, rfl, leavingRootsBy posInfo f pt.pos pt.phase pos phase established, fun h => ?_, fun c' h => ?_⟩
    · cases h
    · cases h
      rfl

theorem closed_leaving (left : List String) : Opening.Closed (RootTypes.leaving (σ := σ) left) := closed_map fun _ => rfl

theorem no_call {c : SymCall σ} (h : (none : Option (SymCall σ)) = some c) : Opening.Closed c.after := by cases h

theorem mkEdge_inner (flat : Flat f.body)
    {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} (goes : Aims f pt q) (after : ∀ c, call = some c → Opening.Closed c.after) :
    Inner f pt (mkEdge f pt established k q acts call owns) := by
  intro e he
  obtain ⟨r, found, pos, phase, _, left, none_, some_⟩ := mkEdge_is he
  refine ⟨fun _ a l => ?_, fun c called => ?_⟩
  · rw [pos, phase]
    exact aims_open flat l (goes a l r found)
  · cases call with
    | none =>
      rw [(none_ rfl).1] at called
      cases called
    | some c' =>
      rw [some_ c' rfl] at called
      cases called
      exact closed_append (after c' rfl) (closed_leaving left)

theorem aims_none : Aims f pt none := fun _ _ _ h => by cases h

theorem fits_plain {r : Arrival} (h : Plain f.body r.1.1 r.1.2) : Fits f a r := ⟨h.notClosed, .inl h⟩

theorem aims_own {phase : Nat} {passed : List Passed} (h : closedPhase phase = false) :
    Aims f pt (some ((pt.pos, phase), passed)) := fun _ l _ e => by
  cases e
  exact ⟨h, .inr l.around⟩

theorem aims_follow (q : SPos) : Aims f pt (followingWith f.body q) := fun _ _ _ h => fits_plain (follow_lands h).1

theorem aims_enter (q : SPos) (k : Nat) : Aims f pt (enterWith f.body q k) := fun _ _ _ h => fits_plain (enter_lands h).1

theorem aims_join (b : SPos) (ss : List Tree) (key : Option Nat) : Aims f pt (joinTarget f.body b ss key) :=
  fun _ _ _ h => fits_plain (resume_lands _ _ _ _ _ h).1

/-- Another statement of the block. -/
theorem aims_beside {t : Tree} (at' : stmtAt f.body pt.pos = some t) (j : Nat) :
    Aims f pt (some ((pt.pos.dropLast ++ [j], 5), [])) := fun a l _ e => by
  cases e
  have around := l.around
  refine ⟨rfl, .inr ⟨around.1, ?_, fun e => ?_⟩⟩
  · exact ((List.prefix_append a [0]).trans (around.inBlock at')).trans (List.prefix_append _ _)
  · have le := (around.inBlock at').length_le
    rw [e] at le
    simp only [List.length_append, List.length_singleton] at le
    omega

theorem aims_map {q : Option Arrival} {g : Arrival → Arrival} (h : Aims f pt q)
    (each : ∀ a, Live f pt a → ∀ r, Fits f a r → Fits f a (g r)) : Aims f pt (q.map g) := fun a l r e => by
  obtain ⟨r', found, rfl⟩ := Option.map_eq_some_iff.1 e
  exact each a l r' (h a l r' found)

theorem aims_resume {q : Option Arrival} (h : Aims f pt q) :
    Aims f pt (q.map (stmtContinuation posInfo f pt.pos)) := aims_map h fun a l r hr => by
  unfold stmtContinuation
  split
  · exact hr
  · exact ⟨rfl, .inr l.around⟩

theorem aims_test {s : Tree} {k : Nat} : Aims f pt (testEdge f.body pt.pos s (followingWith f.body pt.pos) k) := by
  unfold testEdge
  split
  · exact aims_enter _ _
  · exact aims_follow _

theorem leavePhase_live (k : Nat) : closedPhase (leavePhase k) = false := by
  simp only [closedPhase, leavePhase, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem aims_target {established : List String} {s : Tree} {k : Nat} {q : Option Arrival} (h : Aims f pt q) :
    Aims f pt (testTarget posInfo f pt.pos pt.phase established s k q) := by
  unfold testTarget
  refine aims_map h fun a l r hr => ?_
  dsimp only
  split
  · unfold throughCompletion
    split
    · exact ⟨rfl, .inr l.around⟩
    · exact hr
  · exact ⟨leavePhase_live k, .inr l.around⟩

/-- A return from inside an atomic statement goes to its completion. -/
theorem leavesVia_twelve {prm : RowParams} {s : Tree} {taken : List String} {p : Nat}
    (l : Live f pt a) (h : leavesVia prm f s pt taken = some p) : p = 12 := by
  have live := l.live
  have inside : (atomicAround f.body pt.pos).isSome = true := by
    obtain ⟨b, found⟩ := around_some l.around
    rw [found]
    rfl
  simp only [closedPhase, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at live
  unfold leavesVia routeReturn at h
  dsimp only at h
  split at h
  · exact absurd (by assumption) l.twelve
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
    (fuel : Nat) (flat : Flat f.body) {t : Tree} (stands : stmtAt f.body pt.pos = some t) :
    Inner f pt (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hNext : Aims f pt next := aims_follow _
  have hResume : Aims f pt resume := aims_resume hNext
  have hAgain : Aims f pt again := aims_own rfl
  have hEdge : ∀ (k : Nat) q acts call owns, Aims f pt q → (∀ c, call = some c → Opening.Closed c.after) →
      Inner f pt (edge k q acts call owns) := fun _ _ _ _ _ h h' => mkEdge_inner flat h h'
  have hWith : ∀ est (k : Nat) q dc after, Aims f pt q → Opening.Closed after →
      Inner f pt (callEdgeWith est k q dc after) := by
    intro est k q dc after h h'
    simp only [callEdgeWith]
    split
    · exact mkEdge_inner flat h fun _ e => by cases e; exact h'
    · exact inner_nil
  have hCall : ∀ (k : Nat) q dc after, Aims f pt q → Opening.Closed after →
      Inner f pt (callEdge k q dc after) := fun k q dc after h h' => hWith [] k q dc after h h'
  have hOnEdge : ∀ est (k : Nat), Aims f pt (onEdge est k) := by
    intro est k
    simp only [onEdge]
    exact aims_target aims_test
  have hBranches : ∀ acts c, Inner f pt (branches acts c) := fun acts c =>
    inner_append (hEdge _ _ _ _ _ (hOnEdge _ _) fun _ => no_call) (hEdge _ _ _ _ _ (hOnEdge _ _) fun _ => no_call)
  have hSteps : ∀ after v m, Opening.Closed after → HoldsClosed m → ∀ y ∈ armSteps after v m, Opening.Closed y.1 := by
    intro after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))}, (Gives o fun ys => ∀ y ∈ ys, Opening.Closed y.1) →
        ∀ y ∈ o.getD [], Opening.Closed y.1 := by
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
  have hArms : ∀ acts after v m, Inner f pt (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact inner_zip fun ⟨steps, est⟩ _ k => mkEdge_inner flat (hOnEdge _ _) fun _ => no_call
  have hReturned : ∀ x ∈ returned, Aims f pt (some x.1) ∧ Opening.Closed x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    refine ⟨fun a l r e => ?_, ?_⟩
    · obtain rfl := leavesVia_twelve l via
      exact aims_own rfl a l r e
    · dsimp only
      split
      · exact closed_map fun _ => rfl
      · exact closed_nil
  have hSucceeded : ∀ v, Opening.Closed (succeeded v) := fun v => closed_flat fun x _ =>
    closed_cons rfl (closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl
      (closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl closed_nil))))
  have hFailed : ∀ v, Opening.Closed (failed v) := by
    intro v
    simp only [failed]
    refine closed_cons rfl ?_
    cases failure with
    | none => exact closed_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl (closed_cons rfl (closed_cons rfl closed_nil)))
  have hEnding : ∀ (k : Nat) acts call, (∀ c, call = some c → Opening.Closed c.after) → Inner f pt (ending k acts call) := by
    intro k acts call h e he
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    exact ⟨fun no => (nomatch no), h⟩
  have hReturning : ∀ (k : Nat) acts, Inner f pt (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _ fun _ => no_call
    · exact inner_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx).1 fun _ => no_call
  have hReturningCall : ∀ (k : Nat) dc after, Opening.Closed after → Inner f pt (returningCall k dc after) := by
    intro k dc after h
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ fun _ e => by cases e; exact h
      · exact inner_nil
    · exact inner_flat fun x hx => hCall _ _ _ _ (hReturned x hx).1 (closed_append h (hReturned x hx).2)
  have hObject : ∀ q e name holder after, Aims f pt q → Inner f pt (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact inner_map (fun _ => ⟨rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h fun _ => no_call)
      · exact inner_nil
    · exact inner_nil
  have hStart : ∀ q e, Aims f pt q → Inner f pt (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · exact inner_map (fun _ => ⟨rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h fun _ => no_call)
    · exact inner_nil
  have hListed : ∀ acts, listed = some acts → Opening.Closed acts := by
    intro acts h
    simp only [listed] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    cases h
    refine closed_cons (opening_binder _ _ _ _ _) (closed_append (closed_flat fun ⟨_, _⟩ _ => ?_)
      (closed_cons rfl closed_nil))
    exact closed_cons rfl (closed_cons (opening_binder _ _ _ _ _) closed_nil)
  have hUpdate : ∀ {dc : DeclaredCall σ} {param : String} {place : Tree} {ver : String} {acts : List (Act σ)} {info : CallInfo σ}
      {put : Act σ}, updateActs rd fuel dc param place nm (nm0 "result") (nm0 "call") ver = some (acts, info, put) →
      ∀ c : SymCall σ, some { info, after := [put] } = some c → Opening.Closed c.after := by
    intro dc param place ver acts info put h c e
    cases e
    exact closed_rootless (rootless_one (RootTypes.update_rootless h).2)
  have hApart : ∀ es, apart = some es → Inner f pt es := by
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
  have hDiscarding : ∀ c, Aims f pt (discarding c) := by
    intro c a l r h
    simp only [discarding] at h
    obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, .inr l.around⟩
  have hOr : ∀ c, Aims f pt ((discarding c).orElse fun _ => resume) := by
    intro c
    cases eq : discarding c with
    | none => exact hResume
    | some r =>
      have := hDiscarding c
      rw [eq] at this
      exact this
  have hAlone : ∀ dc c, Aims f pt (alone dc c) := by
    intro dc c
    simp only [alone]
    split
    · exact hOr _
    · exact aims_own rfl
    · exact hNext
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned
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
      | exact hListed _ rfl
      | with_reducible exact fun _ => no_call
      | with_reducible exact hUpdate (by assumption)
      | with_reducible exact closed_rootless (target_rootless (by assumption))
      | with_reducible exact hNext
      | with_reducible exact hResume
      | with_reducible exact hAgain
      | with_reducible exact hOnEdge _ _
      | with_reducible exact hAlone _ _
      | with_reducible exact hOr _
      | with_reducible exact aims_none
      | (unfold heldAtTransfer; exact closed_map fun ⟨_, _⟩ => rfl)
      | with_reducible exact aims_follow _
      | with_reducible exact aims_enter _ _
      | with_reducible exact aims_join _ _ _
      | exact aims_beside stands _
      | exact aims_own (by decide)
      | exact aims_resume (aims_follow _)
      | exact fun a l r e => aims_enter _ _ a l r ((by assumption : _ = some _).trans e)
      | exact closed_rootless (rootless_one (RootTypes.update_rootless (by assumption)).2)
      | exact fun _ _ _ e => by
          cases e
          exact fits_plain (.inr (.inl ⟨.inr (.inr (.inl rfl)), (enclosingLoop_around (by assumption)).2.2.2⟩))
      | exact fun _ e => by
          cases e
          exact closed_cons (opening_binder _ _ _ _ _) closed_nil
      | (intro a l r e
         obtain ⟨⟨_, _⟩, _, e⟩ := Option.bind_eq_some_iff.1 e
         exact aims_follow _ a l r e)
      | exact inner_zip fun ⟨_, _⟩ there _ => hWith _ _ _ _ _ (hOnEdge _ _)
          (hSteps _ _ _ closed_nil (value_holds _ _ _) _ there)
      | with_reducible refine hEnding _ _ _ ?_
      | with_reducible refine hReturningCall _ _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hStart _ _ ?_
      | with_reducible refine hCall _ _ _ _ ?_ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_
      | with_reducible refine inner_append ?_ ?_
      | exact closed_cons (opening_binder _ _ _ _ _) closed_nil
      | exact closed_cons rfl closed_nil
      | split
      | (dsimp only)
  all_goals exact fun _ l => absurd at_ l.twelve

theorem listEdges_inside (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) (flat : Flat f.body) :
    Inner f pt (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Opening.Closed leaves → Inner f pt (value rd e leaves) := by
    intro rd e leaves closed
    have dest : Aims f pt (some ((pt.pos, afterListed es.length i), [])) := aims_own (by
      unfold afterListed
      split
      · simp only [closedPhase, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      · rfl)
    have made : ∀ acts owns, Inner f pt
        (mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns) :=
      fun acts owns => mkEdge_inner flat dest fun _ => no_call
    simp only [value]
    split
    · split
      · exact mkEdge_inner flat dest fun _ eq => by cases eq; exact closed
      · exact inner_nil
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
    · exact hValue _ _ _ closed_nil
    · split
      · exact hValue _ _ _ (closed_map fun _ => rfl)
      · split
        · exact mkEdge_inner flat (aims_own (by simp only [closedPhase, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega))
            fun _ => no_call
        · exact inner_nil

/-! ## The edges of a point -/

/-- An edge from inside an atomic statement's block that goes on arrives where the
statement is open, but at a completion; and the acts that take the result of any
edge's call open no state. -/
theorem symEdges_inside (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (flat : Flat f.body) :
    Inner f pt (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact inner_nil
  · rename_i s0 at'
    dsimp only
    split
    · exact listEdges_inside _ _ _ _ _ _ _ _ flat
    · split
      · exact stmtEdges_inside _ _ _ _ _ _ flat at'
      · rename_i m moved
        split
        · split
          · intro e he
            obtain rfl := List.mem_singleton.1 he
            exact ⟨fun _ _ l => ⟨rfl, .inl l.around⟩, fun _ => no_call⟩
          · exact inner_nil
        · split
          · intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            have inner := stmtEdges_inside (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt
              { names := m.names pt.pos ++ scopeAt f pt.pos, referent := referentAt f pt.pos,
                place := selectedReferent (prm.storage src) f pt.pos, litTy := sp.litTy,
                exprTy := fun e => sp.exprTy f pt.pos (m.written e),
                measure := measured? prm src, key := prm.key src, storage := prm.storage src,
                fixed := knownReference f }
              (s0.stmt.tokens.length * 4 + 8) flat at' e0 mem
            split
            · rename_i c called
              refine ⟨fun no a l => inner.1 no a ⟨l.around, rfl, show (0 : Nat) ≠ 12 by decide⟩, fun c' e => ?_⟩
              cases e
              exact closed_append (inner.2 c called) (closed_map fun _ => rfl)
            · rename_i called
              exact ⟨fun no a l => inner.1 no a ⟨l.around, rfl, show (0 : Nat) ≠ 12 by decide⟩, fun c e => by
                rw [show e0.call = some c from e] at called
                cases called⟩
          · exact stmtEdges_inside _ _ _ _ _ _ flat at'

/-! ## The edges that complete an atomic statement -/

/-- An edge that lets the root `r` leave the state, by acts that let roots leave and
do nothing else. -/
structure Lets (r : String) (e : SymEdge σ) : Prop where
  call : e.call = none
  acts : ∃ left, e.acts = RootTypes.leaving left ∧ r ∈ left

theorem mkEdge_lets {established : List String} {k : Nat} {q : Option Arrival} {bs : List (String × String)}
    {owns : List (String × String)} : ∀ e ∈ mkEdge (σ := σ) f pt established k q
      (bs.map fun b => .leave (referentName b.2)) none owns, ∀ b ∈ bs, Lets (referentName b.2) e := by
  intro e he b mem
  obtain ⟨_, _, _, _, _, left, none_, _⟩ := mkEdge_is he
  refine ⟨(none_ rfl).1, (bs.map fun b => referentName b.2) ++ left, ?_,
    List.mem_append_left _ (List.mem_map.2 ⟨b, mem, rfl⟩)⟩
  rw [(none_ rfl).2]
  simp [RootTypes.leaving, Function.comp_def]

/-- The root of the object of the atomic statement at a position, named by what the
statement binds it to. -/
def rootOf (a : SPos) (x : String) : String := (openedAt a x).1

/-- The completion of a statement on its way out of an atomic statement's block lets
the root of that statement's object leave. -/
theorem stmtEdges_twelve {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s : Tree} {rd : ActReads σ}
    {fuel : Nat} (twelve : pt.phase = 12) : ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, ∃ b t,
      atomicAround f.body pt.pos = some b ∧ stmtAt f.body b = some t ∧
        ∀ x target, (x, target) ∈ atomicTargets t.stmt → Lets (rootOf b x) e := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at twelve ⊢
  subst twelve
  intro e he
  have early : (leavePhase 0 ≤ 12) = False := eq_false (by decide)
  simp only [stmtEdges, early, ↓reduceIte] at he
  split at he
  · rename_i b bs found
    obtain ⟨c, around, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨t, stands, same⟩ := Option.map_eq_some_iff.1 found
    refine ⟨c, t, around, stands, fun x target mem => ?_⟩
    apply mkEdge_lets (bs := b :: bs) e he (x, binderName x (c ++ [0]))
    rw [← same]
    exact List.mem_map.2 ⟨(x, target), mem, rfl⟩
  · cases he

theorem symEdges_twelve {prm : RowParams} {sp : SourceStateParams σ} {src : Source} (twelve : pt.phase = 12) :
    ∀ e ∈ symEdgesOf prm sp src f pt, ∃ b t,
      atomicAround f.body pt.pos = some b ∧ stmtAt f.body b = some t ∧
        ∀ x target, (x, target) ∈ atomicTargets t.stmt → Lets (rootOf b x) e := by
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
    ∀ e ∈ symEdgesOf prm sp src f pt, ∀ x target, (x, target) ∈ atomicTargets s0.stmt → Lets (rootOf pt.pos x) e := by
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
  · rename_i b bs targets
    intro x target mem
    apply mkEdge_lets (bs := b :: bs) e he (x, binderName x (pos ++ [0]))
    rw [← targets]
    exact List.mem_map.2 ⟨(x, target), mem, rfl⟩
  · cases he

/-- The states an atomic statement names stay roots over the call of its guard, the
test of what it returned, and the way into the block. -/
theorem symEdges_held {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (held : pt.phase = 2 ∨ pt.phase = 3) (kind : s0.stmt.prod = "atomic_stmt") :
    ∀ e ∈ symEdgesOf prm sp src f pt, Open f.body pt.pos e.dst.pos e.dst.phase := by
  have atomic : AtomicAt f.body pt.pos := by
    unfold AtomicAt prodAt
    rw [stands, Option.map_some, kind]
  intro e he
  have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [symEdgesOf, stands, listed, Opening.whole_atomic kind] at he
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at held stands atomic he ⊢
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  rcases held with rfl | rfl
  · have early : (leavePhase 0 ≤ 2) = False := eq_false (by decide)
    simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
    split at he
    · split at he
      · obtain ⟨r, found, at1, at2, _⟩ := mkEdge_is he
        cases found
        rw [Formed.stays_here stands] at at1 at2
        rw [at1, at2]
        exact ⟨rfl, .inr ⟨rfl, .inr (.inl rfl), atomic⟩⟩
      · cases he
    · cases he
  · have early : (leavePhase 0 ≤ 3) = False := eq_false (by decide)
    simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
    split at he
    · obtain ⟨entry, enters, at1, at2, _⟩ := mkEdge_is he
      have stays : throughCompletion f.body pos 3 entry = entry := by
        unfold throughCompletion
        rw [OwedJoins.enter_stays stands enters]
        rfl
      dsimp only at at1 at2
      rw [stays] at at1 at2
      rw [at1, at2]
      exact enter_inside stands (.inr ⟨rfl, atomic⟩) enters
    · cases he

/-! ## The edge of an atomic statement's first row -/

/-- The only acts of the bindings that open roots are those of their targets. -/
theorem binds_targets {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String}
    {s : Tree} {pos : SPos} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      (∀ y ∈ l, (y.1.2.1, y.1.1) ∈ atomicTargets s ∧ y.1.2.2 = binderName y.1.2.1 (pos ++ [0])) →
      ∀ act ∈ acts, opening act = false ∨ ∃ x target, (x, target) ∈ atomicTargets s ∧
        ∃ v ty ver, act = .atomic (rootOf pos x) v ty ver
  | [], _, h, _, _, mem => by
    rw [stateBinds] at h
    obtain rfl := Option.some.inj h
    cases mem
  | ((target, x, binder), i) :: rest, _, h, each, act, mem => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨member, eq⟩ := each _ List.mem_cons_self
    dsimp only at eq
    subst binder
    rcases List.mem_append.1 mem with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact .inr ⟨x, target, member, _, _, _, rfl⟩
      · exact .inl rfl
      · exact .inl (opening_binder _ _ _ _ _)
    · exact binds_targets rest hr (fun y hy => each y (List.mem_cons_of_mem _ hy)) act mem

/-- Earlier bindings can open states and declare names but cannot remove roots. -/
def BeforeBinding (act : Act σ) : Prop :=
  rooting act = false ∨ (∃ root v ty site, act = .atomic root v ty site) ∨
    ∃ x root v ver, act = .declare x root v ver

private theorem binding_part {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String}
    {x binder : String} {target : Tree} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      (target, x, binder) ∈ l.map Prod.fst →
      ∃ pre v ver more, acts = pre ++ .declare x binder v ver :: more ∧ ∀ a ∈ pre, BeforeBinding a
  | [], _, _, mem => by cases mem
  | ((t, y, name), i) :: rest, _, h, mem => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    rw [List.map_cons] at mem
    rcases List.mem_cons.mp mem with same | mem
    · change (target, x, binder) = (t, y, name) at same
      cases same
      refine ⟨[_, _], _, _, more, rfl, fun a ha => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
      · exact .inl rfl
    · obtain ⟨pre, v, ver, tail, eq, before⟩ := binding_part rest hr mem
      rw [eq, ← List.append_assoc]
      refine ⟨_, v, ver, tail, rfl, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with head | behind
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
        rcases head with rfl | rfl | rfl
        · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
        · exact .inl rfl
        · exact .inr (.inr ⟨_, _, _, _, rfl⟩)
      · exact before a behind

/-- The first edge enters the block and declares each target's binding. -/
theorem symEdges_first {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (phase : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt") :
    ∀ e ∈ symEdgesOf prm sp src f pt, e.call = none ∧ (∀ a, Around f.body a pt.pos ∨ a = pt.pos →
        Open f.body a e.dst.pos e.dst.phase) ∧
      (∀ act ∈ e.acts, opening act = false ∨ ∃ x target, (x, target) ∈ atomicTargets s0.stmt ∧
        ∃ v ty ver, act = .atomic (rootOf pt.pos x) v ty ver) ∧
      ∀ x target, (x, target) ∈ atomicTargets s0.stmt →
        ∃ pre v ver more, e.acts = pre ++ .declare x (binderName x (pt.pos ++ [0])) v ver :: more ∧
          ∀ act ∈ pre, BeforeBinding act := by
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
  · split at he
    · rename_i b bs handles binds entry _ read made enters
      obtain ⟨r, found, at1, at2, _, left, none_, _⟩ := mkEdge_is he
      cases found
      rw [Formed.stays_here stands] at at1 at2
      have quiet := RootTypes.reads_rootless _ read
      refine ⟨(none_ rfl).1, fun a around => ?_, fun act mem => ?_, fun x target targets => ?_⟩
      · rw [at1, at2]
        refine ⟨rfl, around.imp id fun e => ⟨e, .inl rfl, e ▸ atomic⟩⟩
      · rw [(none_ rfl).2] at mem
        simp only [List.mem_append] at mem
        rcases mem with (mem | mem) | mem
        · exact .inl (closed_rootless quiet act mem)
        · refine binds_targets _ made (fun y hy => ?_) act mem
          exact RootTypes.bound_target (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy))
        · exact .inl (closed_leaving left act mem)
      · obtain ⟨pre, v, ver, tail, eq, before⟩ := binding_part (x := x) (target := target)
          (binder := binderName x (pos ++ [0])) _ made (by
            rw [List.zipIdx_map_fst, atomicBindings, List.zip_map']
            exact List.mem_map.mpr ⟨(x, target), targets, rfl⟩)
        refine ⟨handles ++ pre, v, ver, tail ++ RootTypes.leaving left,
          (none_ rfl).2.trans ?_, fun act mem => ?_⟩
        · rw [eq]
          simp
        · exact (List.mem_append.mp mem).elim (fun h => .inl (quiet act h)) (before act)
    · cases he
  split at he
  · rename_i b bs handles binds gs entry _ read made guard_ enters
    obtain ⟨r, found, at1, at2, _, left, none_, _⟩ := mkEdge_is he
    cases found
    have stays : throughCompletion f.body pos 0 entry = entry := by
      unfold throughCompletion
      rw [OwedJoins.enter_stays stands enters]
      rfl
    dsimp only at at1 at2
    rw [stays] at at1 at2
    have quiet := RootTypes.reads_rootless _ read
    refine ⟨(none_ rfl).1, fun a around => ?_, fun act mem => ?_, fun x target targets => ?_⟩
    · rw [at1, at2]
      exact enter_inside stands (around.imp_right fun e => ⟨e, e ▸ atomic⟩) enters
    · rw [(none_ rfl).2] at mem
      simp only [List.mem_append] at mem
      rcases mem with ((mem | mem) | mem) | mem
      · exact .inl (closed_rootless quiet act mem)
      · refine binds_targets _ made (fun y hy => ?_) act mem
        exact RootTypes.bound_target (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy))
      · refine .inl (Opening.gives_use (Q := Opening.Closed) guard_ ?_ act mem)
        split
        · exact gives_map (Q := fun x => Opening.Closed x.1) (fun ⟨_, _⟩ found => closed_rootless (expr_rootless found))
            fun ⟨_, _⟩ h => closed_append h (closed_cons rfl closed_nil)
        · exact gives_some closed_nil
      · exact .inl (closed_leaving left act mem)
    · obtain ⟨pre, v, ver, tail, eq, before⟩ := binding_part (x := x) (target := target)
        (binder := binderName x (pos ++ [0])) _ made (by
          rw [List.zipIdx_map_fst, atomicBindings, List.zip_map']
          exact List.mem_map.mpr ⟨(x, target), targets, rfl⟩)
      refine ⟨handles ++ pre, v, ver, tail ++ gs ++ RootTypes.leaving left,
        (none_ rfl).2.trans ?_, fun act mem => ?_⟩
      · rw [eq]
        simp
      · exact (List.mem_append.mp mem).elim (fun h => .inl (quiet act h)) (before act)
  · cases he

end Kernel.DescribeProof.AtomicPoints
