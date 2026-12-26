import Whitefoot.DescribeProof.Forms.Holding
import Whitefoot.DescribeProof.Forms.Plain
import Whitefoot.SyntaxProof.Select

/-!
# The point where a statement moves a part (part L8, #2122)

`partMove?` gives a statement that moves a part the bindings it ends and the
operands its first row holds. Each binding it ends has a held operand that
moves a part of it (`partMove_covers`), so the row takes from each owner before
the owner ends. `part_first` then says of the statement's point what
`hold_takes` says of its row: the row goes on by the point's one edge.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof DescribeProof.Formed

/-! ## The operands a part move holds -/

section Folds

variable {A B H : Type} {F : B × List H → A → B × List H}

theorem fold_grows (grow : ∀ st a, ∀ x ∈ st.2, x ∈ (F st a).2) :
    ∀ (l : List A) (st : B × List H), ∀ x ∈ st.2, x ∈ (l.foldl F st).2
  | [], _, _, mem => mem
  | a :: l, st, x, mem => fold_grows grow l (F st a) x (grow st a x mem)

/-- What each step of a fold puts in its list is there at the end. -/
theorem fold_meets (grow : ∀ st a, ∀ x ∈ st.2, x ∈ (F st a).2) {Q : A → List H → Prop}
    (mono : ∀ a (h h' : List H), (∀ x ∈ h, x ∈ h') → Q a h → Q a h') (meets : ∀ st a, Q a (F st a).2) :
    ∀ (l : List A) (st : B × List H), ∀ a ∈ l, Q a (l.foldl F st).2
  | a :: l, st, b, mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · exact mono _ _ _ (fold_grows grow l (F st b)) (meets st b)
    · exact fold_meets grow mono meets l (F st a) b mem

end Folds

theorem moved_kids {a : Tree} {y : String} (moved : movedPart? a = some y) :
    ∃ w q x steps, a.kids = [.leaf w, .node q (.node "pbase" [.leaf x] :: steps)] ∧ x.text = y ∧
      steps.isEmpty = false ∧ steps.any isReferentStep = false := by
  unfold movedPart? at moved
  split at moved
  · next w q x steps kids =>
    split at moved
    · cases moved
    · next no =>
      cases moved
      rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at no
      exact ⟨w, q, x, steps, kids, rfl, no.1, no.2⟩
  · cases moved

section Operands

variable {scope : List (String × String)} {ended : List String}

theorem holdAtom_grows {held : List (String × Tree)} {a : Tree} :
    ∀ x ∈ held, x ∈ (holdAtom scope ended held a).2 := by
  intro x mem
  unfold holdAtom
  split
  · exact mem
  · exact List.mem_append_left _ mem

theorem holdStep_grows {st : List Tree × List (String × Tree)} {step : Tree} : ∀ x ∈ st.2,
    x ∈ (match st, step with
      | (done, held), step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := holdAtom scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := holdAtom scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held) : List Tree × List (String × Tree)).2 := by
  intro x mem
  obtain ⟨done, held⟩ := st
  dsimp only at mem ⊢
  split
  · next bracket ks rest kids =>
    have one := holdAtom_grows (scope := scope) (ended := ended) (a := .node "atom" ks) x mem
    revert one
    generalize holdAtom scope ended held (.node "atom" ks) = first
    obtain ⟨offset, held₁⟩ := first
    intro one
    dsimp only at one ⊢
    split
    · next dots hi close =>
      have two := holdAtom_grows (scope := scope) (ended := ended) (a := hi) x one
      revert two
      generalize holdAtom scope ended held₁ hi = second
      obtain ⟨upper, held₂⟩ := second
      exact fun two => two
    · exact one
  · exact mem

theorem holdOperand_grows {held : List (String × Tree)} {a : Tree} :
    ∀ x ∈ held, x ∈ (holdOperand scope ended held a).2 := by
  intro x mem
  unfold holdOperand
  split
  · next amp base steps kids =>
    exact fold_grows (fun st step => holdStep_grows (scope := scope) (ended := ended)) steps ([], held) x mem
  · exact holdAtom_grows x mem

/-- An operand that moves a part is held. -/
theorem holdOperand_moved {held : List (String × Tree)} {a : Tree} {y : String} (moved : movedPart? a = some y) :
    ∃ x ∈ (holdOperand scope ended held a).2, x.2 = a := by
  obtain ⟨w, q, t, steps, kids, _, some_, _⟩ := moved_kids moved
  have short : outlives scope ended a = false := by
    unfold outlives
    rw [kids]
    cases steps with
    | nil => cases some_
    | cons s rest =>
      dsimp only
      split
      all_goals first
        | rfl
        | (exfalso; simp_all; done)
  have atom : holdAtom scope ended held a =
      (moveOf s!"#held{held.length}", held ++ [(s!"#held{held.length}", a)]) := by
    unfold holdAtom
    rw [short] <;> rfl
  unfold holdOperand
  split
  · next amp base steps' borrow =>
    rw [kids] at borrow
    cases borrow
  · rw [atom]
    exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩

end Operands

variable {scope : List (String × String)}

/-- Each binding a part move ends has a held operand that moves a part of
it. -/
theorem partMove_covers {s : Tree} {move : PartMove} (moves : partMove? scope s = some move)
    (one : updateOperands s = 0 ∨ (rowExprs s).length ≤ 1) :
    ∀ c ∈ move.ended, ∃ x ∈ move.held, ∃ y, movedPart? x.2 = some y ∧ scope.lookup y = some c := by
  intro c mem
  have from_ : c ∈ endedOwners scope s → ∃ e ∈ rowExprs s, ∃ a ∈ (operandsOf e).drop (updateOperands s),
      ∃ y, movedPart? a = some y ∧ scope.lookup y = some c := by
    intro mem
    unfold endedOwners at mem
    obtain ⟨y, there, look⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 mem)
    obtain ⟨a, there, moved⟩ := List.mem_filterMap.1 there
    rcases one with none_ | short
    · rw [none_, List.drop_zero] at there
      obtain ⟨e, inside, there⟩ := List.mem_flatMap.1 there
      exact ⟨e, inside, a, by rw [none_, List.drop_zero]; exact there, y, moved, look⟩
    · cases rows : rowExprs s with
      | nil =>
        rw [rows] at there
        simp at there
      | cons e rest =>
        rw [rows] at short there
        have : rest = [] := List.length_eq_zero_iff.1 (by simp at short; exact short)
        subst this
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at there
        exact ⟨e, List.mem_cons_self, a, there, y, moved, look⟩
  unfold partMove? at moves
  generalize same : endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    subst moves
    obtain ⟨e, inside, a, there, y, moved, look⟩ := from_ (by rw [same]; exact mem)
    let inner : List Tree × List (String × Tree) → Tree → List Tree × List (String × Tree) :=
      fun (done, held) a =>
        let (a', held) := holdOperand scope (owner :: owners) held a
        (done ++ [a'], held)
    let outer : List Tree × List (String × Tree) → Tree → List Tree × List (String × Tree) := fun (done, held) e =>
      let ops := operandsOf e
      let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held)) inner
      (done ++ [withOperands e ops'], held)
    have grows : ∀ st a, ∀ x ∈ st.2, x ∈ (inner st a).2 := fun st a x mem =>
      holdOperand_grows (scope := scope) (ended := owner :: owners) x mem
    have found : ∃ x ∈ ((rowExprs s).foldl outer ([], [])).2, x.2 = a :=
      fold_meets (F := outer)
        (Q := fun e held => ∀ a ∈ (operandsOf e).drop (updateOperands s), ∀ y, movedPart? a = some y →
          ∃ x ∈ held, x.2 = a)
        (fun st e x mem => fold_grows (F := inner) grows ((operandsOf e).drop (updateOperands s))
          ((operandsOf e).take (updateOperands s), st.2) x mem)
        (fun e h h' more has a there y moved => by
          obtain ⟨x, mem, eq⟩ := has a there y moved
          exact ⟨x, more x mem, eq⟩)
        (fun st e => fold_meets (F := inner) (Q := fun a held => ∀ y, movedPart? a = some y → ∃ x ∈ held, x.2 = a)
          grows
          (fun a h h' more has y moved => by
            obtain ⟨x, mem, eq⟩ := has y moved
            exact ⟨x, more x mem, eq⟩)
          (fun st a y moved => holdOperand_moved (scope := scope) (ended := owner :: owners) moved)
          ((operandsOf e).drop (updateOperands s)) ((operandsOf e).take (updateOperands s), st.2))
        (rowExprs s) ([], []) e inside a there y moved
    obtain ⟨x, held, eq⟩ := found
    exact ⟨x, held, y, by rw [eq]; exact moved, look⟩

/-- A part move ends a binding, each of its owners once, and each is one the
statement names. -/
theorem partMove_ended {s : Tree} {move : PartMove} (moves : partMove? scope s = some move) :
    move.ended ≠ [] ∧ move.ended.Nodup ∧ ∀ c ∈ move.ended, ∃ y, scope.lookup y = some c := by
  have all : endedOwners scope s = move.ended ∧ move.ended ≠ [] := by
    unfold partMove? at moves
    generalize endedOwners scope s = ended at moves
    cases ended with
    | nil => cases moves
    | cons owner owners =>
      have moves := Option.some.inj moves
      subst moves
      exact ⟨rfl, List.cons_ne_nil _ _⟩
  refine ⟨all.2, all.1 ▸ nodup_eraseDups _ _ (Nat.le_refl _), fun c mem => ?_⟩
  rw [← all.1] at mem
  unfold endedOwners at mem
  obtain ⟨y, _, look⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 mem)
  exact ⟨y, look⟩

/-! ## What a part move's operands are read as -/

/-- What the source gives of the operands a part move holds at a position. Each
is an atom the reading types there. One that moves a part moves it from a
binding the statement ends, by a place no range step is in. -/
structure HeldRead (fn : SourceFn) (pos : SPos) (scope : List (String × String)) (move : PartMove) : Prop where
  typed : ∀ x ∈ move.held, (∃ ks, x.2 = .node "atom" ks) ∧ (pos, atomExpr (heldAtom x.2)) ∈ typedExprs fn
  parts : ∀ x ∈ move.held, ∀ w q y steps, x.2.kids = [.leaf w, .node q (.node "pbase" [.leaf y] :: steps)] →
    (movedPart? x.2).isSome = true → q = "place" ∧ (∀ s ∈ steps, hasNode s.kids "range_tail" = false) ∧
      ∃ c ∈ move.ended, scope.lookup y.text = some c

section Points

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

theorem HeldRead.atom {pos : SPos} {rd : ActReads (R.setting src)} (h : HeldRead fn pos rd.names move) :
    ∀ x ∈ move.held, HeldAtom fn pos rd id move.ended x.2 := by
  rintro ⟨z, a⟩ mem
  obtain ⟨⟨ks, eq⟩, typed⟩ := h.typed _ mem
  dsimp only at eq typed ⊢
  subst eq
  cases moved : movedPart? (.node "atom" ks) with
  | none =>
    have same : heldAtom (.node "atom" ks) = .node "atom" ks := by
      unfold heldAtom
      rw [moved] <;> rfl
    rw [same] at typed
    exact .value ks moved typed
  | some y =>
    obtain ⟨w, q, t, steps, kids, _, some_, owned⟩ := moved_kids moved
    obtain ⟨rfl, bare, c, inside, look⟩ := h.parts _ mem w q t steps kids (by rw [moved]; rfl)
    have kids : ks = [.leaf w, .node "place" (.node "pbase" [.leaf t] :: steps)] := kids
    subst kids
    refine .part "atom" w t steps c some_ owned bare look inside (.inl ?_)
    have same : heldAtom (.node "atom" [.leaf w, .node "place" (.node "pbase" [.leaf t] :: steps)]) =
        .node "atom" [.node "place" (.node "pbase" [.leaf t] :: steps)] := by
      unfold heldAtom
      rw [moved] <;> rfl
    rw [same] at typed
    exact typed

section Plains

variable {σ : StateSetting}

theorem holding_plain {act : Act σ} (h : holding act = true) : lets act = false := by
  cases act <;> first | rfl | cases h

theorem held_holding {rd : ActReads σ} {fuel : Nat} {pos : SPos} {nm : String → String} :
    ∀ (ops : List (String × Tree)) {holds : List (List (Act σ))}, ops.mapM (heldActs rd fuel pos nm) = some holds →
      ∀ act ∈ holds.flatten, holding act = true
  | [], holds, gives => by
    have none_ : holds = [] := by simpa using gives.symm
    subst none_
    exact fun _ mem => nomatch mem
  | (x, a) :: ops, holds, gives => by
    obtain ⟨one, more, rfl, first, others⟩ := DomainAtom.mapM_cons_some gives
    obtain ⟨as, v, atom, rfl, _⟩ := heldActs_some first
    intro act mem
    rw [List.flatten_cons] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · exact holding_eats (atom_eats atom) act mem
      · rw [List.mem_singleton.1 mem] <;> rfl
    · exact held_holding ops others act mem

/-- The acts of a part move's first row let nothing leave. -/
theorem partMoveActs_plain {rd : ActReads σ} {fuel : Nat} {pos : SPos} {move : PartMove} {nm : String → String}
    {acts : List (Act σ)} (gives : partMoveActs rd fuel pos move nm = some acts) : Plain acts := by
  obtain ⟨holds, held, rfl⟩ := partMoveActs_some gives
  intro act mem
  rcases List.mem_append.1 mem with mem | mem
  · exact holding_plain (held_holding _ held act mem)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl

end Plains

/-- The statement itself is one a point's row reads. -/
theorem base_reads {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {pt : SourcePt}
    (stands : stmtAt fn.body pt.pos = some s0) :
    (s0.stmt, actReads prm sp src fn pt, s0.stmt.tokens.length * 4 + 8, pt.pos, id) ∈ rowReads prm sp src fn pt := by
  unfold rowReads
  rw [stands]
  exact List.mem_append_left _ List.mem_cons_self

/-- A strand that stands at a row reads a statement of the row there. -/
theorem Here.atReads (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env) (expressions : ExpressionsTake R src env m prior)
    (writes : WritesTake R src env m prior) {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} (reads : (stmt, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    AtReads R src env m prior s f st0 strand fn stmt rd fuel written where
  ready := h.ready
  at_ := h.at_
  fn_ := h.fn_
  plain := h.reach_plain
  laws := premises.laws
  wellFormed := h.wellFormed
  formed := fun acts after mem => by
    have all := h.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  expressions := expressions
  writes := writes
  reads := reads

/-- The first row of a statement that moves a part goes on by the point's
edge. -/
theorem part_first (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env) (expressions : ExpressionsTake R src env m prior)
    (writes : WritesTake R src env m prior) (recording : m.record = true)
    (row : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store)
    (places : ∀ n, n + 1 = s0.stmt.tokens.length * 4 + 8 → PlacesAt R src m prior s f strand fn
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) id n)
    (held : HeldRead fn f.point.pos (scopeAt fn f.point.pos) move)
    (one : updateOperands s0.stmt = 0 ∨ (rowExprs s0.stmt).length ≤ 1)
    (plain : ∀ c ∈ move.ended, st0.formal? c = none)
    (placed : ∀ r ∈ st0.roots, ∀ q, (R.reading src m prior s f).place r.1 = some q → ∀ held,
      m.store.get? q = some held → held.targets.isNone = false → q.root = .binding f.readAct r.1)
    (logged : ExitHistory.Logged m.store (rowTrace m s [])) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info h.stands
  obtain ⟨some_, coded, _⟩ := h.listed premises.accepts premises.reads
    (match_arms premises.reads h.mem h.stands)
  have holds : Code.rowAt (R.code src) f.point f.act =
      holdRow (fun q _ => q) (R.params src) (R.source src) f.point f.readAct pi move afterPartMove := by
    rw [row, ← h.own]
    unfold sourceRowOf sourceRowWith
    simp only [h.caller, h.fn_, info, stmt, scope, listed, moves]
    exact ite_eq_left first
  have edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      match (R.params src).remaining f.point ([], 0) move.ended,
        partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
          (s0.stmt.tokens.length * 4 + 8) f.point.pos move fun tag => s!"{f.point.pos}.0 {tag}" with
      | some _, some acts =>
        [{ src := f.point, k := 0, dst := { f.point with phase := afterPartMove }, passed := [], acts }]
      | _, _ => [] := by
    have zero : (f.point.phase == 0) = true := beq_iff_eq.2 first
    unfold symEdgesOf
    simp only [h.stands, ← h.named, listed, moves, zero, ↓reduceIte]
    rfl
  rw [edges] at some_ coded
  cases remains0 : (R.params src).remaining f.point ([], 0) move.ended with
  | none =>
    rw [remains0] at some_
    exact absurd rfl some_
  | some left0 =>
    cases gives : partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
        (s0.stmt.tokens.length * 4 + 8) f.point.pos move fun tag => s!"{f.point.pos}.0 {tag}" with
    | none =>
      rw [remains0, gives] at some_
      exact absurd rfl some_
    | some acts =>
      rw [remains0, gives] at coded
      dsimp only at coded
      rw [remains0, gives] at edges
      dsimp only at edges
      rw [edges]
      have edge : OnEdge R src f st0 acts := by
        obtain ⟨acts', begins, mem⟩ := coded _ (List.mem_singleton.2 rfl)
        obtain ⟨after, eq⟩ := begins.1 acts [] (by simp) (partMoveActs_plain gives)
        exact ⟨after, eq ▸ mem⟩
      have stood := (Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand)
        premises.validity).ahead placed logged
      rw [holds] at stood ⊢
      cases remains : (R.params src).remaining f.point f.readAct move.ended with
      | none =>
        unfold holdRow
        rw [remains]
        exact does_outside fun owner => absurd owner (by decide +kernel)
      | some left =>
        obtain ⟨ends, distinct, scoped⟩ := partMove_ended moves
        have own : ∀ c ∈ move.ended, referentBinding c = none := fun c mem => by
          obtain ⟨y, look⟩ := scoped c mem
          exact (scopeAt_own (params_own premises.reads h.mem) f.point.pos (y, c) (StateProof.mem_of_lookup _ look)).1
        exact hold_takes (pi := pi) (pt := f.point) (second := afterPartMove)
          (h.atReads premises expressions writes (base_reads h.stands)) scope fuels
          recording premises.validity apart places remains (premises.reads.places.remains _ _ _ _ remains) gives ends
          distinct (HeldRead.atom held) (partMove_covers moves one) own plain edge h.along stood
          (List.mem_singleton.2 rfl) rfl rfl rfl rfl rfl

end Points

end FormsProof

end Kernel
