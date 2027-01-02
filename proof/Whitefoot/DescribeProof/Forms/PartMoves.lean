module

public import Whitefoot.DescribeProof.Forms.Holding
public import Whitefoot.DescribeProof.Forms.PartsTaken
public import Whitefoot.DescribeProof.Forms.Plain
public import Whitefoot.SyntaxProof.Select
public import Whitefoot.SyntaxProof.DeliveryTrees
public import Whitefoot.ConcurrencyProof.OwedEdges

/-!
# The point where a statement moves a part (part L8, #2122)

`partMove?` gives a statement that moves a part the bindings it ends and the
operands its first row holds. Each binding it ends has a held operand that
moves a part of it (`partMove_covers`), so the row takes from each owner before
the owner ends. `part_first` then says of the statement's point what
`hold_takes` says of its row: the row goes on by the point's one edge.
-/

@[expose] public section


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

theorem holdAs_grows {as : String → Tree} {held : List (String × Tree)} {a : Tree} :
    ∀ x ∈ held, x ∈ (holdAs as scope ended held a).2 := by
  intro x mem
  unfold holdAs
  split
  · exact mem
  · exact List.mem_append_left _ mem

theorem holdStep_grows {st : List Tree × List (String × Tree)} {step : Tree} : ∀ x ∈ st.2,
    x ∈ (match st, step with
      | (done, held), step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := holdAs readOf scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := holdAs readOf scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held) : List Tree × List (String × Tree)).2 := by
  intro x mem
  obtain ⟨done, held⟩ := st
  dsimp only at mem ⊢
  split
  · next bracket ks rest kids =>
    have one := holdAs_grows (as := readOf) (scope := scope) (ended := ended) (a := .node "atom" ks) x mem
    revert one
    generalize holdAs readOf scope ended held (.node "atom" ks) = first
    obtain ⟨offset, held₁⟩ := first
    intro one
    dsimp only at one ⊢
    split
    · next dots hi close =>
      have two := holdAs_grows (as := readOf) (scope := scope) (ended := ended) (a := hi) x one
      revert two
      generalize holdAs readOf scope ended held₁ hi = second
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
  · exact holdAs_grows x mem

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
  have atom : holdAs moveOf scope ended held a =
      (moveOf s!"#held{held.length}", held ++ [(s!"#held{held.length}", a)]) := by
    unfold holdAs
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
        have : rest = [] := by simpa using short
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
  refine ⟨all.2, all.1 ▸ SelectProof.nodup_eraseDups _ _ (Nat.le_refl _), fun c mem => ?_⟩
  rw [← all.1] at mem
  unfold endedOwners at mem
  obtain ⟨y, _, look⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 mem)
  exact ⟨y, look⟩

/-! ## The nodes of a return -/

/-- The statement at a position is a tree its records derive. -/
theorem statement_grown {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {fn : SourceFn} (mem : fn ∈ src.fns)
    {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0) : Grown s0.stmt := by
  obtain ⟨dks, rfl, shapes, _⟩ := fn_derived reads mem
  have whole : Grown (.node "fn_decl" dks) := by
    rintro p ks eq
    cases eq
    exact shapes
  exact (Grown.stmtAt (fun x inside => whole.firstBraced (List.mem_filter.1 inside).1) stands).stmt

theorem return_production : ∀ p ∈ grammar, p.name = "return_stmt" →
    ∀ q ∈ DeliveryProof.refsE p.rhs, q = "expr" := by decide +kernel

/-- Each node a return writes is an expression. -/
theorem return_kids {t : Tree} (grown : Grown t) (is : t.prod = "return_stmt") :
    ∀ k ∈ t.kids, k.prod = "expr" ∨ ∃ tok, k = .leaf tok := by
  obtain ⟨ks, eq⟩ := node_of_prod (n := t) (p := "return_stmt") (by decide) is
  have shapes := grown _ ks eq
  subst eq
  intro k mem
  cases k with
  | leaf tok => exact .inr ⟨tok, rfl⟩
  | node q cs =>
    refine .inl ?_
    cases shapes with
    | ref found inner =>
      obtain ⟨inside, named⟩ := DeliveryProof.production_mem found
      exact return_production _ inside named q (DeliveryProof.kid_ref inner mem)

theorem return_none {t : Tree} (grown : Grown t) (is : t.prod = "return_stmt") {q : String} (other : q ≠ "expr")
    (some_ : q ≠ "") : ∀ k ∈ t.kids, (k.prod == q) = false := by
  intro k mem
  refine beq_eq_false_iff_ne.2 fun eq => ?_
  rcases return_kids grown is k mem with expr | ⟨tok, rfl⟩
  · exact other (eq.symm.trans expr)
  · exact some_ eq.symm

/-- Only an in-place update keeps an owner whose part it moves, and it
evaluates one expression. -/
theorem update_rows {t : Tree} (grown : Grown t) : updateOperands t = 0 ∨ (rowExprs t).length ≤ 1 := by
  have single : ∀ o : Option Tree, o.toList.length ≤ 1 := fun o => by cases o <;> simp
  by_cases is : t.prod = "return_stmt"
  · refine .inl ?_
    have none_ : t.kids.find? (·.prod == "place") = none :=
      List.find?_eq_none.2 fun k mem => by
        rw [return_none grown is (by decide) (by decide) k mem]
        decide
    simp [updateOperands, isInPlaceUpdate, none_]
  · refine .inr ?_
    unfold rowExprs
    split
    · exact absurd (by assumption) is
    all_goals first
      | exact single _
      | exact Nat.zero_le _

/-! ## What a part move's operands are read as -/

/-- What the source gives of the operands a part move holds at a position. Each
is an atom the reading types there, and gives a type where it moves no part. One that moves a part moves it from a
binding the statement ends, by a place no range step is in. -/
structure HeldRead {σ : StateSetting} (fn : SourceFn) (pos : SPos) (rd : ActReads σ) (move : PartMove) : Prop where
  typed : ∀ x ∈ move.held, (∃ ks, x.2 = .node "atom" ks) ∧ (pos, atomExpr (heldAtom x.2)) ∈ typedExprs fn
  given : ∀ x ∈ move.held, movedPart? x.2 = none → (rd.exprTy (atomExpr x.2)).isSome = true
  parts : ∀ x ∈ move.held, ∀ w q y steps, x.2.kids = [.leaf w, .node q (.node "pbase" [.leaf y] :: steps)] →
    (movedPart? x.2).isSome = true → q = "place" ∧ (∀ s ∈ steps, hasNode s.kids "range_tail" = false) ∧
      ∃ c ∈ move.ended, rd.names.lookup y.text = some c

section Points

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

theorem HeldRead.atom {pos : SPos} {rd : ActReads (R.setting src)} (h : HeldRead fn pos rd move) :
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
    exact .value ks moved typed (h.given _ mem moved)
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

/-- The statement itself is one a point's row reads. -/
theorem base_reads {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {pt : SourcePt}
    (stands : stmtAt fn.body pt.pos = some s0) :
    (s0.stmt, actReads prm sp src fn pt, s0.stmt.tokens.length * 4 + 8, pt.pos, id) ∈ rowReads prm sp src fn pt := by
  unfold rowReads
  rw [stands]
  exact List.mem_append_left _ List.mem_cons_self

/-- A strand that stands at a row reads a statement of the row there. -/
theorem Here.atReads (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} (reads : (stmt, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written where
  ordinary := ordinary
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

/-- A row that holds a part move's operands goes on by the one edge its point
has. -/
theorem hold_point (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (borrows : ArgumentBorrowsPresent) (described : R.Described src env entryStart (m :: prior))
    {pi : PosInfo} {stmt : Tree} {second : Nat} (info : posInfo fn f.point.pos = some pi)
    (statement : HeldStatement (R.params src) (R.source src) f.point pi stmt)
    {index : Option Nat} (key : heldIndex (R.params src) (R.source src) f.point pi = index)
    (scope : pi.scope = scopeAt fn f.point.pos) (fuels : pi.fuel = s0.stmt.tokens.length * 4 + 8)
    (holds : Code.rowAt (R.code src) f.point f.act =
      holdRow (fun q _ => q) (R.params src) (R.source src) f.point f.readAct pi (move.saved index) second)
    (moves : partMove? (scopeAt fn f.point.pos) stmt = some move)
    (one : updateOperands stmt = 0 ∨ (rowExprs stmt).length ≤ 1)
    (coded : ∀ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, EdgeListed R src f st0 e)
    {nm : String → String} {acts : List (Act (R.setting src))}
    (gives : partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (s0.stmt.tokens.length * 4 + 8) f.point.pos (move.saved index) nm = some acts)
    (edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      [{ src := f.point, k := 0, dst := { f.point with phase := second }, passed := [], acts }])
    (held : ∀ {fuel : Nat} {nm : String → String} {acts : List (Act (R.setting src))},
      partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel f.point.pos (move.saved index) nm =
        some acts → OnEdge R src f st0 acts →
          HeldRead fn f.point.pos (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) move)
    (plain : ∀ c ∈ move.ended, st0.formal? c = none)
    (placed : ∀ r ∈ st0.roots, ∀ q, (R.reading src m prior s f).place r.1 = some q → ∀ held,
      m.store.get? q = some held → held.targets.isNone = false → q.root = .binding f.readAct r.1) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have reach := newest_reached so.execution
  have good := (row_runs (premises.runsAt free reach) h.ready h.at_).1
  have recording : m.record = true := ExitHistory.recording good
  have logged : ExitHistory.Logged m.store (tracedBy m s []) := by
    have same : tracedBy m s [] = m.trace := by
      unfold tracedBy Machine.emit
      rw [ite_eq_left recording]
      exact Creation.append_nil _ _ _
    rw [same]
    exact ExitHistory.recordedAt good
  have apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store := by
    refine operands_apart_row premises free reach h.ready h.at_ fun row u acc path => ?_
    refine (WholeWrites.upto h.reach_plain ?_ path).2
    rw [holds]
    exact WholeWrites.hold
  rw [edges] at coded ⊢
  have edge : OnEdge R src f st0 acts := by
    obtain ⟨acts', begins, _, mem⟩ := coded _ (List.mem_singleton.2 rfl)
    obtain ⟨after, eq⟩ := begins.1 acts [] (by simp) (partMoveActs_within gives).plain
    exact ⟨after, eq ▸ mem⟩
  have stood := (Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand)
    premises.validity).ahead placed logged
  rw [holds] at stood ⊢
  have ended : (move.saved index).ended = move.ended := rfl
  cases remains : (R.params src).remaining f.point f.readAct move.ended with
  | none =>
    unfold holdRow
    rw [ended, remains]
    exact does_outside fun owner => absurd owner (by decide +kernel)
  | some left =>
    obtain ⟨ends, distinct, named⟩ := partMove_ended moves
    have own : ∀ c ∈ move.ended, referentBinding c = none := fun c mem => by
      obtain ⟨y, look⟩ := named c mem
      exact (scopeAt_own (params_own premises.reads h.mem) f.point.pos (y, c) (StateProof.mem_of_lookup _ look)).1
    have presence : HeldBorrows R src m f strand (scopeAt fn f.point.pos) (s0.stmt.tokens.length * 4 + 8) f.point.pos
        (move.saved index).held (.finish (.scopeExit [] left ({ f.point with phase := second } : SourcePt))) := by
      refine held_operand_borrows borrows premises free so described h.ready h.at_ h.reach_plain
        ⟨fn, pi, stmt, move, h.fn_, info, statement, moves, scope, fuels, by rw [key]⟩ ?_ (.finish _ fun _ _ => rfl)
      rw [holds]
      unfold holdRow
      rw [ended, remains]
      dsimp only
      rw [scope, fuels]
      exact .entry
    have covers : ∀ c ∈ move.ended, ∃ y ∈ (move.saved index).held, ∃ x,
        movedPart? y.2 = some x ∧ (scopeAt fn f.point.pos).lookup x = some c := by
      intro c hc
      obtain ⟨x, hx, src_, part, look⟩ := partMove_covers moves one c hc
      obtain ⟨y, hy, same⟩ := PartMove.saved_mem index hx
      exact ⟨y, hy, src_, same.symm ▸ part, look⟩
    have atoms := HeldRead.atom (held gives edge)
    exact hold_takes (move := move.saved index) (pi := pi) (pt := f.point) (second := second)
      (h.atReads ordinary premises expressions writes (base_reads h.stands)) (fun _ _ => .plain) scope fuels
      recording premises.validity apart remains (premises.reads.places.remains _ _ _ _ remains) presence gives ends
      distinct (fun y hy => by
        obtain ⟨x, hx, same⟩ := PartMove.original_mem (m := move) (index := index) hy
        rw [← same]
        exact atoms x hx) covers own plain edge h.along stood
      (List.mem_singleton.2 rfl) rfl rfl rfl rfl ((partMoveActs_within gives).opens (roots := []) (by simp))

/-- The first row of a statement that moves a part goes on by the point's
edge. -/
theorem part_first (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (borrows : ArgumentBorrowsPresent) (described : R.Described src env entryStart (m :: prior))
    (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (held : ∀ {fuel : Nat} {nm : String → String} {acts : List (Act (R.setting src))},
      partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel f.point.pos move nm =
        some acts → OnEdge R src f st0 acts →
          HeldRead fn f.point.pos (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) move)
    (plain : ∀ c ∈ move.ended, st0.formal? c = none)
    (placed : ∀ r ∈ st0.roots, ∀ q, (R.reading src m prior s f).place r.1 = some q → ∀ held,
      m.store.get? q = some held → held.targets.isNone = false → q.root = .binding f.readAct r.1)
    (jumps : PlainJump R src m f strand) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  rcases h.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨ordinary, row⟩ | blocked
  rotate_left
  · exact blocked _ _
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info h.stands
  obtain ⟨some_, coded, _⟩ := h.listed premises.accepts premises.reads
  have holds : Code.rowAt (R.code src) f.point f.act =
      holdRow (fun q _ => q) (R.params src) (R.source src) f.point f.readAct pi move afterPartMove := by
    rw [row, ← h.own]
    unfold sourceRowOf sourceRowWith
    simp only [h.caller, h.fn_, info, stmt, scope, listed, statementMove_at_zero first listed, moves]
    exact ite_eq_left first
  have zero : (f.point.phase == 0) = true := beq_iff_eq.2 first
  cases remains : (R.params src).remaining f.point ([], 0) move.ended with
  | none =>
    refine absurd ?_ some_
    unfold symEdgesOf
    simp only [h.stands, ← h.named, listed, statementMove_at_zero first listed, moves, zero, remains, ↓reduceIte]
  | some left =>
    cases gives : partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
        (s0.stmt.tokens.length * 4 + 8) f.point.pos move fun tag => s!"{f.point.pos}.0 {tag}" with
    | none =>
      unfold actReads at gives
      refine absurd ?_ some_
      unfold symEdgesOf
      simp only [h.stands, ← h.named, listed, statementMove_at_zero first listed, moves, zero, remains, gives, ↓reduceIte]
    | some acts =>
      refine hold_point h ordinary premises expressions writes free so borrows described info
        (by unfold HeldStatement; rw [stmt, listed]; exact ⟨first, rfl⟩)
        (index := none) (by simp [heldIndex, stmt, listed]) scope fuels holds moves
        (update_rows (statement_grown premises.reads h.mem h.stands)) coded gives ?_
        (fun made on => held made on) plain placed
      unfold actReads at gives
      unfold symEdgesOf
      simp only [h.stands, ← h.named, listed, statementMove_at_zero first listed, moves, zero, remains, gives, ↓reduceIte]

/-! ## An expression of a result list that moves a part -/

/-- A stage of a result list is of a return, at phase 0 or a phase of its
own. -/
theorem stage_phase {prm : RowParams} {src : Source} {caller : String} {t : Tree} {ph i : Nat} {es : List Tree}
    {second : Bool} (stage : listStage? prm src caller t ph = some (es, i, second)) :
    t.prod = "return_stmt" ∧ (ph = 0 ∨ leavePhase 0 ≤ ph) := by
  rw [listStage_eq] at stage
  split at stage
  · next is =>
    refine ⟨beq_iff_eq.1 is, ?_⟩
    dsimp only at stage
    split at stage
    · split at stage
      · next zero => exact .inl zero
      · split at stage
        · next le => exact .inr le
        · cases stage
    · cases stage
  · cases stage

/-- The scope of a return is one at each phase of its result list. -/
theorem return_scope {pi : PosInfo} {pos : SPos} {ph : Nat} (info : posInfo fn pos = some pi)
    (is : pi.stmt.prod = "return_stmt") (grown : Grown pi.stmt) (phase : ph = 0 ∨ leavePhase 0 ≤ ph) :
    pointScopeBy posInfo fn pos ph = pi.here := by
  have form : valueForm? pi.stmt = none := by simp [valueForm?, is]
  have same : pi.stmt.stmt = pi.stmt := by
    unfold Tree.stmt
    split
    · next eq =>
      rw [eq] at is
      exact absurd is (by simp [Tree.prod])
    · rfl
  have arms : armsOf pi.stmt = [] := by
    unfold armsOf
    simp only [same, form, Option.getD_none]
    exact List.filter_eq_nil_iff.2 fun k mem => by
      rw [return_none grown is (by decide) (by decide) k mem]
      decide
  have binds : ∀ k q, boundIn pi.stmt k q = [] := by
    intro k q
    simp [boundIn, bindsIn, same, is, arms]
  unfold pointScopeBy
  rcases phase with rfl | le
  · simp [info, leavePhase]
  · simp [info, le, is, form, binds]

/-- An edge between two phases of a result list goes where it says, and no
binding leaves on it. -/
theorem stage_edge_with {σ : StateSetting} {pt : SourcePt} {pi : PosInfo} {ph : Nat} {acts : List (Act σ)}
    (caller : pt.caller = none) (stands : stmtAt fn.body pt.pos = some s0) (info : posInfo fn pt.pos = some pi)
    (is : pi.stmt.prod = "return_stmt") (grown : Grown pi.stmt) (from_ : pt.phase = 0 ∨ leavePhase 0 ≤ pt.phase)
    (to : ph = 17 ∨ leavePhase 0 ≤ ph) (call : Option (SymCall σ)) (owns : List (String × String)) :
    mkEdge fn pt [] 0 (some ((pt.pos, ph), [])) acts call owns =
      [{ src := pt, k := 0, dst := { pt with phase := ph }, passed := [], acts, call, owns }] := by
  have stays : leavesAtomic fn.body pt.pos pt.pos ph = false := by
    unfold leavesAtomic
    cases around : atomicAround fn.body pt.pos with
    | none => rfl
    | some a =>
      obtain ⟨_, c, some_, shape⟩ := OwedJoins.atomicAround_shape stands around
      have inside : inBlock (a ++ [0]) pt.pos = true := by
        cases c with
        | nil => exact absurd rfl some_
        | cons x rest =>
          have taken : pt.pos.take (a ++ [0]).length = a ++ [0] := by
            rw [shape, show a ++ 0 :: x :: rest = (a ++ [0]) ++ x :: rest by simp]
            exact List.take_left
          simp only [inBlock, taken, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
          rw [shape]
          simp
      simp [inside]
  have through : throughCompletion fn.body pt.pos pt.phase ((pt.pos, ph), []) = ((pt.pos, ph), []) := by
    simp [throughCompletion, stays]
  have form : valueForm? pi.stmt = none := by simp [valueForm?, is]
  have dest : pointScopeBy posInfo fn pt.pos ph = pi.here := by
    rcases to with rfl | le
    · have header : pi.header = pi.here := by
        obtain ⟨s1, there, eq⟩ := Option.map_eq_some_iff.1 info
        rw [← eq] at is ⊢
        change s1.stmt.prod = "return_stmt" at is
        change scopeOfPoint fn pt.pos 2 = scopeOfPoint fn pt.pos 0
        simp [scopeOfPoint, there, is]
      simp [pointScopeBy, leavePhase, info, header]
    · exact return_scope info is grown (.inr le)
  have late : 17 ≤ ph := by unfold leavePhase at to; omega
  have later : (ph == 0) = false := beq_eq_false_iff_ne.2 (by omega)
  have none_ : leavingRootsBy posInfo fn pt.pos pt.phase pt.pos ph [] = [] := by
    have own : (ph == 12) = false := beq_eq_false_iff_ne.2 (by omega)
    unfold leavingRootsBy
    simp [info, form, is, later, own, return_scope info is grown from_, dest]
  cases call <;> unfold mkEdge
  all_goals
    simp only [Option.map_some, through, Option.toList_some, List.map_cons, List.map_nil, none_, List.append_nil]
    cases pt
    obtain rfl := caller
    rfl

theorem stage_edge {σ : StateSetting} {pt : SourcePt} {pi : PosInfo} {ph : Nat} {acts : List (Act σ)}
    (caller : pt.caller = none) (stands : stmtAt fn.body pt.pos = some s0) (info : posInfo fn pt.pos = some pi)
    (is : pi.stmt.prod = "return_stmt") (grown : Grown pi.stmt) (from_ : pt.phase = 0 ∨ leavePhase 0 ≤ pt.phase)
    (to : ph = 17 ∨ leavePhase 0 ≤ ph) (owns : List (String × String)) :
    mkEdge fn pt [] 0 (some ((pt.pos, ph), [])) acts none owns =
      [{ src := pt, k := 0, dst := { pt with phase := ph }, passed := [], acts, owns }] :=
  stage_edge_with caller stands info is grown from_ to none owns

/-- The first of the two rows of an expression of a result list that moves a
part goes on by the point's edge. -/
theorem stage_first (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (borrows : ArgumentBorrowsPresent) (described : R.Described src env entryStart (m :: prior))
    {es : List Tree} {i : Nat} {e : Tree}
    (stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, i, false))
    (at_ : es[i]? = some e) (moves : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move)
    (held : ∀ {fuel : Nat} {nm : String → String} {acts : List (Act (R.setting src))},
      partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel f.point.pos (move.saved (some i)) nm =
        some acts → OnEdge R src f st0 acts →
          HeldRead fn f.point.pos (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) move)
    (plain : ∀ c ∈ move.ended, st0.formal? c = none)
    (placed : ∀ r ∈ st0.roots, ∀ q, (R.reading src m prior s f).place r.1 = some q → ∀ held,
      m.store.get? q = some held → held.targets.isNone = false → q.root = .binding f.readAct r.1)
    (jumps : PlainJump R src m f strand) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have phase := (stage_phase stage).2
  unfold leavePhase at phase
  rcases h.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨ordinary, row⟩ | blocked
  rotate_left
  · exact blocked _ _
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info h.stands
  obtain ⟨some_, coded, _⟩ := h.listed premises.accepts premises.reads
  obtain ⟨is, from_⟩ := stage_phase stage
  have holds : Code.rowAt (R.code src) f.point f.act =
      holdRow (fun q _ => q) (R.params src) (R.source src) f.point f.readAct pi (move.saved (some i)) (20 + 2 * i + 1) := by
    rw [row, ← h.own]
    unfold sourceRowOf sourceRowWith
    simp only [h.caller, h.fn_, info, stmt, stage]
    unfold listRow
    simp only [at_, scope, listedItem, ListedItem.saving, ListedItem.resume, moves, Bool.false_eq_true, ↓reduceIte]
  have one : updateOperands (.node "return_stmt" [e]) = 0 ∨ (rowExprs (.node "return_stmt" [e])).length ≤ 1 :=
    .inr (List.length_filter_le _ _)
  have stages : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      listEdges (R.params src) (R.stateParams src) (R.source src) fn f.point
        (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (s0.stmt.tokens.length * 4 + 8) es i
        false := by
    unfold symEdgesOf
    simp only [h.stands, ← h.named, stage]
    rfl
  have names : (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point).names =
      scopeAt fn f.point.pos := rfl
  cases remains : (R.params src).remaining f.point ([], 0) move.ended with
  | none =>
    refine absurd ?_ some_
    rw [stages]
    unfold listEdges
    simp only [at_, names, listedItem, ListedItem.saving, moves, remains, Bool.false_eq_true, ↓reduceIte]
  | some left =>
    cases gives : partMoveActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
        (s0.stmt.tokens.length * 4 + 8) f.point.pos (move.saved (some i))
        fun tag => s!"{f.point.pos}.{f.point.phase} {tag}" with
    | none =>
      refine absurd ?_ some_
      rw [stages]
      unfold listEdges
      simp only [at_, names, listedItem, ListedItem.saving, moves, remains, gives, Bool.false_eq_true, ↓reduceIte]
    | some acts =>
      refine hold_point h ordinary premises expressions writes free so borrows described info
        (by unfold HeldStatement; rw [stmt, stage]; exact ⟨rfl, e, at_, rfl⟩)
        (index := some i) (by simp [heldIndex, stmt, stage]) scope fuels holds moves one coded gives ?_
        (fun made on => held made on) plain placed
      rw [stages]
      unfold listEdges
      simp only [at_, names, listedItem, ListedItem.saving, ListedItem.resume, moves, remains, gives, Bool.false_eq_true, ↓reduceIte]
      exact stage_edge h.caller h.stands info (by rw [stmt]; exact is)
        (by rw [stmt]; exact statement_grown premises.reads h.mem h.stands) from_ (.inr (by unfold leavePhase; omega)) []

end Points

end FormsProof

end Kernel
