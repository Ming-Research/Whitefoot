module

public import Whitefoot.DescribeProof.Forms.ArmEdges
public import Whitefoot.DescribeProof.Forms.Destructured
public import Whitefoot.DescribeProof.Forms.ExchangedRows
public import Whitefoot.DescribeProof.Forms.Returning.SpentReturn
public import Whitefoot.DescribeProof.Forms.Returning.SpentValues
public import Whitefoot.DescribeProof.Forms.Writing
public import Whitefoot.OwnProofs.ExitWholeNames

/-!
# A statement of one expression leaves its held bindings unselected (#2124)

The second row of a statement that moved a part evaluates its one expression
over the held values, and then writes the value, tests it or drops it. An
assignment also reads the value it displaces and keeps it aside. What follows
the expression either puts no valid reference into a held binding, or closes
the row with a write and does so where the value is owned (`Settles`). An
expression of more than one atom gives owned values only (`comes_compound`), and
of a single atom `spent_walk` places the reference. So no valid reference goes
into a held binding (`Here.spent_taking`).

A destructuring that moved a part takes the whole held binding at once and binds
parts of an owned value (`Here.spent_apart`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

/-! ## What follows the expression -/

section Rest

variable {P : Type} {m : Machine P} {s : StrandId} {r : StrandReach} {start : Row P} {X : Root}

variable (m s r start X) in
/-- What a row does with the value of its expression puts no valid reference into
`X`, or it closes with a write and does so where the value is owned. -/
def Settles (k : Held → Row P) : Prop :=
  (∀ h, StaysOff m s r start X (k h)) ∨
    (∀ h, ClosesOff r X (k h)) ∧ ∀ v, StaysOff m s r start X (k (.owned v))

theorem settles_quiet {k : Held → Row P} (quiet : ∀ h, Quiet r (k h)) : Settles m s r start X k :=
  .inl fun h => stays_quiet (quiet h)

theorem settles_write (straight : r.redirect = []) {q : Place} {next : Row P} (leaves : LeavesRow next) :
    Settles m s r start X fun h => .write q h next :=
  .inr ⟨fun _ => closes_write straight leaves,
    fun _ => stays_quiet (quiet_owned_write _ _ (quiet_leaves leaves))⟩

/-- A value read and kept aside is no reference into `X`. -/
theorem stays_saved (straight : r.redirect = []) (reads : ReadsOff m s r start X) {p q : Place} {next : Row P}
    (rest : StaysOff m s r start X next) : StaysOff m s r start X (.read p fun o => .write q o next) := by
  intro u acc path un t events c ran
  obtain ⟨a, there, one, ran'⟩ := read_holds straight ran
  have off := fun ts => reads _ _ _ _ path un _ _ _ ran a ts there
  have un := unselected_access un { kind := .read, place := p } none
  have path := path.step one
  obtain ⟨_, two, ran⟩ := write_move straight ran'
  have un := unselected_records m s _ un (write_off off { kind := .write, place := q } q)
  exact rest _ _ (path.step two) un _ _ _ ran

end Rest

section Compound

variable {P : Type} {m : Machine P} {s : StrandId} {r : StrandReach} {start : Row P} {act : ActId}
  {scope : List (String × String)} {prm : RowParams} {src : Source} {fuel : Nat} {x y : String}

theorem comes_stops {X : Root} {row : Row P} (stops : Stops r row) : ComesOff m s r start X row :=
  fun _ _ _ t events c ran => absurd ran (stops _ _ t events c)

/-- An expression of more than one atom that uses a held binding consumes it and
gives an owned value. -/
theorem comes_compound (recording : m.record = true) (straight : r.redirect = [])
    (reads : ReadsOff m s r start (.binding act y)) (there : scope.lookup x = some y) {value : Tree}
    (used : ∃ a ∈ operandsOf value, UsesSlot x a) (compound : ∀ ak, value.kids ≠ [.node "atom" ak])
    {k : Held → Row P} (rest : ∀ v, StaysOff m s r start (.binding act y) (k (.owned v))) :
    ComesOff m s r start (.binding act y) (withExpr prm src act scope fuel value k) := by
  have walk : ∀ (ns : List Tree) (l : List Held → Row P), (∃ a ∈ ns, UsesSlot x a) →
      (∀ hs, StaysOff m s r start (.binding act y) (l hs)) →
        ComesOff m s r start (.binding act y) (withAtoms prm src act scope fuel ns l) := fun _ _ used rest =>
    comes_walk recording (ends_atoms prm src act scope fuel _)
      (fun ctl => spends_slots straight there used fun _ => quiet_finish ctl) rest
  have out : ∀ why, StaysOff m s r start (.binding act y) (.outside why) := fun why => stays_stops (stops_outside why)
  have result : ∀ (hs : List Held) (op : List Owned → Except String Owned),
      StaysOff m s r start (.binding act y) (match ownedAll hs with
        | some vs => fromResult (op vs) k
        | none => .outside "an operation on a reference") := by
    intro hs op
    split
    · unfold fromResult
      split
      · exact rest _
      · exact out _
    · exact out _
  unfold withExpr
  dsimp only
  unfold operandsOf at used
  split
  · next a op b kids =>
    rw [kids] at used
    exact walk _ _ used fun hs => result hs (prm.operation (String.join (op.tokens.map Tok.text)) [])
  · next ak kids => exact absurd kids (compound ak)
  · next row tail kids =>
    rw [kids] at used
    exact walk _ _ used fun hs => result hs (prm.operation (String.join (row.tokens.map Tok.text)) [])
  · next ck kids =>
    rw [kids] at used
    split
    · next row _ => exact walk _ _ used fun hs => result hs (prm.operation row (callTargs ck))
    · refine walk _ _ used fun hs => ?_
      split
      · exact out _
      · split
        · exact rest _
        · exact out _
    · refine walk _ _ used fun hs => ?_
      split
      · exact stays_exchange straight reads (rest _)
      · exact out _
    all_goals exact comes_stops (stops_outside _)
  · exact comes_stops (stops_outside _)

end Compound

/-- Of a row that evaluates an expression over a held binding and then settles,
no valid reference goes into the binding. -/
theorem spent_rest {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {f : Frame SourcePt}
    {strand : Strand SourcePt} {s : StrandId} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {k : Held → Row SourcePt} {y : String} {t : Store}
    {events : List RowEvent} {c : Control SourcePt} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {names : List (String × String)} {fuel : Nat} {value : Tree} {x : String} (there : names.lookup x = some y)
    (used : ∃ a ∈ operandsOf value, UsesSlot x a)
    (rest : Settles m s strand.reach (Code.rowAt (R.code src) f.point f.act) (.binding f.readAct y) k)
    (row : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct names fuel value k)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c) :
    Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y) := by
  have recording := ExitHistory.recording (row_runs (h.runsAt free reach) ready found).1
  have reads := reads_off h free reach ordinary ready found plain (.binding f.readAct y)
  have comes : ComesOff m s strand.reach (Code.rowAt (R.code src) f.point f.act) (.binding f.readAct y)
      (Code.rowAt (R.code src) f.point f.act) →
      Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y) :=
    fun off => off _ _ .entry _ _ _ ran
  rcases rest with stays | ⟨closes, stays⟩
  · have off := comes_expr (prm := R.params src) (src := R.source src) (fuel := fuel) recording plain reads there used
      stays
    rw [← row] at off
    exact comes off
  · by_cases single : ∃ ak, value.kids = [.node "atom" ak]
    · obtain ⟨ak, kids⟩ := single
      have one : withExpr (R.params src) (R.source src) f.readAct names fuel value k =
          withAtom (R.params src) (R.source src) f.readAct names fuel (.node "atom" ak) k := by
        simp only [withExpr, kids]
      have operands : operandsOf value = [.node "atom" ak] := by simp only [operandsOf, kids]
      rw [operands] at used
      obtain ⟨a, mem, uses⟩ := used
      rw [List.mem_singleton.1 mem] at uses
      exact spent_walk h free reach ready found plain
        (ends_atom (R.params src) (R.source src) f.readAct names fuel (.node "atom" ak))
        (fun ctl => spends_slot plain there uses fun _ => quiet_finish ctl)
        (fun ctl => (dry_operands.operands (R.params src) (R.source src) f.readAct names fuel).1 _ _
          (fun _ => .outside "") fun _ => dry_finish ctl)
        closes (row.trans one) ran
    · have off := comes_compound (prm := R.params src) (src := R.source src) (fuel := fuel) recording plain reads there
        used (fun ak kids => single ⟨ak, kids⟩) stays
      rw [← row] at off
      exact comes off

/-! ## The rows of the statements -/

section Rows

variable {m : Machine SourcePt} {s : StrandId} {r : StrandReach} {start : Row SourcePt} {X : Root}
  {prm : RowParams} {src : Source} {act : ActId} {fn : SourceFn} {P : SourcePt} {next : Option Arrival}

variable (prm src act fn P next) in
/-- What an assignment's row does with the value `h` at the target `q` it
found. -/
def assigning (q : Place) (h : Held) : Row SourcePt :=
  match prm.displaced src P act with
  | none => .outside "whether an assignment's target holds a value waits for part L4"
  | some .vacant => .write q h (edge (fun q _ => q) prm posInfo fn act P.pos P.phase [] next [])
  | some (.held walk) =>
    .read q fun o => .write (Place.binding act displacedName) o
      (.write q h (edge (fun q _ => q) prm posInfo fn act P.pos P.phase [] next
        [(Place.binding act displacedName, walk)]))

theorem machine_displaced : machineName displacedName = true := by
  rw [show displacedName = "$" ++ "old0" by decide +kernel]
  exact WholeNames.machineName_dollar _

theorem closes_assigning (straight : r.redirect = []) (apart : Root.binding act displacedName ≠ X) (q : Place)
    (h : Held) : ClosesOff r X (assigning prm src act fn P next q h) := by
  unfold assigning
  split
  · exact closes_operands.outside _
  · exact closes_write straight leaves_edge
  · exact closes_operands.read (l := fun _ => .outside "") q fun o =>
      closes_temporary straight machine_displaced apart (closes_write straight leaves_edge)

theorem stays_assigning (straight : r.redirect = []) (reads : ReadsOff m s r start X) (q : Place) (v : Owned) :
    StaysOff m s r start X (assigning prm src act fn P next q (.owned v)) := by
  unfold assigning
  split
  · exact stays_quiet (quiet_outside _)
  · exact stays_quiet (quiet_owned_write _ _ (quiet_leaves leaves_edge))
  · exact stays_saved straight reads (stays_quiet (quiet_owned_write _ _ (quiet_leaves leaves_edge)))

theorem settles_assigning (straight : r.redirect = []) (reads : ReadsOff m s r start X)
    (apart : Root.binding act displacedName ≠ X) (scope : List (String × String)) (fuel : Nat) (p : Tree) :
    Settles m s r start X fun h => withPlace prm src act scope fuel p fun q =>
      assigning prm src act fn P next q.place h :=
  .inr ⟨fun _ => (closes_operands.operands prm src act scope fuel).2.1 p _ (fun _ => .outside "") fun q =>
      closes_assigning straight apart q.place _,
    fun v => (stays_operands.operands prm src act scope fuel).2.1 p _ (fun _ => .outside "") fun q =>
      stays_assigning straight reads q.place v⟩

theorem quiet_goOn {q : Option Arrival} : Quiet r (goOn P q) := by
  unfold goOn
  split
  · exact quiet_finish _
  · exact quiet_outside _

theorem quiet_branch {a b : Option Arrival} {h : Held} : Quiet r (branchRow P a b h) := by
  unfold branchRow
  split
  · exact quiet_goOn
  · exact quiet_goOn
  · exact quiet_outside _

/-- An arm entered with a value the row holds binds parts of it. -/
theorem quiet_dispatched {t : Tree} {taken : List String} {h : Held} :
    Quiet r (dispatched prm src act fn P t taken next none h) := by
  unfold dispatched
  split
  · split
    · exact quiet_outside _
    · refine quiet_writes quiet_goOn fun p mem => ?_
      unfold armWrites at mem
      split at mem
      · split at mem
        · obtain ⟨⟨fld, b⟩, _, made⟩ := List.mem_filterMap.1 mem
          obtain ⟨i, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.1 made
          exact ⟨pv, rfl⟩
        · exact absurd mem List.not_mem_nil
      · exact absurd mem List.not_mem_nil
  · exact quiet_outside _

/-- The expression enters no function and makes no object. -/
structure RunsHere (prm : RowParams) (src : Source) (caller : String) (e : Tree) : Prop where
  call : callOf prm src e = none
  library : instanceOf? prm src caller none e = none
  spawn : spawnOf prm src e = none
  starting : instanceOf? prm src caller (some "spawn") e = none
  object : objectOf prm src e = none

variable {pi : PosInfo} {name : String} {pos : SPos} {caller : Option SiteCaller} {c : Tree}

/-- What the row of a conditional does with its condition's value. -/
abbrev testing (fn : SourceFn) (P : SourcePt) (pi : PosInfo) : Held → Row SourcePt :=
  branchRow P (testTarget posInfo fn P.pos P.phase [] pi.stmt 0 (testEdge fn.body P.pos pi.stmt pi.next 0))
    (testTarget posInfo fn P.pos P.phase [] pi.stmt 1 (testEdge fn.body P.pos pi.stmt pi.next 1))

/-- The row of a conditional whose condition ends no row. -/
theorem if_row (kind : pi.stmt.prod = "if_stmt" ∨ pi.stmt.prod = "value_if")
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some c) (runs : RunsHere prm src name c) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel c (testing fn ⟨name, pos, 0, caller⟩ pi) := by
  obtain ⟨call, library, _, _, object⟩ := runs
  rcases kind with kind | kind <;>
    simp only [stmtRow, early0, kind, expr, call, object, library, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true,
      List.append_nil, ↓reduceIte] <;> rfl

/-- The row of a binding whose initializer is such a conditional. -/
theorem value_if_row (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {v : Tree}
    (form : valueForm? pi.stmt = some v) (test : v.prod = "value_if")
    (expr : v.kids.find? (·.prod == "expr") = some c) (runs : RunsHere prm src name c) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel c (testing fn ⟨name, pos, 0, caller⟩ pi) := by
  obtain ⟨call, library, _, _, object⟩ := runs
  simp only [stmtRow, early0, kind, bound, form, test, expr, call, object, library, BEq.rfl, Nat.reduceBEq,
    Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl

/-- **The row of a statement of one expression, which returns and propagates
nothing, evaluates the expression and settles**, or it has none. -/
theorem row_settles (straight : r.redirect = []) (reads : ReadsOff m s r start X)
    (apart : Root.binding act displacedName ≠ X) {e : Tree} (kids : RowKids e pi.stmt)
    (other : pi.stmt.prod ≠ "return_stmt") (passed : propagated? pi.stmt = none) (runs : RunsHere prm src name e)
    (direct : scrutineeThrough? e = none) :
    (∃ why, stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi = .outside why) ∨
      ∃ k, Settles m s r start X k ∧ stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
        withExpr prm src act pi.scope pi.fuel e k := by
  have all := runs
  obtain ⟨call, library, spawn, starting, object⟩ := runs
  obtain ⟨t, is⟩ : ∃ t, pi.stmt = t := ⟨_, rfl⟩
  rw [is] at kids other passed
  cases kids with
  | bare c b eq =>
    subst eq
    have kind : pi.stmt.prod = "expr_stmt" := (congrArg Tree.prod is).trans rfl
    have ks : pi.stmt.kids = [c, .leaf b] := (congrArg Tree.kids is).trans rfl
    refine .inr ⟨fun _ => edge (fun q _ => q) prm posInfo fn act pos 0 [] pi.next,
      settles_quiet fun _ => quiet_leaves leaves_edge, ?_⟩
    simp only [stmtRow, early0, kind, ks, call, spawn, object, library, starting, ↓reduceIte] <;> rfl
  | sets x p y z prod =>
    obtain ⟨es, rfl⟩ := node_of prod (by decide)
    have kind : pi.stmt.prod = "set_stmt" := (congrArg Tree.prod is).trans rfl
    have target : pi.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by
      simp [is, Tree.kids, Tree.prod]
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" es) := by
      simp [is, Tree.kids, Tree.prod]
    have update : updateOf prm src pi.stmt = none := by simp only [updateOf, expr, Option.bind_some, call]
    have updated : targetUpdateOf? prm src name pi.stmt = none := by
      simp only [targetUpdateOf?, expr, Option.bind_some, library]
    refine .inr ⟨fun h => withPlace prm src act pi.scope pi.fuel (.node "place" p) fun q =>
      assigning prm src act fn ⟨name, pos, 0, caller⟩ pi.next q.place h,
      settles_assigning straight reads apart _ _ _, ?_⟩
    simp only [stmtRow, early0, kind, target, expr, update, updated, call, object, library, BEq.rfl, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
  | gives x y prod =>
    obtain ⟨es, rfl⟩ := node_of prod (by decide)
    have kind : pi.stmt.prod = "give_stmt" := (congrArg Tree.prod is).trans rfl
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" es) := by
      simp [is, Tree.kids, Tree.prod]
    cases init : enclosingInit fn.body pos with
    | none => exact .inl ⟨"a delivery outside a value initializer", by simp only [stmtRow, early0, kind, init, ↓reduceIte]⟩
    | some at_ =>
      obtain ⟨q, z⟩ := at_
      refine .inr ⟨fun h => .write (Place.binding act (binderName z q)) h
        (edge (fun q _ => q) prm posInfo fn act pos 0 [] (followingWith fn.body q)),
        settles_write straight leaves_edge, ?_⟩
      simp only [stmtRow, early0, kind, init, expr, call, object, library, Nat.reduceBEq, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] <;> rfl
  | lets x y z v cs right found form =>
    have kind : pi.stmt.prod = "let_stmt" := (congrArg Tree.prod is).trans rfl
    have ks : pi.stmt.kids = [.leaf x, .leaf y, .leaf z, .node v cs] := (congrArg Tree.kids is).trans rfl
    have bound : formOf pi.stmt = none := (congrArg formOf is).trans form
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl
    · have noValue : valueForm? pi.stmt = none := by simp [is, valueForm?, Tree.kids, Tree.prod]
      have rhs : [Tree.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" cs].find? (·.prod == "ordinary_let_rhs") =
          some (.node "ordinary_let_rhs" cs) := by simp [Tree.prod]
      have expr : (Tree.node "ordinary_let_rhs" cs).kids.find? (·.prod == "expr") = some e := found
      refine .inr ⟨fun h => .write (Place.binding act (binderName y.text pos)) h
        (edge (fun q _ => q) prm posInfo fn act pos 0 [] pi.next [] (savedOperandEnds posInfo fn pos pi.scope)),
        settles_write straight leaves_edge, ?_⟩
      simp only [stmtRow, early0, kind, bound, noValue, ks, rhs, expr, call, spawn, object, library, starting,
        Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] <;> rfl
    · have some_ : propagated? (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "propagate_let_rhs" cs]) = some e := by
        simpa [propagated?, Tree.kids, Tree.prod] using found
      rw [some_] at passed
      cases passed
    · have value : valueForm? pi.stmt = some (.node "value_match" cs) := by simp [is, valueForm?, Tree.kids, Tree.prod]
      refine .inr ⟨_, ?_, value_match_row kind bound value rfl found direct call object library⟩
      exact settles_quiet fun _ => quiet_dispatched
    · have value : valueForm? pi.stmt = some (.node "value_if" cs) := by simp [is, valueForm?, Tree.kids, Tree.prod]
      refine .inr ⟨_, ?_, value_if_row kind bound value rfl found all⟩
      exact settles_quiet fun _ => quiet_branch
  | returns ks _ => exact absurd rfl other
  | tests p ks among found =>
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some e := by rw [is]; exact found
    have kind : pi.stmt.prod = p := (congrArg Tree.prod is).trans rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · refine .inr ⟨_, ?_, if_row (.inl kind) expr all⟩
      exact settles_quiet fun _ => quiet_branch
    · refine .inr ⟨_, ?_, match_row kind expr direct call object library⟩
      exact settles_quiet fun _ => quiet_dispatched
    · refine .inr ⟨_, ?_, if_row (.inr kind) expr all⟩
      exact settles_quiet fun _ => quiet_branch

end Rows

/-! ## An expression of one atom -/

section Lone

variable {scope : List (String × String)} {ended : List String} {s e a : Tree} {move : PartMove}

/-- The second row reads an operand that moves a part by a move of the binding
that holds its value. -/
theorem hold_moved (moved : (movedPart? a).isSome = true) :
    ∃ z, holdOperand scope ended [] a = (moveOf z.1, [z]) ∧ z.2 = a := by
  have dies : outlives scope ended a ≠ true := by
    intro lives
    unfold movedPart? at moved
    split at moved
    · next w q x steps kids =>
      split at moved
      · exact absurd moved (by simp)
      · next some_ =>
        unfold outlives at lives
        dsimp only at lives
        split at lives
        · next eq =>
          rw [kids] at eq
          cases eq
        · next eq =>
          rw [kids] at eq
          cases eq
        · next eq =>
          rw [kids] at eq
          cases eq
          exact some_ rfl
        · cases lives
    · exact absurd moved (by simp)
  unfold holdOperand
  split
  · next kids =>
    simp [movedPart?, kids] at moved
  · unfold holdAtom
    rw [ite_eq_right dies]
    exact ⟨(_, a), rfl, rfl⟩

/-- An expression of one atom that moves a part has the held binding's move in
its place. -/
theorem lone_operand (moves : partMove? scope s = some move) (rows : rowExprs s = [e]) (only : operandsOf e = [a]) :
    ∃ z, move.held = [z] ∧ z.2 = a ∧ (movedPart? a).isSome = true ∧
      move.stmt = .node s.prod (withRowExprs s [withOperands e [moveOf z.1]]).kids := by
  obtain ⟨b, there, moved⟩ := part_moved moves rows
  rw [only] at there
  obtain rfl := List.mem_singleton.1 there
  have count : updateOperands s = 0 := by
    unfold updateOperands
    split
    · next update =>
      have none_ : endedOwners scope s = [] := by
        simp [endedOwners, updateOperands, update, rows, only]
      unfold partMove? at moves
      rw [none_] at moves
      cases moves
    · rfl
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    obtain ⟨z, hold, atom⟩ := hold_moved (scope := scope) (ended := owner :: owners) moved
    simp only [rows, List.foldl_cons, List.foldl_nil, only, count, List.drop_zero, List.take_zero, hold,
      List.nil_append, Option.some.injEq] at moves
    subst moves
    exact ⟨z, rfl, atom, moved, rfl⟩

/-- An expression that is one atom once it has other operands was one before. -/
theorem withOperands_atom (prod : e.prod = "expr") {ops : List Tree}
    (kids : ∃ k, (withOperands e ops).kids = [.node "atom" k]) : ∃ ak, e.kids = [.node "atom" ak] := by
  obtain ⟨k, kids⟩ := kids
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  unfold withOperands at kids
  simp only [Tree.kids] at kids ⊢
  split at kids
  · cases kids
  · exact ⟨_, rfl⟩
  · exact absurd (Tree.node.inj (List.cons.inj kids).1).1 (by decide)
  · exact absurd (Tree.node.inj (List.cons.inj kids).1).1 (by decide)
  · exact ⟨_, kids⟩

/-- The second row evaluates no value where a reference names it. -/
theorem second_direct (moves : partMove? scope s = some move) (kids : RowKids e s)
    (W : DescribeProof.RootTypes.Written e) {n : Tree} (rows : rowExprs move.stmt = [n]) :
    scrutineeThrough? n = none := by
  have moved : ∀ ops, move.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids → withOperands e ops = n := by
    intro ops shape
    have moved : RowKids (withOperands e ops) move.stmt := by
      rw [shape]
      refine kids.moved W.prod fun c eq => ?_
      rw [eq]
      exact withOperands_one c ops
    rw [moved.rows] at rows
    exact (List.cons.inj rows).1
  by_cases single : ∃ ak, e.kids = [.node "atom" ak]
  · obtain ⟨ak, atom⟩ := single
    obtain ⟨z, _, _, _, shape⟩ := lone_operand (a := .node "atom" ak) moves kids.rows (by simp only [operandsOf, atom])
    have one : withOperands e [moveOf z.1] = .node e.prod [moveOf z.1] := by simp only [withOperands, atom]
    rw [← moved _ shape, one] <;> rfl
  · obtain ⟨ops, shape, _⟩ := second_uses_slots moves kids.rows W
    cases through : scrutineeThrough? n with
    | none => rfl
    | some p =>
      refine absurd (withOperands_atom W.prod (ops := ops) ?_) single
      rw [moved _ shape]
      unfold scrutineeThrough? at through
      split at through
      · next eq => exact ⟨_, eq⟩
      · next eq => exact ⟨_, eq⟩
      · cases through

end Lone

/-! ## The second row -/

/-- No held binding is the temporary of an assignment. -/
theorem displaced_apart {act : ActId} {x : String} {pos : SPos} :
    Root.binding act displacedName ≠ .binding act (binderName x pos) := by
  intro eq
  have mem : '@' ∈ displacedName.toList := by
    rw [(Root.binding.inj eq).2, binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  exact absurd mem (by decide +kernel)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- **A statement of one expression over held values, which neither calls nor
returns, leaves no valid reference into a held binding.** -/
theorem Here.spent_taking (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none) (other : s0.stmt.prod ≠ "return_stmt")
    (passed : propagated? move.stmt = none)
    (runs : ∀ e ∈ rowExprs move.stmt, RunsHere (R.params src) (R.source src) fn.name e)
    (jumps : PlainJump R src m f strand) : HeldSpent R src m s f strand move := by
  intro t events c ran x mem
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  obtain ⟨role, source⟩ := (h.source_or_blocked ordinary jumps).resolve_right fun blocked =>
    ((blocked (fun _ _ _ => False) False).1 _ _ _ ran).elim
  obtain ⟨pi, fuel, stmt, _, rowEq, row, _⟩ := h.second_row role premises expressions writes none_ moves second
  obtain ⟨e, he, _⟩ := partMove_moves moves
  have kids : RowKids e s0.stmt :=
    row_kids (statement_grown premises.reads h.mem h.stands) form he fun ret => absurd ret other
  have written := row_written (root_of (stmt_derived premises.reads h.mem h.stands)) he
  obtain ⟨ops, shape, _⟩ := second_uses_slots moves kids.rows written
  have moved : RowKids (withOperands e ops) move.stmt := by
    rw [shape]
    refine kids.moved written.prod fun c eq => ?_
    rw [eq]
    exact withOperands_one c ops
  obtain ⟨z, there, rfl⟩ := held_name mem
  have used := second_operands moves kids written z there
  have first : (rowExprs move.stmt).headD e = withOperands e ops := by
    rw [moved.rows]
    rfl
  rw [first] at used
  have named : (secondReads R src fn f.point move).names.lookup z.1 = some (binderName z.1 f.point.pos) :=
    held_lookup _ there
  have code : Code.rowAt (R.code src) f.point f.act = stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
      ⟨fn.name, f.point.pos, 0, none⟩ f.readAct fn pi := by
    rw [source, rowEq f.act, ← h.own]
  rw [after_trace]
  rcases row_settles (m := m) (s := s) (start := Code.rowAt (R.code src) f.point f.act)
      (X := .binding f.readAct (binderName z.1 f.point.pos)) (prm := R.params src) (src := R.source src)
      (act := f.readAct) (fn := fn) (pi := pi) (name := fn.name) (pos := f.point.pos) (caller := none)
      h.reach_plain (reads_off premises free reach role h.ready h.at_ h.reach_plain _) displaced_apart
      (by rw [stmt]; exact moved) (by rw [stmt, partMove_prod moves]; exact other) (by rw [stmt]; exact passed)
      (runs _ (by rw [moved.rows]; exact List.mem_singleton.2 rfl)) (second_direct moves kids written moved.rows) with
    ⟨why, out⟩ | ⟨k, settles, is⟩
  · rw [code, out] at ran
    exact absurd ran (stops_outside why _ _ _ _ _)
  · refine spent_rest (fuel := fuel) premises free reach role h.ready h.at_ h.reach_plain named used settles ?_ ran
    rw [code, is, row.scope, row.fuels]

/-! ## A destructuring -/

section Apart

variable {s p e : Tree}

/-- A destructuring evaluates its place only to move it. -/
theorem apart_moves (derived : RootTypes.Derived s) (kind : s.prod = "let_stmt") (mem : p ∈ s.kids)
    (place : p.prod = "place") (he : e ∈ rowExprs s) : hasLeaf s.kids "move" = true ∧ rowExprs s = [e] := by
  have alone : ∀ q, letParts.contains q = true → q ≠ "place" → ∀ k ∈ s.kids, k.prod ≠ q := by
    intro q part ne k inside is
    have none_ := let_alone derived kind mem (by rw [place]; decide) part (by rw [place]; exact ne)
    exact List.find?_eq_none.1 none_ k inside (beq_iff_eq.2 is)
  have shape : rowExprs s = (s.kids.findSome? fun k =>
      if k.prod == "call" then some (.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf s.kids "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none).toList := by
    unfold rowExprs
    rw [kind] <;> rfl
  rw [shape] at he ⊢
  have found : _ = some e := Option.mem_toList.1 he
  refine ⟨?_, by rw [found] <;> rfl⟩
  obtain ⟨k, inside, is⟩ := List.exists_of_findSome?_eq_some found
  try dsimp only at is
  split at is
  · next call => exact absurd (eq_of_beq call) (alone _ (by decide) (by decide) k inside)
  · split at is
    · next right =>
      have right := List.contains_iff_mem.1 right
      refine (alone k.prod (right_part _ right) (fun eq => ?_) k inside rfl).elim
      rw [eq] at right
      exact absurd right (by decide)
    · split at is
      · next both => exact (Bool.and_eq_true_iff.1 both).2
      · cases is

/-- The second row of a destructuring takes the held binding, in the place's
stead. -/
theorem apart_operand (derived : RootTypes.Derived s) (kind : s.prod = "let_stmt") (mem : p ∈ s.kids)
    (place : p.prod = "place") (moved : hasLeaf s.kids "move" = true) (x : String) :
    (withRowExprs s [.node "expr" [moveOf x]]).kids.find? (·.prod == "place") =
        some (.node "place" [.node "pbase" [wordLeaf x]]) ∧
      hasLeaf (withRowExprs s [.node "expr" [moveOf x]]).kids "move" = true := by
  have alone : ∀ q, letParts.contains q = true → q ≠ "place" → ∀ k ∈ s.kids, k.prod ≠ q := by
    intro q part ne k inside is
    have none_ := let_alone derived kind mem (by rw [place]; decide) part (by rw [place]; exact ne)
    exact List.find?_eq_none.1 none_ k inside (beq_iff_eq.2 is)
  have shape : (withRowExprs s [.node "expr" [moveOf x]]).kids =
      s.kids.map fun k => if (k.prod == "place") = true then .node "place" [.node "pbase" [wordLeaf x]] else k := by
    have whole : (withRowExprs s [.node "expr" [moveOf x]]).kids = s.kids.map fun k =>
        if k.prod == "call" then
          ((([.node "expr" [moveOf x]] : List Tree).flatMap Tree.kids).find? (·.prod == "call")).getD k
        else if letRights.contains k.prod then
          .node k.prod (refill (·.prod == "expr") k.kids [.node "expr" [moveOf x]])
        else if k.prod == "place" then
          (((([.node "expr" [moveOf x]] : List Tree).flatMap Tree.kids).flatMap Tree.kids).find?
            (·.prod == "place")).getD k
        else k := by
      unfold withRowExprs
      rw [kind] <;> rfl
    rw [whole]
    refine List.map_congr_left fun k inside => ?_
    have call : ¬ (k.prod == "call") = true := fun is =>
      alone _ (by decide) (by decide) k inside (eq_of_beq is)
    have right : ¬ letRights.contains k.prod = true := by
      intro is
      have is := List.contains_iff_mem.1 is
      refine (alone k.prod (right_part _ is) (fun eq => ?_) k inside rfl).elim
      rw [eq] at is
      exact absurd is (by decide)
    rw [ite_eq_right call, ite_eq_right right]
    by_cases at_ : (k.prod == "place") = true <;> simp only [at_, ↓reduceIte] <;> rfl
  rw [shape]
  constructor
  · cases found : (s.kids.map fun k =>
        if (k.prod == "place") = true then Tree.node "place" [.node "pbase" [wordLeaf x]] else k).find?
          (·.prod == "place") with
    | none =>
      have away := List.find?_eq_none.1 found _ (List.mem_map_of_mem mem)
      exact absurd (by rw [ite_eq_left (beq_iff_eq.2 place)] <;> rfl) away
    | some q =>
      obtain ⟨k0, _, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
      have is := List.find?_some found
      by_cases at_ : (k0.prod == "place") = true
      · rw [ite_eq_left at_]
      · rw [ite_eq_right at_] at is
        exact absurd is at_
  · unfold hasLeaf at moved ⊢
    obtain ⟨k, inside, is⟩ := List.any_eq_true.1 moved
    cases k with
    | leaf t => exact List.any_eq_true.2 ⟨.leaf t, List.mem_map.2 ⟨_, inside, by simp [Tree.prod]⟩, is⟩
    | node q ks => cases is

/-- The row of a destructuring takes the value at the place, and then binds
parts of an owned value. -/
theorem apart_quiet {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId} {fn : SourceFn} {pi : PosInfo}
    {name : String} {pos : SPos} {caller : Option SiteCaller} {k : String} (kind : pi.stmt.prod = "let_stmt")
    (form : formOf pi.stmt = some (k, "destructure")) (target : pi.stmt.kids.find? (·.prod == "place") = some p) :
    ∃ onward : Held → Row SourcePt,
      stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
        withPlace prm src act pi.scope pi.fuel p (fun q => taking (hasLeaf pi.stmt.kids "move") q.place onward) ∧
      ∀ h, Quiet r (onward h) := by
  apply Exists.intro
  constructor
  · cases moved : hasLeaf pi.stmt.kids "move" <;>
      simp only [stmtRow, early0, kind, form, target, moved, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · intro h
    split
    · refine quiet_writes (quiet_leaves leaves_edge) fun p mem => ?_
      obtain ⟨⟨fld, b⟩, _, made⟩ := List.mem_filterMap.1 mem
      obtain ⟨i, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.1 made
      exact ⟨pv, rfl⟩
    · exact quiet_outside _

end Apart

/-- **A destructuring that moved a part leaves no valid reference into the held
binding.** -/
theorem Here.spent_apart (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "let_stmt") {p : Tree} (inside : p ∈ s0.stmt.kids) (place : p.prod = "place") {k : String}
    (form : formOf move.stmt = some (k, "destructure")) (jumps : PlainJump R src m f strand) :
    HeldSpent R src m s f strand move := by
  intro t events c ran x mem
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  obtain ⟨role, source⟩ := (h.source_or_blocked ordinary jumps).resolve_right fun blocked =>
    ((blocked (fun _ _ _ => False) False).1 _ _ _ ran).elim
  obtain ⟨pi, fuel, stmt, _, rowEq, row, _⟩ := h.second_row role premises expressions writes none_ moves second
  obtain ⟨e, he, _⟩ := partMove_moves moves
  have derived := stmt_derived premises.reads h.mem h.stands
  obtain ⟨moved, rows⟩ := apart_moves derived.self kind inside place he
  obtain rfl := place_operand (root_of derived) kind inside place he
  obtain ⟨z, held, _, _, shape⟩ := lone_operand (a := .node "atom" [wordLeaf "move", p]) moves rows rfl
  have one : withOperands (.node "expr" [.node "atom" [wordLeaf "move", p]]) [moveOf z.1] =
      .node "expr" [moveOf z.1] := rfl
  rw [one] at shape
  obtain ⟨target, taken⟩ := apart_operand derived.self kind inside place moved z.1
  have kids : move.stmt.kids = (withRowExprs s0.stmt [.node "expr" [moveOf z.1]]).kids := congrArg Tree.kids shape
  rw [← kids, ← stmt] at target taken
  obtain ⟨z', there, rfl⟩ := held_name mem
  have named : (secondReads R src fn f.point move).names.lookup z'.1 = some (binderName z'.1 f.point.pos) :=
    held_lookup _ there
  rw [held] at there
  have same : z' = z := List.mem_singleton.1 there
  rw [same] at named ⊢
  obtain ⟨onward, is, quiet⟩ := apart_quiet (r := strand.reach) (prm := R.params src) (src := R.source src)
    (act := f.readAct) (fn := fn) (pi := pi) (name := fn.name) (pos := f.point.pos) (caller := none)
    (by rw [stmt, partMove_prod moves]; exact kind) (by rw [stmt]; exact form) target
  have ran' := ran
  rw [source, rowEq f.act, ← h.own, is, taken, row.scope, row.fuels] at ran'
  have spends : Spends strand.reach (.binding f.readAct (binderName z.1 f.point.pos))
      (withAtom (R.params src) (R.source src) f.readAct (secondReads R src fn f.point move).names (fuel + 1)
        (moveOf z.1) onward) := spends_move h.reach_plain named quiet
  obtain ⟨pre, v, more, rfl, silent⟩ := spends _ _ _ _ _ ran'
  rw [after_trace]
  exact unselected_emit (ExitHistory.recording (row_runs (premises.runsAt free reach) h.ready h.at_).1) rfl rfl rfl rfl silent

end Kernel.FormsProof
