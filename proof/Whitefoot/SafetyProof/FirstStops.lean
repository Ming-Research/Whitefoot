module

public import Whitefoot.CallProof.Progress
public import Whitefoot.CellTypes
public import Whitefoot.CodeProgress
public import Whitefoot.ConcurrencyProof.SourceJoins
public import Whitefoot.DescribeProof.Expressions.OperationRest
public import Whitefoot.FormedRows.Arrival
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.SafetyProof.FirstOperands
public import Whitefoot.TypingProof

/-! # Why a member's first row can stop

The row of a member's first point is one the code leads to. What holds of
every such row, whatever its reads give, holds at each cut of it, so most
reasons to stop outside are excluded with no premise on the values read.
-/

@[expose] public section

namespace Kernel.MemberEntry
open DescribeProof DescribeProof.CallShape
open DescribeProof.RootTypes (among letParts)

/-- What a row can end in still holds after some of its accesses. -/
theorem endsAtCut {P : Type} {K : Control P → Prop} {out : String → Prop} {r : StrandReach}
    {start row : Row P} {s t : Store} {events : List RowEvent}
    (all : RowEnds K out start) (path : RowPrefix r start s row t events) : RowEnds K out row := by
  induction path with
  | entry => exact all
  | step _ move ih =>
    cases move with
    | read => cases ih with | read _ _ h => exact h _
    | consume => cases ih with | consume _ _ h => exact h _
    | write => cases ih with | write _ _ _ h => exact h
    | claim => cases ih with | claim _ _ _ h => exact h _

theorem outsideAtCut {P : Type} {K : Control P → Prop} {out : String → Prop} {r : StrandReach}
    {start : Row P} {s t : Store} {events : List RowEvent} {why : String}
    (all : RowEnds K out start) (path : RowPrefix r start s (.outside why) t events) : out why := by
  cases endsAtCut all path with
  | outside _ h => exact h

/-! ## Parameters that agree on operands -/

/-- Two sets of parameters that read every place and atom alike. -/
structure SameOperands (p q : RowParams) : Prop where
  step : p.step = q.step
  key : p.key = q.key
  measure : p.measure = q.measure
  storage : p.storage = q.storage
  subscript : p.subscript = q.subscript

variable {Q : Type} {p q : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}

private theorem sameMeasured (same : SameOperands p q) (n : Tree) : measured? p src n = measured? q src n := by
  simp only [measured?, same.measure]

theorem SameOperands.walks (same : SameOperands p q) : ∀ fuel : Nat,
    (∀ n (k : Held → Row Q), withAtom p src act scope fuel n k = withAtom q src act scope fuel n k) ∧
    (∀ n (k : Held → Row Q), withRunOf p src act scope fuel n k = withRunOf q src act scope fuel n k) ∧
    (∀ n (k : KeyedPlace → Row Q), withPlace p src act scope fuel n k = withPlace q src act scope fuel n k) ∧
    (∀ b n (k : KeyedPlace → Row Q), withSteps p src act scope fuel b n k = withSteps q src act scope fuel b n k) ∧
    (∀ b s n (k : KeyedPlace → Row Q),
      withRangeStep p src act scope fuel b s n k = withRangeStep q src act scope fuel b s n k) ∧
    (∀ b n (k : KeyedPlace → Row Q), withElement p src act scope fuel b n k = withElement q src act scope fuel b n k)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withRunOf, withPlace, withSteps, withRangeStep, withElement]
  | fuel + 1 => by
    obtain ⟨atom, run, place, steps, range, element⟩ := SameOperands.walks same fuel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k
      simp only [withAtom, sameMeasured same, same.key, same.storage, atom, run, place]
    · intro n k
      simp only [withRunOf, same.subscript, atom, place]
    · intro n k
      simp only [withPlace, steps]
    · intro b n k
      cases n with
      | nil => simp only [withSteps]
      | cons s rest => simp only [withSteps, same.step, same.key, same.subscript, atom, steps, range, element]
    · intro b s n k
      simp only [withRangeStep, same.subscript, atom, element]
    · intro b n k
      cases n with
      | nil => simp only [withElement]
      | cons s rest => simp only [withElement, atom, steps]

theorem SameOperands.atoms (same : SameOperands p q) (fuel : Nat) : ∀ (ns : List Tree) (k : List Held → Row Q),
    withAtoms p src act scope fuel ns k = withAtoms q src act scope fuel ns k
  | [], _ => rfl
  | n :: ns, k => by
    simp only [withAtoms, (same.walks fuel).1, same.atoms fuel ns]

/-- A member's code marks its accumulated cells, which changes no operand. -/
theorem markingOperands (c : SiteCode) : SameOperands c.marking.base.params c.base.params :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The operation a statement begins with -/

/-- The three forms of an operation are each evaluated by the row itself. -/
theorem OperationForm.applied {prm : RowParams} {e : Tree} {name caller : String} {targs : List String}
    {exprs : List Tree} (form : OperationForm prm src e name targs exprs) : Applied prm src caller e := by
  cases form with
  | tail kids =>
    exact ⟨by simp [callOf, kids], by simp [objectOf, kids], by intro; simp [instanceOf?, kids],
      by simp [scrutineeThrough?, kids], by simp [spawnOf, spawnCall?, kids]⟩
  | truth kids =>
    exact ⟨by simp [callOf, kids], by simp [objectOf, kids], by intro; simp [instanceOf?, kids],
      by simp [scrutineeThrough?, kids], by simp [spawnOf, spawnCall?, kids]⟩
  | call kids resolved => exact .of_operation kids resolved

/-- An operation's row does not depend on which cells the member marks. -/
theorem OperationForm.marked {c : SiteCode} {e : Tree} {name : String} {targs : List String} {exprs : List Tree}
    (form : OperationForm c.base.params src e name targs exprs) (fuel : Nat) (k : Held → Row Q) :
    withExpr c.marking.base.params src act scope fuel e k = withExpr c.base.params src act scope fuel e k := by
  have other : OperationForm c.marking.base.params src e name targs exprs := by
    cases form with
    | tail kids => exact .tail kids
    | truth kids => exact .truth kids
    | call kids resolved => exact .call kids resolved
  rw [form.expr, other.expr]
  exact (markingOperands c).atoms fuel exprs _

/-- The row at the first phase of a member's own statement. -/
theorem statementRow {code : SiteCode} {pt : SourcePt} {u : MemberAt} {f : SourceFn} {pi : PosInfo}
    (plain : code.siteAt pt = none) (member : pt.caller = some (.member u)) (inside : code.hasMember u = true)
    (zero : pt.phase = 0) (found : code.base.source.fn? pt.fn = some f) (at_ : posInfo f pt.pos = some pi)
    (moves : partMove? pi.scope pi.stmt = none) (stays : pi.stmt.prod ≠ "return_stmt") :
    code.rowAt pt act = u.row act (stmtRow (fun q _ => q) code.marking.base.params code.base.source posInfo
      ⟨pt.fn, pt.pos, 0, none⟩ act f pi) := by
  have stage : listStage? code.marking.base.params code.base.source pt.fn pi.stmt 0 = none := by
    simp [listStage?, stagedList?, stays]
  have row : code.rowAt pt act = u.row act
      (sourceRowOf code.marking.base.params code.base.source posInfo ⟨pt.fn, pt.pos, 0, none⟩ act) := by
    simp [SiteCode.rowAt, plain, member, inside, zero, memberReturnPhase,
      SiteCode.plainRow, SiteCode.marking, found, loopLaunchPhase, runLeavePhase]
  rw [row]
  simp only [sourceRowOf, sourceRowWith, found, at_, stage, statementMove_none moves]

variable {R : Reader} {w : Witness R} {source : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {why : String}

/-- A row that begins with an operation, stopped for an operation's reason, is
stopped in an operand, or at the operation with all its operands evaluated.
Nothing after the operation gives such a reason: an assignment, a return and a
propagation, whose later parts may, are not covered here. -/
theorem FirstCut.operationStop (c : FirstCut w source start received env m b y k (.outside why))
    {s : SourceSite} {fn : SourceFn} {member : SoloMember} {u : MemberAt} {pi : PosInfo} {e : Tree}
    {name : String} {targs : List String} {exprs : List Tree}
    (plain : (R.code source).siteAt c.f.point = none) (role : c.f.point.caller = some (.member u))
    (inside : (R.code source).hasMember u = true) (zero : c.f.point.phase = 0)
    (found : (R.code source).base.source.fn? c.f.point.fn = some fn) (at_ : posInfo fn c.f.point.pos = some pi)
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (first : RowCall pi.stmt e) (moves : partMove? pi.scope pi.stmt = none)
    (stays : pi.stmt.prod ≠ "return_stmt") (settles : propagated? pi.stmt = none)
    (assigns : pi.stmt.prod ≠ "set_stmt")
    (form : OperationForm (R.code source).base.params (R.code source).base.source e name targs exprs)
    (owner : stuckOwner why = some .operations) :
    let ctx := context (R.code source) s fn member
    RowPrefix c.child.reach (argumentHomes u c.f.act
        (withAtoms ctx.prm ctx.src c.f.act pi.scope pi.fuel exprs fun xs => Row.finish (.goto xs)))
      b.store (.outside why) c.t c.events ∨
    ∃ ws, ctx.prm.operation name targs ws = .error why ∧ c.operationAt ctx name targs ws := by
  intro ctx
  have begins : c.initial = u.row c.f.act (stmtRow (fun q _ => q) (R.code source).marking.base.params
      (R.code source).base.source posInfo ⟨c.f.point.fn, c.f.point.pos, 0, none⟩ c.f.act fn pi) :=
    statementRow plain role inside zero found at_ moves stays
  have path : RowPrefix c.child.reach c.initial b.store (.outside why) c.t c.events := c.path
  have marked : OperationForm (R.code source).marking.base.params (R.code source).base.source e name targs exprs := by
    cases form with
    | tail kids => exact .tail kids
    | truth kids => exact .truth kids
    | call kids resolved => exact .call kids resolved
  have stopped : ∀ other, stuckOwner other ≠ some .operations → c.initial = .outside other → False := by
    intro other apart eq
    rw [eq] at path
    cases Row.outside.inj (outsidePrefix path).1
    exact apart owner
  have matches_ : pi.stmt.prod ≠ "value_match" := by
    intro kind
    refine stopped "no row at this point" (by decide +kernel) ?_
    rw [begins]
    simp only [stmtRow, Formed.early0, kind, ↓reduceIte]
    rfl
  have selected : hostExpression ctx.prm ctx.src c.f.point pi = some e := by
    have none_ : listStage? ctx.prm ctx.src c.f.point.fn pi.stmt c.f.point.sourcePhase = none := by
      simp [listStage?, stagedList?, stays]
    unfold hostExpression
    rw [none_]
    exact first_expression one first matches_
  rcases stmtRow_applies_rests (mk := fun q _ => q) (prm := (R.code source).marking.base.params)
      (src := (R.code source).base.source) (info := posInfo) (name := c.f.point.fn) (pos := c.f.point.pos)
      (caller := none) (act := c.f.act) (f := fn) one first marked.applied stays settles with
    ⟨cont, eq, rests⟩ | ⟨other, eq, apart⟩
  · rw [eq, form.marked] at begins
    rcases c.outsideAt (ctx := ctx) at_ selected form begins with operand | ⟨hs, v, pre, rest, parts, _, after⟩
    · exact .inl operand
    rcases after with ⟨_, reference⟩ | ⟨ws, _, ⟨failed, here⟩ | ⟨r, _, later⟩⟩
    · rw [reference] at owner
      exact absurd owner (by decide +kernel)
    · exact .inr ⟨ws, failed, here⟩
    · have quiet : RowEnds (fun _ => True) (fun x => stuckOwner x ≠ some .operations)
          (u.row c.f.act (cont (.owned r))) :=
        u.row_ends c.f.act (fun _ _ => trivial) (by decide +kernel) (rests assigns _)
      exact absurd owner (outsideAtCut quiet later)
  · refine (stopped other apart ?_).elim
    rw [begins, eq]
    rfl

/-! ## The reasons of every other part -/

/-- The member's strand and its frame stand in a machine the run reaches. -/
theorem FirstCut.standing {row : Row SourcePt} (c : FirstCut w source start received env m b y k row) :
    Reaches (R.started source start received) env (Machine.start (R.started source start received)) b ∧
      c.child ∈ b.strands ∧ c.f ∈ c.child.frames :=
  ⟨c.edge.reached.tail (s := .strand _) c.edge.step, List.mem_of_find?_eq_some c.lookup,
    by rw [c.frames]; exact List.mem_cons_self⟩

/-- A cut that stands outside is where the whole row stops. -/
theorem FirstCut.stops (c : FirstCut w source start received env m b y k (.outside why)) :
    execRow c.child.reach (Code.rowAt (R.started source start received) c.f.point c.f.act) b.store [] =
      .stuck why :=
  (CutRow.path_runs c.path).trans (by rw [execRow])

/-- The parts whose judgments may still have to exclude a stop of the row.
The grammar's reasons and those of contexts are excluded at every row the
code leads to, and every reason has a part. -/
theorem FirstCut.outsideOwner (c : FirstCut w source start received env m b y k (.outside why))
    (accepts : R.Accepts source) (rows : RowPremises w source env start received)
    (sites : SitesFormed (R.code source)) (permitted : SitesPermitted (R.code source)) :
    stuckOwner why = some .operations ∨ stuckOwner why = some .typing ∨ stuckOwner why = some .ownership ∨
      stuckOwner why = some .calls ∨ stuckOwner why = some .unmodeled := by
  obtain ⟨reach, listed, framed⟩ := c.standing
  have arrives : Arrives (R.started source start received) c.f.point :=
    (RowPoints.placed_reaches reach c.child listed).1 c.f framed
  have settle := siteCode_rowsSettle (c := R.started source start received) (sourceJudged accepts) sites
    (sitesFollow_of_formed sites) rows.texts rows.once
  have good := (SourceStops.settled settle reach c.child listed).1 c.f framed
  have fine : RowFine why := outsideAtCut (settle.rows c.f.point c.f.act good) c.path
  have form : stuckOwner why ≠ some .form :=
    outsideAtCut (formedRowsEnd (R.code source) c.f.point c.f.act rows.formed sites permitted arrives.of_started).1 c.path
  cases owner : stuckOwner why with
  | none => exact absurd owner fine.1.1
  | some o =>
    cases o with
    | form => exact absurd owner form
    | contexts =>
      have text := context_text owner
      have own : why ∉ machineStops := fine.2
      simp only [contextTexts, List.mem_append] at text
      simp only [machineStops, List.mem_append, not_or] at own
      rcases text with (((code | join) | statement) | guard) | reduce
      · exact absurd code fine.1.2
      · exact absurd join own.2.1
      · exact absurd statement own.1.1
      · exact absurd guard own.1.2
      · exact absurd reduce own.2.2
    | operations => exact .inl rfl
    | typing => exact .inr (.inl rfl)
    | ownership => exact .inr (.inr (.inl rfl))
    | calls => exact .inr (.inr (.inr (.inl rfl)))
    | unmodeled => exact .inr (.inr (.inr (.inr rfl)))

/-- While the machine has resources left, the stopped row is the strand's own
stuck step, so a reason excluded of every step is excluded of the row. -/
theorem FirstCut.stuckStep (c : FirstCut w source start received env m b y k (.outside why))
    (room : b.exhausted env = false) :
    stepStrand (R.started source start received) env b y = .stop (.stuck why) := by
  obtain ⟨st, _, found, _, done, mode, pending, _⟩ := c.edge.entry.ready
  cases Option.some.inj (c.lookup.symm.trans found)
  have live : b.ended = none := (c.edge.runningFrom c.lookup c.frames).2.1
  have row : ∀ st : Strand SourcePt, st.frames = [c.f] → st.reach = c.child.reach →
      rowStep (R.started source start received) env b st = .stop (.stuck why) := by
    intro st frames reach
    unfold rowStep
    rw [frames]
    dsimp only
    rw [reach, c.stops]
  simp only [stepStrand, live, c.lookup, done, room, pending, mode, Bool.false_eq_true, ↓reduceIte]
  exact row _ c.frames rfl

/-- The forms the construct table leaves out are excluded where the machine
could take the step. -/
theorem FirstCut.outsideModeled (c : FirstCut w source start received env m b y k (.outside why))
    (rows : RowPremises w source env start received) (room : b.exhausted env = false) :
    stuckOwner why ≠ some .unmodeled :=
  rows.modeled b y why c.standing.1 (c.stuckStep room)

/-! ## The reasons the types of the reads exclude -/

/-- The accesses of the member's first node in chapter 7's view, and the row's
reads as reads of them. It speaks of this row in the store the member begins
with, and of no other step. `typed` is of each cut, so the value a later access
finds is the one the earlier ones of the same row leave. -/
structure FirstAccesses {row : Row SourcePt} (c : FirstCut w source start received env m b y k row) where
  fn : Nat
  j : Nat
  cx : Ctx R.BodyTy
  input : AState R.BodyTy
  node : Node R.BodyTy
  there : w.nodeOf c.f.point = some (fn, j)
  found : nodeAt? (R.cells source) (R.bodies source) (R.answers source) fn j = some (cx, input, node)
  accesses : List (SAccess R.BodyTy)
  keys : ∃ widths, KeyExpansion c.f.point c.f.act
    (Walk.sites (codeWalk w.types (R.cells source) (R.code source) c.f.point c.f.act)
      (nodeTape sourceWidths cx (w.types.runs fn) input node))
    (Row.keyInputs c.child.reach ((R.code source).rowAt c.f.point c.f.act) b.store)
    (nodeTape sourceWidths cx (w.types.runs fn) input node) (tapeOf cx (w.types.runs fn) accesses) widths
  operandKeys : ∀ next, (R.code source).rowAt c.f.point c.f.act =
      sourceOperand (R.code source) c.f.point c.f.act next → ∃ widths, KeyExpansion c.f.point c.f.act
    (Walk.sites (operandWalk w.types (R.cells source) (R.code source) c.f.point)
      (nodeTape sourceWidths cx (w.types.runs fn) input node))
    (Row.keyInputs c.child.reach ((R.code source).rowAt c.f.point c.f.act) b.store)
    (nodeTape sourceWidths cx (w.types.runs fn) input node) (tapeOf cx (w.types.runs fn) accesses) widths
  typed : ∀ {row' : Row SourcePt} {s : Store} {events : List RowEvent},
    RowPrefix c.child.reach ((R.code source).rowAt c.f.point c.f.act) b.store row' s events →
    ∀ {a : Access} {value : Option Held}, row'.attempt c.child.reach = .access a value →
      ∃ sa, accesses[(RowEvent.accesses events).length]? = some sa ∧ a.kind = sa.kind ∧
        (sa.kind ≠ .write → ∀ (holding : List ObjId) (h : Held), a.defined s holding = true →
          s.get? a.place = some h → Kind.admitsAt (R.cells source) (accessKind cx (w.types.runs fn) sa) h)

theorem FirstAccesses.answers {row : Row SourcePt} {c : FirstCut w source start received env m b y k row}
    (d : FirstAccesses c) :
    RowAnswers (R.cells source) c.child.reach ((R.code source).rowAt c.f.point c.f.act)
      (tapeOf d.cx (w.types.runs d.fn) d.accesses) b.store :=
  ReadsTyped.answers_of_cuts d.typed _ _ [] .entry

/-- Where each read of the first row gives a value of its access's kind, the
row stops for no reason of chapter 6. -/
theorem FirstCut.outsideTyped (c : FirstCut w source start received env m b y k (.outside why))
    (rows : RowPremises w source env start received) (d : FirstAccesses c) : stuckOwner why ≠ some .typing := by
  obtain ⟨_, keys⟩ := d.keys
  exact (typedRowsEnd R.BodyTy w.types (R.cells source) (R.code source) c.f.point c.f.act _ rows.typed.sound
    rows.typed.tables).1
    (Bool.and_eq_true_iff.mp (rows.typed.rows c.f.point c.f.act d.fn d.j d.cx d.input d.node d.there d.found)).1
    _ _ _ _ keys d.answers [] why c.stops

/-- Nor for one of chapter 9. The layout is a fact of the code, so this asks
nothing of the other steps of the run. -/
theorem FirstCut.outsideCalls (c : FirstCut w source start received env m b y k (.outside why))
    (rows : RowPremises w source env start received) (d : FirstAccesses c)
    (laid : letI := R.bodyTypes source
      CallProof.Laid (R.functions source) (R.started source start received) (w.realization source))
    (cells : letI := R.bodyTypes source; CellsMatchTypes (R.cells source) w.variantOf w.okTag w.errTag) :
    stuckOwner why ≠ some .calls := by
  letI := R.bodyTypes source
  intro owner
  obtain ⟨reach, listed, framed⟩ := c.standing
  obtain ⟨fn, at_, _⟩ := CallProof.chained_all (laid.chained reach c.child listed) c.f framed
  have exact_ : TypeValuesExact (R.cells source) (w.realization source) := cells.exact
  refine laid.row_typed exact_ at_ (reach := c.child.reach) (store := b.store)
    (fun i fd body t site named has exit sink operand => ?_) c.stops (l6Stuck_of_owner owner)
  exact handsTyped_of (b := R.started source start received) (r := w.realization source) typedRowsEnd rows.typed rfl
    site named has exit sink operand (laid.nodes _ _ _ _ _ _ site named has) d.there d.found d.operandKeys d.answers

/-- What is left is an operation's domain, a bound, or a return that gives a
reference back. -/
theorem FirstCut.outsideRemaining (c : FirstCut w source start received env m b y k (.outside why))
    (accepts : R.Accepts source) (rows : RowPremises w source env start received)
    (sites : SitesFormed (R.code source)) (permitted : SitesPermitted (R.code source))
    (room : b.exhausted env = false) (d : FirstAccesses c)
    (laid : letI := R.bodyTypes source
      CallProof.Laid (R.functions source) (R.started source start received) (w.realization source))
    (cells : letI := R.bodyTypes source; CellsMatchTypes (R.cells source) w.variantOf w.okTag w.errTag) :
    stuckOwner why = some .operations ∨ stuckOwner why = some .ownership := by
  rcases c.outsideOwner accepts rows sites permitted with owner | owner | owner | owner | owner
  · exact .inl owner
  · exact absurd owner (c.outsideTyped rows d)
  · exact .inr owner
  · exact absurd owner (c.outsideCalls rows d laid cells)
  · exact absurd owner (c.outsideModeled rows room)

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.SameOperands.walks
#print axioms Kernel.MemberEntry.FirstCut.operationStop
#print axioms Kernel.MemberEntry.FirstCut.outsideOwner
#print axioms Kernel.MemberEntry.FirstCut.outsideModeled
#print axioms Kernel.MemberEntry.FirstCut.outsideTyped
#print axioms Kernel.MemberEntry.FirstCut.outsideCalls
#print axioms Kernel.MemberEntry.FirstCut.outsideRemaining
