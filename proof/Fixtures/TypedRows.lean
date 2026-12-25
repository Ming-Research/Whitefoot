import Whitefoot.TypingProof
import Whitefoot.OverlapCaseProof.Parses
import Whitefoot.FirstCaseProof.Parses
import Fixtures.KernelRfl

/-!
# Rows that `TypedRowsEnd` and `FormedRowsEnd` speak of

The two open statements take conditions of a program: that its rows'
parameters and types agree (`SourceTypes.Sound`), that a row's walk finds no
fault over what its reads give, that its source is formed (`SourceFormed`) and
that the code leads to the row's point. Here each condition is proved of two
programs, at rows their runs reach, and there each statement's conclusion too
(`TypedRowEnds`, `FormedRowEnds`):

- the call row of a member of an overlap site, which stands outside the
  statement's own row;
- the header of a counted loop, which reads its binder and its endpoint, each
  a `u64`;
- a return whose expression applies an operation of the parameters.

The programs are the first case of automatic overlap and the first concurrent
case, with parameters whose operation is the one the return applies. The types
of `SourceTyped` are given at each row by hand (its tape): a counted loop's
endpoint is a binding chapter 7's view has no name for until #1942 changes the
row, so no view of the whole program gives them yet.
-/

namespace Probe.TypedRows

open Kernel RowPoints

/-! ## The programs -/

/-- Why the parameters give nothing for an operand or a name. -/
def whyOutside : String := "outside the fixture's parameters"

def operation : String → List String → List Owned → Except String Owned
  | "std::process::exit_status", [], [.int 8 false c] => .ok (exitStatusValue c)
  | _, _, _ => .error whyOutside

def callee (src : Source) : List String → Callee
  | [n] =>
    if (src.fn? n).isSome then .function n
    else
      match Prelude.objectOp n Owned.handles with
      | some op => .object op
      | none => .unresolved whyOutside
  | ["std", "process", "exit_status"] => .operation "std::process::exit_status"
  | _ => .unresolved whyOutside

def prm : RowParams :=
  { firstCaseParams with operation, callee, outcome := fun _ _ => .error whyOutside }

/-- The overlap case, whose two calls of `store` are a site. -/
def calls : SiteCode := ⟨{ source := overlapCaseSource, params := prm }, overlapCaseSites⟩

/-- The first concurrent case, whose `main` has a counted loop. -/
def loops : SiteCode := ⟨{ source := firstCaseSource, params := prm }, []⟩

/-- The entry of the site's first member, `store(slot: &left, value: 3_u64)`,
the loop's header, and the return of status 0. -/
def memberPt : SourcePt := { fn := "main", pos := [2], caller := some ([], 0) }
def headerPt : SourcePt := { fn := "main", pos := [1], phase := 2 }
def returnPt : SourcePt := { fn := "main", pos := [5, 0, 0] }

/-! ## The runs reach the rows -/

/-- Whether a strand runs the row at a point next. -/
def runs (pt : SourcePt) (x : Strand SourcePt) : Bool :=
  !x.completed && x.pending.isEmpty && (match x.mode with | .run => true | _ => false) &&
    (match x.frames with | f :: _ => f.point == pt | [] => false)

/-- Whether the root context, stepping alone, reaches a machine with a strand
that runs the row at a point next. -/
def seeks (c : SiteCode) (env : Env) (pt : SourcePt) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n + 1, m =>
    m.strands.any (runs pt) ||
      match stepAt c env m (.strand []) with
      | some m' => seeks c env pt n m'
      | none => false

/-- A reached machine has a strand that runs the row at a point next. -/
def Reached (c : SiteCode) (env : Env) (pt : SourcePt) : Prop :=
  ∃ (m : Machine SourcePt) (x : Strand SourcePt) (f : Frame SourcePt) (fs : List (Frame SourcePt)),
    Reaches c env (Machine.start c) m ∧ x ∈ m.strands ∧ x.completed = false ∧ x.pending = [] ∧
      x.mode = .run ∧ x.frames = f :: fs ∧ f.point = pt

theorem reached_of_seeks {c : SiteCode} {env : Env} {pt : SourcePt} :
    ∀ (n : Nat) (m : Machine SourcePt), seeks c env pt n m = true →
      ∃ (m' : Machine SourcePt) (x : Strand SourcePt) (f : Frame SourcePt) (fs : List (Frame SourcePt)),
        Reaches c env m m' ∧ x ∈ m'.strands ∧ x.completed = false ∧ x.pending = [] ∧
          x.mode = .run ∧ x.frames = f :: fs ∧ f.point = pt := by
  intro n
  induction n with
  | zero => intro m h; cases h
  | succ n ih =>
    intro m h
    unfold seeks at h
    rw [Bool.or_eq_true] at h
    rcases h with here | later
    · obtain ⟨x, mem, at_⟩ := List.any_eq_true.mp here
      unfold runs at at_
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at at_
      obtain ⟨⟨⟨live, none'⟩, mode⟩, point⟩ := at_
      have run : x.mode = .run := by
        split at mode
        · assumption
        · cases mode
      split at point
      · rename_i f fs frames
        exact ⟨m, x, f, fs, .refl m, mem, live, none', run, frames, eq_of_beq point⟩
      · cases point
    · split at later
      · rename_i m' step
        obtain ⟨n', x, f, fs, reach, rest⟩ := ih m' later
        exact ⟨n', x, f, fs, .step _ _ _ _ step reach, rest⟩
      · cases later

theorem member_reached : Reached calls overlapTaken memberPt :=
  reached_of_seeks 10 _ (by decide +kernel)

theorem return_reached : Reached calls {} returnPt :=
  reached_of_seeks 40 _ (by decide +kernel)

theorem header_reached : Reached loops {} headerPt :=
  reached_of_seeks 20 _ (by decide +kernel)

/-- The code leads to a point its run reaches. -/
theorem Reached.arrives {c : SiteCode} {env : Env} {pt : SourcePt} (h : Reached c env pt) : Arrives c pt := by
  obtain ⟨m, x, f, fs, reach, mem, _, _, _, frames, rfl⟩ := h
  exact (placed_reaches reach x mem).1 f (by rw [frames]; exact List.mem_cons_self)

/-! ## Their types -/

/-- The types the rows read and give. -/
inductive Cell where
  | word
  | byte
  | unit
  | truth
  | status
  deriving DecidableEq

def cells : TypeCells Cell where
  copy _ := true
  dropStatus _ := .allowed
  fields
    | .status => [.byte]
    | _ => []
  variants
    | .truth => [[], []]
    | _ => []
  elem _ := none
  window _ := false
  subscript _ := ⟨true, false, fun _ _ i => i⟩
  rangeKind _ := none
  pageSize _ := 1
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive
    | .word | .byte | .unit => true
    | _ => false
  scalar
    | .word, v => v.isInt 64 false
    | .byte, v => v.isInt 8 false
    | .unit, v => v.isUnit
    | _, _ => false
  releaseAction _ := false
  word := .word

def rowType : String → List String → List Cell → Option Cell
  | "std::process::exit_status", [], [.byte] => some .status
  | _, _, _ => none

def types : SourceTypes Cell where
  literal
    | .int 64 false _ => some .word
    | .int 8 false _ => some .byte
    | .unit => some .unit
    | _ => none
  truth := .truth
  row := rowType
  construction _ := none
  runs _ _ := false

theorem fits_scalar {t : Cell} (prim : cells.primitive t = true) (v : Owned) :
    fitsTy cells t v = true ↔ cells.scalar t v = true := by
  constructor
  · intro fit
    rcases fits_cases fit with ⟨_, scalar⟩ | ⟨handle, _⟩ | ⟨_, _, _, _, np, _, _⟩
    · exact scalar
    · cases handle
    · rw [prim] at np
      cases np
  · intro scalar
    have none' : ∀ heap tag ps, cells.scalar t (.agg heap tag ps) = false := by cases t <;> intros <;> rfl
    have noHandle : ∀ o, cells.scalar t (.handle o) = false := by cases t <;> intros <;> rfl
    have noMap : ∀ s, cells.scalar t (.keyed s) = false := by cases t <;> intros <;> rfl
    cases v with
    | int | float | unit => simp [fitsTy, fitsF, prim, scalar]
    | handle o => rw [noHandle] at scalar; cases scalar
    | keyed s => rw [noMap] at scalar; cases scalar
    | agg heap tag ps => rw [none'] at scalar; cases scalar

theorem word_fits (v : Owned) : fitsTy cells .word v = true ↔ v.isInt 64 false = true :=
  fits_scalar rfl v

theorem truth_fits (v : Owned) (fit : fitsTy cells .truth v = true) :
    v = .agg false 0 .nil ∨ v = .agg false 1 .nil := by
  rcases fits_cases fit with ⟨prim, _⟩ | ⟨handle, _⟩ | ⟨heap, tag, parts, rfl, _, _, variant⟩
  · cases prim
  · cases handle
  · obtain ⟨rfl, fs, at_, fields⟩ := variant rfl (by decide)
    have bare : fs = [] ∧ (tag = 0 ∨ tag = 1) := by
      rcases tag with _ | _ | tag
      · exact ⟨(Option.some.inj at_).symm, .inl rfl⟩
      · exact ⟨(Option.some.inj at_).symm, .inr rfl⟩
      · simp [cells] at at_
    obtain ⟨rfl, tags⟩ := bare
    cases parts with
    | nil =>
      rcases tags with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | full | vacant => simp [partsFitF] at fields

theorem status_fits {z : Int} (h : inRange 8 false z = true) : fitsTy cells .status (exitStatusValue z) = true := by
  have eq : fitsTy cells .status (exitStatusValue z) = (inRange 8 false z && true) := by kernel_rfl
  rw [eq, h]
  rfl

/-- The types agree with the parameters. -/
theorem sound (src : Source) : types.Sound cells prm src where
  word := word_fits
  truth := truth_fits
  operation := by
    intro row targs ts t vs is fit
    change rowType row targs ts = some t at is
    unfold rowType at is
    split at is
    · cases is
      obtain ⟨v, rfl, one⟩ : ∃ v, vs = [v] ∧ fitsTy cells .byte v = true := by
        cases vs with
        | nil => simp [allFit] at fit
        | cons v rest =>
          cases rest with
          | nil => exact ⟨v, rfl, by simpa [allFit] using fit⟩
          | cons => simp [allFit] at fit
      obtain ⟨z, rfl, range⟩ := Owned.isInt_iff.mp ((fits_scalar rfl v).mp one)
      have eq : prm.operation "std::process::exit_status" [] [.int 8 false z] = .ok (exitStatusValue z) := by
        kernel_rfl
      rw [eq]
      exact status_fits range
    · cases is
  outcome := by
    intro v why h
    have h : (.error whyOutside : Except String (Bool × Owned)) = .error why := h
    cases h
    decide +kernel

/-! ## The rows and what they end with -/

/-- Whether a row reads nothing and ends with a control that begins no atomic
statement. -/
def calm : Row SourcePt → Bool
  | .write _ _ n => calm n
  | .finish (.atomicBegin ..) => false
  | .finish _ => true
  | _ => false

/-- What the statements ask of a row, whatever its point. -/
structure Ends (tape : Tape Cell) (row : Row SourcePt) : Prop where
  goes : Goes cells tape row
  formed : RowEnds (fun _ => True) (fun why => stuckOwner why ≠ some .form) row
  begins : RowFinishes (fun ctl => ∀ o h n, ctl ≠ .atomicBegin o h n) row

theorem calm_ends {tape : Tape Cell} : ∀ {row : Row SourcePt}, calm row = true → Ends tape row
  | .write p v n, h =>
    have e := calm_ends (row := n) h
    ⟨.write _ p v n e.goes, .write p v n e.formed, .write p v n e.begins⟩
  | .finish ctl, h => by
    refine ⟨.finish _ ctl, .finish ctl trivial, .finish ctl fun o a n is => ?_⟩
    rw [is] at h
    simp [calm] at h
  | .read .., h | .consume .., h | .claim .., h | .outside .., h => by simp [calm] at h

/-- The row after its first two reads give two words. -/
def after (row : Row SourcePt) (a b : Int) : Row SourcePt :=
  match row with
  | .read _ k =>
    match k (.owned (.int 64 false a)) with
    | .read _ k' => k' (.owned (.int 64 false b))
    | r => r
  | r => r

/-- The header reads the binder and the upper endpoint, and enters the body or
leaves the loop. -/
theorem header_row (act : ActId) : loops.rowAt headerPt act =
    .read (Place.binding act (binderName "index" [1, 0])) fun i =>
      .read (Place.binding act (binderName "%upper" [1])) fun u =>
        match i, u with
        | .owned (.int 64 false iv), .owned (.int 64 false uv) =>
          if iv < uv then after (loops.rowAt headerPt act) 0 1 else after (loops.rowAt headerPt act) 0 0
        | _, _ => .outside "a counted loop binder that is no u64" := by
  kernel_rfl

theorem enters (act : ActId) : calm (after (loops.rowAt headerPt act) 0 1) = true := by kernel_rfl
theorem leaves (act : ActId) : calm (after (loops.rowAt headerPt act) 0 0) = true := by kernel_rfl

/-- The kinds of the header's two reads. -/
def words : Tape Cell := [some (.value .word), some (.value .word)]

theorem word_of {h : Held} (admits : Kind.admitsAt cells (some (.value Cell.word)) h) :
    ∃ z, h = .owned (.int 64 false z) := by
  obtain ⟨v, rfl, fit⟩ := Kind.admits_value admits
  obtain ⟨z, rfl, _⟩ := Owned.isInt_iff.mp ((word_fits v).mp fit)
  exact ⟨z, rfl⟩

theorem header_ends (act : ActId) : Ends words (loops.rowAt headerPt act) := by
  have inside := calm_ends (tape := []) (enters act)
  have outside := calm_ends (tape := []) (leaves act)
  rw [header_row]
  refine ⟨.read _ _ _ _ fun i hi => .read _ _ _ _ fun u hu => ?_, .read _ _ fun i => .read _ _ fun u => ?_,
    .read _ _ fun i => .read _ _ fun u => ?_⟩
  · obtain ⟨a, rfl⟩ := word_of hi
    obtain ⟨b, rfl⟩ := word_of hu
    dsimp only
    split
    · exact inside.goes
    · exact outside.goes
  · try dsimp only
    split
    · split
      · exact inside.formed
      · exact outside.formed
    · exact .outside _ (by decide +kernel)
  · try dsimp only
    split
    · split
      · exact inside.begins
      · exact outside.begins
    · exact .outside _

theorem member_ends (act : ActId) : Ends [] (calls.rowAt memberPt act) :=
  calm_ends (by kernel_rfl)

theorem return_ends (act : ActId) : Ends [] (calls.rowAt returnPt act) :=
  calm_ends (by kernel_rfl)

/-! ## The conclusions there -/

/-- The conclusion of `TypedRowsEnd`, of a row that dispatches on nothing. -/
theorem typed_ends {code : SiteCode} {pt : SourcePt} {act : ActId} {tape : Tape Cell}
    (ends : Ends tape (code.rowAt pt act))
    (operand : sourceOperand code pt act = fun k => k (none, .owned .unit))
    (walked : StateT.run (operandWalk types cells code pt) tape = .ok (.value .unit, tape)) :
    TypedRowEnds types cells code pt act tape := by
  refine ⟨fun _ => ends.goes, fun _ o h n _ may => absurd rfl (may _ ends.begins o h n), fun κ is => ?_⟩
  rw [walked] at is
  dsimp only at is
  rw [← is, operand]
  exact .here _ _ (by decide +kernel : fitsTy cells .unit .unit = true)

theorem formed_ends {code : SiteCode} {pt : SourcePt} {act : ActId} {tape : Tape Cell}
    (ends : Ends tape (code.rowAt pt act)) : FormedRowEnds code pt act :=
  ⟨ends.formed, fun o h n _ may => absurd rfl (may _ ends.begins o h n)⟩

/-- `TypedRowsEnd` at a member's call row: its conditions and its conclusion. -/
theorem member_typed : Reached calls overlapTaken memberPt ∧
    types.Sound cells calls.base.params calls.base.source ∧
    (codeWalk types cells calls memberPt).sound [] = true ∧ ∀ act, TypedRowEnds types cells calls memberPt act [] :=
  ⟨member_reached, sound _, by decide +kernel,
    fun act => typed_ends (member_ends act) (by kernel_rfl) (by kernel_rfl)⟩

/-- `TypedRowsEnd` at the header that reads a `u64` endpoint. -/
theorem header_typed : Reached loops {} headerPt ∧
    types.Sound cells loops.base.params loops.base.source ∧
    (codeWalk types cells loops headerPt).sound words = true ∧
    ∀ act, TypedRowEnds types cells loops headerPt act words :=
  ⟨header_reached, sound _, by decide +kernel,
    fun act => typed_ends (header_ends act) (by kernel_rfl) (by kernel_rfl)⟩

/-- `TypedRowsEnd` at a row that applies an operation. -/
theorem return_typed : Reached calls {} returnPt ∧
    types.Sound cells calls.base.params calls.base.source ∧
    (codeWalk types cells calls returnPt).sound [] = true ∧ ∀ act, TypedRowEnds types cells calls returnPt act [] :=
  ⟨return_reached, sound _, by decide +kernel,
    fun act => typed_ends (return_ends act) (by kernel_rfl) (by kernel_rfl)⟩

-- The walk is no formality: an endpoint of another type is a fault.
#guard (codeWalk types cells loops headerPt).sound [some (.value .word), some (.value .byte)] != true

/-! ## The sources are formed -/

/-- What a derived source gives by itself. -/
theorem formed_of {bytes : Bytes} {tree : Tree} {toks : List Tok}
    (parses : judgeRecord .source bytes = .derived tree toks)
    (main : ((readSource tree).fn? "main").isSome = true)
    (placed : ((readSource tree).fns.all fun f =>
      (positionsIn ((f.body.map (·.tokens.length)).sum + 1) f.body []).all fun pos =>
        (stmtAt f.body pos).all fun s => statementPlaced f pos s.stmt) = true) :
    SourceFormed prm (readSource tree) where
  derived := by
    intro d mem
    obtain ⟨item, at_, head⟩ := List.mem_filterMap.mp (show d ∈ tree.kids.filterMap _ from mem)
    refine ⟨.source, bytes, tree, toks, parses, item, at_, ?_⟩
    have head : (item.kids.filter (·.prod != "")).head? = some d := head
    have kept : d ∈ item.kids.filter (·.prod != "") := by
      cases named : item.kids.filter (·.prod != "") with
      | nil => rw [named] at head; cases head
      | cons e es =>
        rw [named] at head
        obtain rfl := Option.some.inj head
        exact List.mem_cons_self
    exact (List.mem_filter.mp kept).1
  functions := by
    intro f mem
    obtain ⟨d, at_, is⟩ := List.mem_map.mp
      (show f ∈ ((readSource tree).decls.filter (·.prod == "fn_decl")).map readFn from mem)
    obtain ⟨decl, prod⟩ := List.mem_filter.mp at_
    exact ⟨d, decl, eq_of_beq prod, is⟩
  main := main
  placed := fun f mem pos at_ => List.all_eq_true.mp (List.all_eq_true.mp placed f mem) pos at_
  callee := by
    intro path why h
    change callee _ path = .unresolved why at h
    have outside : stuckOwner whyOutside ≠ some .form := by decide +kernel
    unfold callee at h
    split at h
    · split at h
      · cases h
      · split at h <;> cases h
        exact outside
    · cases h
    · cases h
      exact outside
  operation := by
    intro row targs vs why h
    change operation row targs vs = .error why at h
    unfold operation at h
    split at h <;> cases h
    decide +kernel
  outcome := by
    intro v why h
    have h : (.error whyOutside : Except String (Bool × Owned)) = .error why := h
    cases h
    decide +kernel

theorem calls_formed : SourceFormed calls.base.params calls.base.source := by
  obtain ⟨toks, parses⟩ := overlapCaseParses
  exact formed_of parses (by decide +kernel) (by decide +kernel)

theorem loops_formed : SourceFormed loops.base.params loops.base.source := by
  obtain ⟨toks, parses⟩ := firstCaseParses
  exact formed_of parses (by decide +kernel) (by decide +kernel)

/-- `FormedRowsEnd` at a member's call row: its conditions and its
conclusion. -/
theorem member_formed : SourceFormed calls.base.params calls.base.source ∧ Arrives calls memberPt ∧
    ∀ act, FormedRowEnds calls memberPt act :=
  ⟨calls_formed, member_reached.arrives, fun act => formed_ends (member_ends act)⟩

/-- `FormedRowsEnd` at a row that reads. -/
theorem header_formed : SourceFormed loops.base.params loops.base.source ∧ Arrives loops headerPt ∧
    ∀ act, FormedRowEnds loops headerPt act :=
  ⟨loops_formed, header_reached.arrives, fun act => formed_ends (header_ends act)⟩

end Probe.TypedRows
