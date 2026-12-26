import Whitefoot.MatchProof
import Whitefoot.CellTypes
import Whitefoot.Walk
import Fixtures.Calls

/-!
# The value a dispatch reads

`ValuesWellTyped` says that the value a match or a forwarding construct
dispatches is of its operand's type. `Before` below is the statement as it
stood when it ranged over every reading of the row as an evaluation and a
dispatch: one reading ignores the row, so it held of no code whose run
reaches such a node (`no_dispatch_reached`), and `beforeFalse` shows it false
of a program that is typed.

The statement now takes the node's own evaluation (`Realization.operand`).
`valuesWellTyped` proves it of that program, and `matchStands` proves from it,
with the program's cells matching its types, that the match is not undefined
for want of an arm.

`two_arms` is why `MatchSelectsExactlyOne` asks that the labels are of the
scrutinee's type.
-/

namespace Probe.DispatchValues

open Kernel Probe Probe.Calls

/-! ## The statement over every reading of the row -/

/-- `ValuesWellTyped` over every reading of the node's row as an evaluation
and a dispatch, `values` being the values of a type. -/
def Before {T K C P : Type} [Code C P] (values : T → Owned → Prop) (c : C) (prog : Prog T K) (r : Realization T P)
    (env : Env) : Prop :=
  ∀ (m : Machine P) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T)
    (t : T) (ev : (Held → Row P) → Row P) (k : Held → Row P) (s : Store) (evs : List RowEvent) (h : Held),
    Reaches c env (Machine.start c) m → st ∈ m.strands → st.frames.head? = some fr →
    r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    operandType (b.node i) = some t → Code.rowAt c fr.point fr.act = ev k → Evaluates (fun _ => True) ev →
    execRow st.reach (ev fun x => .finish (.endExecution "" [] x)) m.store [] = .ok s evs (.endExecution "" [] h) →
    ∃ v, h = .owned v ∧ values t v

/-- It holds of no code whose run reaches a match or a forwarding construct:
an evaluation may ignore the row and hand over a value of its own. -/
theorem no_dispatch_reached {T K C P : Type} [Code C P] {values : T → Owned → Prop} {c : C} {prog : Prog T K}
    {r : Realization T P} {env : Env} (h : Before values c prog r env)
    {m : Machine P} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {t : T} (reached : Reaches c env (Machine.start c) m) (strand : st ∈ m.strands)
    (head : st.frames.head? = some fr) (site : r.site fr.point = some (fn, i))
    (named : prog.fn? fn = some f) (body : f.body = some b) (dispatch : operandType (b.node i) = some t) :
    False := by
  obtain ⟨v, hv, _⟩ := h m st fr fn i f b t (fun k => k (.ref ⟨.constant "", []⟩)) (fun _ => Code.rowAt c fr.point fr.act)
    m.store [] (.ref ⟨.constant "", []⟩) reached strand head site named body dispatch rfl
    (fun _ => ReachesWith.here _ trivial) rfl
  exact nomatch hv

/-! ## A program that reaches a match

`x = 1; match x { 1 => return 0; else => return 1 }`, `x` a `u8`. -/

/-- The program's types: `u8`, and the word's. -/
inductive Cell where
  | byte
  | word
  deriving DecidableEq

instance : TypeSys Cell where
  intRange
    | .byte => some (0, 255)
    | .word => some (0, 18446744073709551615)
  variants _ := none
  resultParts _ := none
  step _ _ := none

def cells : TypeCells Cell where
  copy _ := true
  dropStatus _ := .allowed
  fields _ := []
  variants _ := []
  elem _ := none
  window _ := false
  subscript _ := ⟨true, false, fun _ _ i => i⟩
  rangeKind _ := none
  pageSize _ := 1
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive _ := true
  scalar
    | .byte, v => v.isInt 8 false
    | .word, v => v.isInt 64 false
  releaseAction _ := false
  word := .word
  size _ := none
  noValue _ := false

/-- The dispatch on the value read. -/
def select : Held → Row Pt
  | .owned x => if x.intValue = some 1 then .finish (.goto (0, 2)) else .finish (.goto (0, 3))
  | _ => .outside whyReturnRef

def code : Script := ⟨[[
  fun a => .write (v a "x") (.owned (.int 8 false 1)) (.finish (.goto (0, 1))),
  fun a => .consume (v a "x") select,
  fun _ => .finish (.ret [statusOwned 0]),
  fun _ => .finish (.ret [statusOwned 1]) ]]⟩

def arms : List (List Label) := [[.int 1]]

def body : BodyView Cell :=
  { nodes := [.other, .matchOn .byte arms true, .other, .other], statements := [0, 1, 2, 3], entry := 0,
    normalExit := 4, returnSink := 5, vertices := 6,
    succ := fun i =>
      match i with
      | 0 => [1] | 1 => [2, 3] | 2 => [5] | 3 => [5]
      | _ => [],
    contributes := fun _ => [] }

def mainFn : Fn Cell Unit := { name := "main", boundary := ⟨[], [], [], false, [], [], false⟩, body := some body }

def prog : Prog Cell Unit := [mainFn]

theorem main_named : prog.fn? "main" = some mainFn := by
  simp [prog, Prog.fn?, mainFn]

/-- The evaluation of the match's scrutinee, which takes `x`. -/
def operandAt (a : ActId) (k : Option Place × Held → Row Pt) : Row Pt := .consume (v a "x") fun h => k (none, h)

def real : Realization Cell Pt where
  site pt := if pt.1 = 0 then some ("main", pt.2) else none
  entry _ := some (0, 0)
  states _ _ := { tc := cells, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  val _ _ := fun _ => 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1
  operand _ a := operandAt a

/-- Whether the evaluation of the scrutinee hands over a `u8` in this store. -/
def handsByte (reach : StrandReach) (store : Store) (act : ActId) : Bool :=
  let a : Access := { kind := .consume, place := (v act "x").redirectBy reach.redirect }
  match a.defined store reach.writeHolding, store.get? a.place, store.put a.place none with
  | true, some (.owned x), some _ => fitsTy cells .byte x
  | _, _, _ => false

theorem handsByte_typed {reach : StrandReach} {store : Store} {act : ActId} (h : handsByte reach store act = true) :
    HandsTyped cells .byte (operandAt act) reach store := by
  unfold handsByte at h
  simp only at h
  split at h
  · rename_i x s' d g p
    refine Or.inl ⟨none, x, ⟨s', [.access { kind := .consume, place := (v act "x").redirectBy reach.redirect } none],
      fun k => ?_⟩, h⟩
    unfold operandAt
    simp only [execRow, d, g, p]
    rfl
  · cases h

/-- Whether each strand at the match hands over a `u8` there. -/
def typedThere (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.frames.head? with
    | some fr => if fr.point = (0, 1) then handsByte st.reach m.store fr.act else true
    | none => true

theorem walked : walk code {} typedThere (fun _ _ => ()) (fun _ _ => true) 12 () (Machine.start code) = true := by
  decide +kernel

/-- The match is the one node with an operand. -/
theorem at_match {i : Nat} {t : Cell} (h : operandType (body.node i) = some t) : i = 1 ∧ t = .byte := by
  rcases i with _ | _ | _ | _ | i
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h
  · cases h
  · simp [body, BodyView.node, operandType] at h

/-- The premise, of every machine the program reaches. -/
theorem valuesWellTyped : ValuesWellTyped cells code prog real {} := by
  intro m s st fr fn i f b t reached _ look _ _ _ head site named hasBody _ _ operand
  have strand : st ∈ m.strands := List.mem_of_find?_eq_some look
  have there := walk_reaches walked reached
  have site : (if fr.point.1 = 0 then some ("main", fr.point.2) else none) = some (fn, i) := site
  split at site
  · rename_i zero
    cases site
    cases Option.some.inj (main_named.symm.trans named)
    cases hasBody
    obtain ⟨one, rfl⟩ := at_match operand
    have point : fr.point = (0, 1) := Prod.ext zero one
    have here := List.all_eq_true.mp there st strand
    rw [head] at here
    simp only [point, ↓reduceIte] at here
    exact handsByte_typed here
  · cases site

/-- The run reaches the match with the row to run next, so the premise is not
empty there. -/
theorem reached : ∃ (m : Machine Pt) (st : Strand Pt) (fr : Frame Pt), Reaches code {} (Machine.start code) m ∧
    st ∈ m.strands ∧ st.frames.head? = some fr ∧ fr.point = (0, 1) ∧
    st.completed = false ∧ st.pending = [] ∧ st.mode = .run := by
  have h : (match stepAt code {} (Machine.start code) (.strand []) with
      | some m => m.strands.any fun st => match st.frames.head? with
        | some fr => decide (fr.point = (0, 1)) && !st.completed && st.pending.isEmpty &&
          (match st.mode with | .run => true | _ => false)
        | none => false
      | none => false) = true := by decide +kernel
  split at h
  · rename_i m step
    obtain ⟨st, mem, at_⟩ := List.any_eq_true.mp h
    split at at_
    · rename_i fr head
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_iff] at at_
      obtain ⟨⟨⟨point, live⟩, none'⟩, run⟩ := at_
      refine ⟨m, st, fr, Reaches.step _ m m _ step (Reaches.refl m), mem, head, point, live, none', ?_⟩
      split at run
      · assumption
      · cases run
    · cases at_
  · cases h

theorem beforeFalse (values : Cell → Owned → Prop) : ¬ Before values code prog real {} := by
  intro h
  obtain ⟨m, st, fr, run, mem, head, point, _⟩ := reached
  exact no_dispatch_reached h run mem head (fn := "main") (i := 1) (by simp [real, point]) main_named rfl rfl

private theorem fits_cell {t : Cell} {x : Owned} : fitsTy cells t x = cells.scalar t x ∨ fitsTy cells t x = false := by
  cases x with
  | int | float | unit => exact Or.inl (by simp [fitsTy, fitsF, cells])
  | handle | keyed | agg => exact Or.inr (by simp [fitsTy, fitsF, cells])

/-- The program's cells match its types. -/
theorem cellsMatch : CellsMatchTypes cells real.variantOf real.okTag real.errTag := by
  have ints : ∀ (t : Cell) (bits : Nat) (hi : Int), (∀ x, cells.scalar t x = x.isInt bits false) →
      (2 : Int) ^ bits = hi + 1 → ∀ x, fitsTy cells t x = true ↔ ∃ z, x = .int bits false z ∧ 0 ≤ z ∧ z ≤ hi := by
    intro t bits hi scalar top x
    constructor
    · intro fit
      rcases fits_cell (t := t) (x := x) with eq | eq
      · rw [eq, scalar] at fit
        obtain ⟨z, is, inr⟩ := Owned.isInt_iff.mp fit
        simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, top] at inr
        exact ⟨z, is, inr.1, by omega⟩
      · rw [eq] at fit
        cases fit
    · rintro ⟨z, rfl, low, high⟩
      have fits : fitsTy cells t (.int bits false z) = cells.scalar t (.int bits false z) := by
        simp [fitsTy, fitsF, cells]
      rw [fits, scalar]
      refine Owned.isInt_iff.mpr ⟨z, rfl, ?_⟩
      simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, top]
      omega
  refine ⟨rfl, fun _ => rfl, ?_, ?_, ?_, by decide⟩
  · intro t lo hi range
    cases t <;> cases range
    · exact ⟨8, false, ints .byte 8 255 (fun _ => rfl) (by decide)⟩
    · exact ⟨64, false, ints .word 64 18446744073709551615 (fun _ => rfl) (by decide)⟩
  · intro _ _ vars
    cases vars
  · intro _ _ _ parts
    cases parts

/-- The match's row is its evaluation and its selection. -/
theorem matchRow (a : ActId) : MatchRow code real (0, 1) a .byte arms true (real.operand (0, 1) a) fun x => select x.2 := by
  refine ⟨rfl, fun k => ReachesWith.consume _ _ fun h => ReachesWith.here (none, h) trivial, fun q x none_ => ?_,
    fun x => Or.inr ?_⟩
  · simp only [select] at none_
    split at none_ <;> cases none_
  · obtain ⟨q, h⟩ := x
    cases h with
    | owned x =>
      simp only [select]
      split
      · exact RowEnds.finish _ trivial
      · exact RowEnds.finish _ trivial
    | ref => exact RowEnds.outside _ notL6_returnRef
    | range => exact RowEnds.outside _ notL6_returnRef

/-- What the premise is for: at the match no reached row is undefined for a
reason chapter 9 excludes, the want of an arm among them. -/
theorem matchStands {m : Machine Pt} {s : StrandId} {st : Strand Pt} {fr : Frame Pt} (run : Reaches code {} (Machine.start code) m)
    (going : m.ended = none) (look : m.strand? s = some st) (live : st.completed = false) (owes : st.pending = [])
    (mode : st.mode = .run) (head : st.frames.head? = some fr) (point : fr.point = (0, 1)) {why : String}
    (stuck : execRow st.reach (Code.rowAt code fr.point fr.act) m.store [] = .stuck why) : ¬ L6Stuck why := by
  have typed := valuesWellTyped m s st fr "main" 1 mainFn body .byte run going look live owes mode head
    (by simp [real, point]) main_named rfl (by decide) (by decide) rfl
  rw [point] at stuck typed
  exact matchDefined cellsMatch.exact (Option.isNone_iff_eq_none.mp (by decide +kernel)) (matchRow fr.act) typed stuck

/-! ## Why a match's labels are of its scrutinee's type -/

/-- One type that has both a variant and an integer. -/
instance : TypeSys Unit where
  intRange _ := some (3, 3)
  variants _ := some ["a"]
  resultParts _ := none
  step _ _ := none

/-- The match `{ a => .. 3 => .. }` passes ERR-2's judgment, which counts only
the variants of a type that has them, and both arms select a value that shows
the variant `a` and the integer 3. -/
theorem two_arms : (err2Check () [[.variant "a"], [.int 3]] false).isNone = true ∧
    armsSelecting (some "a") (some 3) [[.variant "a"], [.int 3]] false = 2 ∧
    (Label.int 3).ofType () = false := by
  decide +kernel

end Probe.DispatchValues
