import Whitefoot.TypingStatements
import Fixtures.FirstCaseCalls

/-!
# The first concurrent case is typed

`SourceTyped` is a premise of the composition on the source and its views
(#762, #1225 owe it of every accepted program). Here all of it is proved of
the first concurrent case (`first_typed`), over the views its code is proved to
realize: chapter 7's (`firstCaseBodies`, `firstCaseNodeOf`) and chapter 9's
(`Probe.FirstCaseCalls`).

- The types agree with the rows' parameters (`sound`).
- At each of the 21 points the walk of the row, and that of its guard, finds no
  fault over what the node's accesses give, for every activation and every key
  width. The rows of a counted loop, of a guard that applies `!=` and of a
  return that keeps its value in a binding of its own are among them.
- No node of the program dispatches, so the clause of operands asks nothing
  here; `DispatchTyped.lean` shows it at a `propagate` and at two matches.
-/

namespace Probe.FirstCaseTyped

open Kernel
open Probe.Dedup (siteIn_mem)
open Probe.FirstCaseCalls (bodyMain bodyWait fnMain fnWait prog real layout)

/-- The first case's code as a site code with no site. -/
def code : SiteCode := ⟨{ source := firstCaseSource, params := firstCaseParams }, []⟩

/-- The first case's cells with the type of a condition, `Bool`, which its
bodies do not name: an enum of two bare variants [TYPE-1]. -/
def cells : TypeCells String :=
  { firstCaseCells with variants := fun t => if t == "Bool" then [[], []] else [] }

def rowType : String → List String → List String → Option String
  | "!=", [], ["u64", "u64"] => some "Bool"
  | "std::process::exit_status", [], ["u8"] => some "std::process::ExitStatus"
  | _, _, _ => none

def types : SourceTypes String where
  literal
    | .int 64 false _ => some "u64"
    | .int 8 false _ => some "u8"
    | .unit => some "unit"
    | _ => none
  truth := "Bool"
  row := rowType
  construction _ := none
  runs _ _ := none

/-! ## The types agree with the parameters -/

theorem word_fits (v : Owned) : fitsTy cells "u64" v = true ↔ v.isInt 64 false = true := by
  have scalar : cells.scalar "u64" v = v.isInt 64 false := by simp [cells, firstCaseCells]
  have prim : cells.primitive "u64" = true := by decide +kernel
  constructor
  · intro fit
    rcases fits_cases fit with ⟨_, is⟩ | ⟨handle, _⟩ | ⟨_, _, _, _, np, _, _⟩
    · rwa [scalar] at is
    · exact absurd handle (by decide +kernel)
    · rw [prim] at np
      cases np
  · intro is
    rw [← scalar] at is
    obtain ⟨z, rfl, _⟩ := Owned.isInt_iff.mp (scalar.symm.trans is)
    simp [fitsTy, fitsF, prim, is]

theorem byte_fits {v : Owned} (fit : fitsTy cells "u8" v = true) : ∃ z, v = .int 8 false z ∧ inRange 8 false z = true := by
  have scalar : cells.scalar "u8" v = v.isInt 8 false := by simp [cells, firstCaseCells]
  rcases fits_cases fit with ⟨_, is⟩ | ⟨handle, _⟩ | ⟨_, _, _, _, np, _, _⟩
  · exact Owned.isInt_iff.mp (scalar.symm.trans is)
  · exact absurd handle (by decide +kernel)
  · exact absurd np (by decide +kernel)

theorem truth_fits (v : Owned) (fit : fitsTy cells "Bool" v = true) :
    v = .agg false 0 .nil ∨ v = .agg false 1 .nil := by
  rcases fits_cases fit with ⟨prim, _⟩ | ⟨handle, _⟩ | ⟨heap, tag, parts, rfl, _, _, variant⟩
  · exact absurd prim (by decide +kernel)
  · exact absurd handle (by decide +kernel)
  · obtain ⟨rfl, fs, at_, fields⟩ := variant rfl (by decide +kernel)
    have two : cells.variants "Bool" = [[], []] := by decide +kernel
    rw [two] at at_
    have bare : fs = [] ∧ (tag = 0 ∨ tag = 1) := by
      rcases tag with _ | _ | tag
      · exact ⟨(Option.some.inj at_).symm, .inl rfl⟩
      · exact ⟨(Option.some.inj at_).symm, .inr rfl⟩
      · simp at at_
    obtain ⟨rfl, tags⟩ := bare
    cases parts with
    | nil =>
      rcases tags with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | full | vacant => simp [partsFitF] at fields

theorem bool_fits : ∀ b : Bool, fitsTy cells "Bool" (Owned.bool b) = true
  | true => by decide +kernel
  | false => by decide +kernel

theorem status_fits {z : Int} (h : inRange 8 false z = true) :
    fitsTy cells "std::process::ExitStatus" (exitStatusValue z) = true := by
  have eq : fitsTy cells "std::process::ExitStatus" (exitStatusValue z) = ((inRange 8 false z || false) && true) := by
    kernel_rfl
  rw [eq, h]
  rfl

/-- `!=` gives a truth value at any two operands. -/
theorem differ (a b : Owned) : firstCaseParams.operation "!=" [] [a, b] = .ok (Owned.bool (neqValue a b)) := by
  kernel_rfl

theorem reports (z : Int) :
    firstCaseParams.operation "std::process::exit_status" [] [.int 8 false z] = .ok (exitStatusValue z) := by
  kernel_rfl

theorem one_fits {t : String} {vs : List Owned} (fit : allFit cells [t] vs = true) :
    ∃ v, vs = [v] ∧ fitsTy cells t v = true := by
  cases vs with
  | nil => simp [allFit] at fit
  | cons v rest =>
    cases rest with
    | nil => exact ⟨v, rfl, by simpa [allFit] using fit⟩
    | cons => simp [allFit] at fit

theorem two_fit {t u : String} {vs : List Owned} (fit : allFit cells [t, u] vs = true) : ∃ v w, vs = [v, w] := by
  cases vs with
  | nil => simp [allFit] at fit
  | cons v rest =>
    simp only [allFit, Bool.and_eq_true] at fit
    obtain ⟨w, rfl, _⟩ := one_fits (t := u) (by simpa [allFit] using fit.2)
    exact ⟨v, w, rfl⟩

theorem sound : types.Sound cells code.base.params code.base.source where
  word := word_fits
  truth := truth_fits
  operation := by
    intro row targs ts t vs is fit
    change rowType row targs ts = some t at is
    show match firstCaseParams.operation row targs vs with
      | .ok v => fitsTy cells t v = true
      | .error why => stuckOwner why ≠ some .typing
    unfold rowType at is
    split at is
    · cases is
      obtain ⟨v, w, rfl⟩ := two_fit fit
      rw [differ]
      exact bool_fits _
    · cases is
      obtain ⟨v, rfl, one⟩ := one_fits fit
      obtain ⟨z, rfl, range⟩ := byte_fits one
      rw [reports]
      exact status_fits range
    · cases is
  outcome := by
    intro v why h
    have h : (.error "the first case propagates nothing" : Except String (Bool × Owned)) = .error why := h
    cases h
    decide +kernel

/-! ## The rows and the guard -/

/-- Whether the walk of the row at a point, and that of the guard where its node
begins an atomic statement, find no fault over the node's accesses. -/
def typedAt (act : ActId) (kw : KeyWidths) (pt : SourcePt) (fn j : Nat) : Bool :=
  match nodeAtIns cells firstCaseBodies firstCaseNoFacts firstCaseIns fn j with
  | some (c, a, node) =>
    (codePlan types cells code pt act).sound cells c.body (types.runs fn) (nodeTape kw c (types.runs fn) a node) &&
      (!node.beginsAtomic || (headerWalk types cells code pt).sound (guardTape kw c (types.runs fn) a node))
  | none => false

/-- The analysis's states do not depend on the type of a condition, which the
bodies do not name. -/
theorem ins_eq : ∀ fn b, firstCaseBodies[fn]? = some b →
    firstCaseIns fn b = (analyzeBody cells (firstCaseNoFacts fn) b).pass.ins := by
  have mains : firstCaseIns 0 FirstCaseBody.main =
      (analyzeBody cells (firstCaseNoFacts 0) FirstCaseBody.main).pass.ins := by decide +kernel
  have waits : firstCaseIns 1 FirstCaseBody.waitUntilSet =
      (analyzeBody cells (firstCaseNoFacts 1) FirstCaseBody.waitUntilSet).pass.ins := by decide +kernel
  intro fn b h
  match fn with
  | 0 => cases h; exact mains
  | 1 => cases h; exact waits
  | n + 2 => simp [firstCaseBodies] at h

#guard firstCaseNodes.length == 21

/-- No walk finds a fault at any point, whatever the activation and the widths
of keys. -/
theorem points_typed (act : ActId) (kw : KeyWidths) :
    (firstCaseNodes.all fun e => typedAt act kw e.1 e.2.1 e.2.2) = true := by
  kernel_rfl

theorem typed_at {pt : SourcePt} {fn j : Nat} {c : Ctx String} {a : AState String} {node : Node String}
    (act : ActId) (kw : KeyWidths) (point : firstCaseNodeOf pt = some (fn, j))
    (there : nodeAt? cells firstCaseBodies firstCaseNoFacts fn j = some (c, a, node)) :
    (codePlan types cells code pt act).sound cells c.body (types.runs fn) (nodeTape kw c (types.runs fn) a node) = true ∧
      (node.beginsAtomic = true → (headerWalk types cells code pt).sound (guardTape kw c (types.runs fn) a node) = true) := by
  obtain ⟨e, found, is⟩ := Option.map_eq_some_iff.mp
    (show (firstCaseNodes.find? (·.1 == pt)).map (·.2) = some (fn, j) from point)
  have same := List.find?_some found
  have same : (e.1 == pt) = true := same
  have one := List.all_eq_true.mp (points_typed act kw) e (List.mem_of_find?_eq_some found)
  obtain ⟨p, q⟩ := e
  have is : q = (fn, j) := is
  subst is
  have one : typedAt act kw p fn j = true := one
  obtain rfl : p = pt := eq_of_beq same
  have look := (nodeAtIns_eq ins_eq fn j).trans there
  unfold typedAt at one
  rw [look] at one
  obtain ⟨row, guard⟩ := Bool.and_eq_true_iff.mp (show (_ && _) = true from one)
  refine ⟨row, fun begins => ?_⟩
  rw [begins] at guard
  exact guard

/-! ## The whole condition -/

/-- No node of the program is a match or a forwarding construct. -/
theorem no_dispatch {name : String} {f : Fn String Unit} {b : BodyView String} (found : prog.fn? name = some f)
    (body : f.body = some b) (i : Nat) : operandType (b.node i) = none := by
  have plain : ∀ b ∈ [bodyMain, bodyWait], ∀ n ∈ b.nodes, operandType n = none := by
    intro b mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [bodyMain, bodyWait, operandType]
  have mem : f ∈ prog := List.mem_of_find?_eq_some found
  have named : b ∈ [bodyMain, bodyWait] := by
    simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · cases body
      exact List.mem_cons_self
    · cases body
      exact List.mem_cons_of_mem _ List.mem_cons_self
  unfold BodyView.node
  rw [List.getD_eq_getElem?_getD]
  cases at_ : b.nodes[i]? with
  | none => rfl
  | some n => exact plain b named n (List.mem_of_getElem? at_)

/-- `SourceTyped` of the first concurrent case, over chapter 7's view and
chapter 9's. -/
theorem first_typed :
    SourceTyped types code cells firstCaseNoFacts firstCaseBodies firstCaseNodeOf prog real.site where
  sound := sound
  tables := by
    constructor
    · intro t prim
      simp only [cells, firstCaseCells, Bool.or_eq_true, beq_iff_eq] at prim
      rcases prim with (rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩
    · intro _ _ key; cases key
    · intro _ _ _ _ _ _ found; cases found
  rows := fun _ act _ _ _ _ _ point there => (typed_at act sourceWidths point there).1
  guards := fun _ _ _ _ _ _ point there begins => (typed_at ([], 0) sourceWidths point there).2 begins
  operands := by
    intro pt fn j c a node name i f b t _ _ _ found body _ _ is
    rw [no_dispatch found body i] at is
    cases is

-- The nodes are not interchangeable: the header reads its binder and its
-- endpoint, and the preheader's node only the lower capture.
#guard !typedAt ([], 0) (keyWidths firstCaseValues).key { fn := "main", pos := [1], phase := 2 } 0 1

end Probe.FirstCaseTyped
