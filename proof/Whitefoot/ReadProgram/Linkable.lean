module

public import Whitefoot.ReadProgram.Started
public import Whitefoot.Prelude.LinkedLayout
public import Whitefoot.TypeProof.ActualCells
public import Whitefoot.TypeProof.RootCycles

/-! # Building supplied rows before choosing the execution inputs -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem shape {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    sel.fn.name = app.name ∧ sel.fn.boundary.supplied = true ∧ sel.fn.host = false ∧
    sel.fn.body = none ∧ (∃ t, sel.fn.boundary.results = [t]) ∧
    ((function? app.name).map (fun f => f.header.params.length) = some 1 →
      ∃ p, sel.fn.boundary.params = [p]) := by
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  have name : f.name = app.name := by
    unfold function? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, read, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨ty, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    refine ⟨name, rfl, rfl, rfl, ⟨ty, rfl⟩, ?_⟩
    intro one
    rw [found, Option.map_some] at one
    obtain ⟨param, header⟩ := List.length_eq_one_iff.mp (Option.some.inj one)
    rw [header, List.mapM_cons] at read
    obtain ⟨p, _, tail⟩ := Option.bind_eq_some_iff.mp read
    exact ⟨p, (show [p] = ps from Option.some.inj tail).symm⟩
  · contradiction

def namedImplementations : List String :=
  ["swap", "decision_cell_new", "decision_cell_read", "claim_written", "claim_killed",
   "map_new", "map_count", "key_set_insert", "key_set_read_key", "key_set_new",
   "key_set_bytes", "map_scan", "map_scan_within"]

set_option maxHeartbeats 2000000 in
private theorem fallback (tc : TypeCells Ty) (fn : Fn Ty RelClause) (entry next : SourcePt)
    (mem : fn.name ∈ namedImplementations) :
    windowRows.find? (·.op.spelling == fn.name) = none ∧
    (supplyNamed tc {} fn entry next).isSome = true := by
  have away : ∀ n ∈ namedImplementations, windowRows.find? (·.op.spelling == n) = none := by
    intro n h
    simp only [namedImplementations, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> rfl
  refine ⟨away _ mem, ?_⟩
  simp only [namedImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold supplyNamed
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

def objectImplementations : List String :=
  ["shared_new", "shared_share", "shared_read", "shared_read_share", "shared_close",
   "frozen_new", "frozen_share", "decision_cell_share", "release", "map_clear"]

def boxImplementations : List String :=
  ["box_new", "box_array_filled", "box_segments_filled"]

set_option maxHeartbeats 2000000 in
private theorem objectArity {n : String} (mem : n ∈ objectImplementations) :
    (function? n).map (fun f => f.header.params.length) = some 1 := by
  simp only [objectImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide

set_option maxHeartbeats 2000000 in
private theorem objectRow (tc : TypeCells Ty) (fn : Fn Ty RelClause)
    (p : BoundaryParam Ty) (entry next : SourcePt) (mem : fn.name ∈ objectImplementations) :
    ∃ d, supplyObject tc fn p entry next = some d := by
  simp only [objectImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold supplyObject
  rcases mem with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> exact ⟨_, rfl⟩

private theorem boxRow {n : String} (mem : n ∈ boxImplementations)
    (tc : TypeCells Ty) (ts : List Ty) (cs : List CArg) (t : Ty) :
    windowRows.find? (·.op.spelling == n) = none ∧
    ∃ build, construction (P := SourcePt) tc n ts cs t = some build := by
  simp only [boxImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h <;> subst n <;> exact ⟨rfl, _, rfl⟩

def coveredImplementations := objectImplementations ++ (boxImplementations ++ namedImplementations)

/-- A successful specialization suffices for these implementations, including
the two-row input functions. No execution or successful return is required. -/
theorem builds {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (known : app.name ∈ coveredImplementations) (i : Nat) :
    ∃ d, supply (executionCells inv {}) {} sel.fn app.types sel.consts
      (suppliedPt i) (resumePt i) = some d := by
  obtain ⟨name, supplied, host, body, ⟨t, results⟩, single⟩ := shape chosen
  unfold supply
  rw [ite_eq_left (by simp [supplied, host, body, results])]
  dsimp only
  simp only [coveredImplementations, List.mem_append] at known
  rcases known with obj | box | other
  · obtain ⟨p, params⟩ := single (objectArity obj)
    rw [← name] at obj
    obtain ⟨d, made⟩ := objectRow (executionCells inv {}) sel.fn p (suppliedPt i) (resumePt i) obj
    simp only [params, made]
    exact ⟨_, rfl⟩
  · rw [← name] at box
    obtain ⟨away, build, made⟩ := boxRow box (executionCells inv {}) app.types sel.consts t
    rw [away, results]
    split <;> first | exact ⟨_, rfl⟩ | skip
    all_goals
      simp only [List.head?_cons, Option.bind_some, made]
      exact ⟨_, rfl⟩
  · rw [← name] at other
    obtain ⟨away, ok⟩ := fallback (executionCells inv {}) sel.fn (suppliedPt i) (resumePt i) other
    rw [away, results]
    split <;> first | exact ⟨_, rfl⟩ | skip
    all_goals
      simp only [List.head?_cons, Option.bind_some]
      split
      · exact ⟨_, rfl⟩
      · exact Option.isSome_iff_exists.mp ok

theorem linkRemaining {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (remaining : ∀ i app s, r.outer.apps[i]? = some (app, s) →
      app.name ∉ coveredImplementations →
      ∀ z, specializationOf app.name app.types app.consts r.built.parts.inv = some z →
      s.fn.boundary = z.fn.boundary →
      ∃ d, supply (executionCells r.built.parts.inv {}) {} z.fn app.types z.consts
        (suppliedPt i) (resumePt i) = some d)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine link (numbered read).2 library ?_ inputs
  intro i app s index z chosen boundary
  by_cases known : app.name ∈ coveredImplementations
  · exact builds chosen known i
  · exact remaining i app s index known z chosen boundary

/-- For programs whose only supplied calls are in this set, link success
follows from the reading without any additional row construction premise. -/
theorem linkCovered {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (covered : ∀ pair ∈ r.outer.apps, pair.1.name ∈ coveredImplementations)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine linkRemaining read library ?_ inputs
  intro i app s index missing
  exact False.elim (missing (covered (app, s) (List.mem_of_getElem? index)))

#print axioms linkCovered
#print axioms linkRemaining


def fixedStorage : List String :=
  ["array_filled", "slots_new", "ring_new", "slots_from_array", "slots_into_array"]

def boxedStorage : List String := ["box_slots_new", "box_ring_new", "box_paged_new"]

private def declaredBox (name : String) : Option Ty := do
  let f ← function? name
  let result ← f.header.results.head?
  let t ← (elabTy f.scope none default result.ty).toOption
  boxContent t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem boxedHeader {name : String} (mem : name ∈ boxedStorage) :
    (declaredBox name).isSome = true := by
  simp only [boxedStorage, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h <;> subst name <;> decide +kernel

/-- Substituting the element type of a boxed window preserves the outer
Box constructor of the PRE-1 result. -/
theorem boxedResult {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (mem : app.name ∈ boxedStorage) {t : Ty} (result : sel.fn.boundary.results = [t]) :
    ∃ inner, boxContent t = some inner := by
  have header := boxedHeader mem
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · rename_i slot slots
    obtain ⟨ty, read, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨raw, parsed, substTy⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    have eq : ty = t := (List.cons.inj result).1
    simp only [declaredBox, found, Option.bind_eq_bind, Option.bind_some, slots,
      List.head?_cons, parsed] at header
    rw [← eq, ← Option.some.inj substTy]
    unfold boxContent at header
    split at header
    · exact ⟨_, rfl⟩
    · contradiction
  · contradiction

private def declaredKinds (name : String) :=
  (function? name).map fun f => (expandParams f.scope f.header.generics).map L3.kindOf

private theorem readKinds {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    declaredKinds app.name = some
      ((app.types.map XArg.ty ++ sel.consts.map XArg.c).map XArg.kindOf) := by
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, guardOk, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    rw [declaredKinds, found, Option.map_some]
    unfold guard at guardOk
    split at guardOk
    · rename_i ok
      unfold kindsAgree at ok
      exact congrArg some (beq_iff_eq.mp ok)
    · contradiction
  · contradiction

theorem fixedArity {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (fixed : app.name ∈ fixedStorage) :
    ∃ t a, app.types = [t] ∧ sel.consts = [a] := by
  have header : declaredKinds app.name = some [.ty, .const] := by
    simp only [fixedStorage, List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with h|h|h|h|h <;> rw [h] <;> decide
  have eq := Option.some.inj ((readKinds chosen).symm.trans header)
  cases ts : app.types with
  | nil => cases cs : sel.consts <;> simp [ts, cs, XArg.kindOf] at eq
  | cons t ts' =>
    cases ts' with
    | cons => simp [ts, XArg.kindOf] at eq
    | nil =>
      cases cs : sel.consts with
      | nil => simp [ts, cs] at eq
      | cons a more =>
        cases more with
        | nil => exact ⟨t, a, rfl, rfl⟩
        | cons => simp [ts, cs] at eq

theorem pageArity {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (page : app.name = "paged_page_len") : ∃ t, app.types = [t] := by
  have header : declaredKinds app.name = some [.ty] := by rw [page]; decide
  have eq := Option.some.inj ((readKinds chosen).symm.trans header)
  cases ts : app.types with
  | nil => cases cs : sel.consts <;> simp [ts, cs, XArg.kindOf] at eq
  | cons t more =>
    cases more with
    | nil => exact ⟨t, rfl⟩
    | cons => simp [ts] at eq

theorem positivePage {inv : Inventory} {t : Ty} {pair : Nat × Nat}
    (layout : layoutOf inv t = some pair) :
    0 < (executionCells inv {}).pageSize (Ty.prelude "Paged" [t]) := by
  change 0 < L3.pageFor inv (Ty.prelude "Paged" [t])
  have elem : elementType inv (Ty.prelude "Paged" [t]) = some t := rfl
  rw [L3.pageFor, elem, Option.bind_some, layout]
  exact L3.ActualCells.page_positive pair

set_option maxHeartbeats 4000000 in
private theorem windowHeader (op : WinOp) :
    (declaredKinds op.spelling).map (·.contains .const) = some false ∧
    (function? op.spelling).map (fun f => f.header.params.isEmpty) = some false := by
  cases op <;> decide

private theorem mappedTypes {xs : List Modules.Param} {ps : List (BoundaryParam Ty)}
    {read : Modules.Param → Option (BoundaryParam Ty)} {ty : Modules.Param → Ty}
    (readAll : xs.mapM read = some ps)
    (each : ∀ x p, read x = some p → p.type = ty x) :
    ps.map (·.type) = xs.map ty := by
  induction xs generalizing ps with
  | nil => cases readAll; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at readAll
    obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp readAll
    obtain ⟨qs, hq, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    rw [List.map_cons, List.map_cons, each x p hp, ih hq]

private theorem checkedWindow {f : Prelude.Function} {row : WindowRow} {types : List Ty}
    (lookup : windowRows.find? (·.op.spelling == f.name) = some row)
    (nonempty : f.header.params.isEmpty = false)
    (closed : Ty.holdsNameList types = false)
    (ok : (f.windowFault types default).isNone = true) :
    let ts := f.header.params.map fun p => actualType ((paramMT f.scope p).subst types [] [])
    (row.admits ts).isSome = true ∧ (Prelude.operandTypes f.name ts == some types) = true := by
  intro ts
  have head : ∃ w, ts.head? = some w := by
    unfold ts
    cases h : f.header.params with
    | nil => simp [h] at nonempty
    | cons => exact ⟨_, rfl⟩
  obtain ⟨w, first⟩ := head
  unfold ts at first
  unfold Function.windowFault at ok
  simp only [lookup, Option.bind_eq_bind, Option.bind_some, first] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i passed
      simp [closed, bne] at passed
      exact ⟨Option.isSome_iff_ne_none.mpr passed.1, passed.2⟩

/-- The specialization check and the linked row read the same parameter
types in PRE-1 order. Named constants need a separate resolution argument. -/
theorem windowOperands {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    {row : WindowRow} (lookup : windowRows.find? (·.op.spelling == app.name) = some row)
    (closed : Ty.holdsNameList app.types = false) :
    let ts := sel.fn.boundary.params.map (·.type)
    (row.admits ts).isSome = true ∧ (Prelude.operandTypes app.name ts == some app.types) = true := by
  have hit := List.find?_some lookup
  have spelling : row.op.spelling = app.name := eq_of_beq hit
  obtain ⟨kinds, nonempty⟩ := windowHeader row.op
  rw [spelling, readKinds chosen, Option.map_some] at kinds
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  rw [spelling, found, Option.map_some] at nonempty
  have name : f.name = app.name := by
    unfold function? at found
    have same := List.find?_some found
    exact eq_of_beq same
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, check, built⟩ := Option.bind_eq_some_iff.mp built
  have ok : (f.windowFault app.types default).isNone = true := by
    unfold guard at check
    split at check
    · assumption
    · contradiction
  have checked := checkedWindow (f := f) (row := row) (by rw [name]; exact lookup)
    (Option.some.inj nonempty) closed ok
  rw [name] at checked
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, read, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    have noConsts : app.consts = [] := by
      cases cs : app.consts with
      | nil => rfl
      | cons =>
        have absent := Option.some.inj kinds
        change ((app.types.map XArg.ty ++ (app.consts.map (CArg.subst [])).map XArg.c).map
          XArg.kindOf).contains .const = false at absent
        have present : ((app.types.map XArg.ty ++ (app.consts.map (CArg.subst [])).map XArg.c).map
            XArg.kindOf).contains .const = true := by
          rw [cs, List.map_append, List.contains_iff_mem]
          exact List.mem_append.mpr (.inr (List.mem_cons_self ..))
        rw [present] at absent
        contradiction
    have same : ps.map (·.type) = f.header.params.map
        (fun p => actualType ((paramMT f.scope p).subst app.types [] [])) := by
      refine mappedTypes read ?_
      intro x p hx
      obtain ⟨_, readTy, made⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨t, parsed, substTy⟩ := Option.bind_eq_some_iff.mp readTy
      have declared : declaredTy f.scope x.ty = some t := by
        unfold declaredTy
        cases e : elabTy f.scope none default x.ty <;> rw [e] at parsed
        · contradiction
        · exact parsed
      rw [← Option.some.inj made, ← Option.some.inj substTy, noConsts]
      change t.subst app.types [] [] = actualType ((paramMT f.scope x).subst app.types [] [])
      simp only [paramMT, declared]
      split <;> cases t <;> rfl
    dsimp only
    rw [same]
    exact checked
  · contradiction

#print axioms windowOperands

section WindowResults

local instance : LawfulBEq Ty where
  eq_of_beq h := Capabilities.eq_ty _ _ h
  rfl := L3.RootCycles.ty_beq_refl _

private def resultTemplate : WinOp → Ty
  | .takeBack | .removeAt | .takeFront => .param 1
  | _ => .unit

private def resultOfHeader (name : String) : Option Ty := do
  let f ← function? name
  let result ← f.header.results.head?
  (elabTy f.scope none default result.ty).toOption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem resultHeader (op : WinOp) :
    resultOfHeader op.spelling = some (resultTemplate op) := by
  apply eq_of_beq
  cases op <;> decide +kernel

private theorem specializedResult {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    {op : WinOp} (name : op.spelling = app.name) :
    sel.fn.boundary.results = [(resultTemplate op).subst app.types sel.consts []] := by
  have header := resultHeader op
  rw [name] at header
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · rename_i slot slots
    obtain ⟨_, read, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨raw, parsed, substTy⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    simp only [resultOfHeader, found, Option.bind_eq_bind, Option.bind_some, slots,
      List.head?_cons, parsed, Option.some.injEq] at header
    rw [← header, ← Option.some.inj substTy]
    rfl
  · contradiction

private theorem elementResult {w e : Ty} {types : List Ty} (cs : List CArg)
    (elem : winElem w = some e)
    (inferred : (winElem w).bind (fun x => some [w, x]) = some types) :
    e = (Ty.param 1).subst types cs [] := by
  rw [elem, Option.bind_some] at inferred
  cases inferred
  rfl

set_option maxHeartbeats 1000000 in
private theorem tableResult {row : WindowRow} {ts types : List Ty} {result : Ty}
    (mem : row ∈ windowRows) (admitted : row.admits ts = some result)
    (inferred : Prelude.operandTypes row.op.spelling ts = some types) (cs : List CArg) :
    result = (resultTemplate row.op).subst types cs [] := by
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | dsimp only [winPlaceBack] at admitted
    | dsimp only [winTakeBack] at admitted
    | dsimp only [winInsertAt] at admitted
    | dsimp only [winRemoveAt] at admitted
    | dsimp only [winAppend] at admitted
    | dsimp only [winSplitOff] at admitted
    | dsimp only [winGrow] at admitted
    | dsimp only [winGrowPaged] at admitted
    | dsimp only [winPlaceFront] at admitted
    | dsimp only [winTakeFront] at admitted
    | dsimp only [winClear] at admitted
    | dsimp only [winFreeEmpty] at admitted
    repeat' split at admitted
    all_goals first | contradiction | cases admitted
  all_goals first | rfl | (apply elementResult cs <;> first | assumption | exact inferred)

theorem windowResult {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    {row : WindowRow} (lookup : windowRows.find? (·.op.spelling == app.name) = some row)
    (closed : Ty.holdsNameList app.types = false) :
    row.admits (sel.fn.boundary.params.map (·.type)) = sel.fn.boundary.results.head? := by
  obtain ⟨admits, inferred⟩ := windowOperands chosen lookup closed
  obtain ⟨result, hit⟩ := Option.isSome_iff_exists.mp admits
  have found := List.find?_some lookup
  have spelling : row.op.spelling = app.name := eq_of_beq found
  rw [← spelling] at inferred
  have eq := tableResult (List.mem_of_find?_eq_some lookup) hit (eq_of_beq inferred) sel.consts
  rw [hit, eq, specializedResult chosen spelling]
  rfl

#print axioms windowResult

end WindowResults

/-- The remaining checks concern only the concrete substitution and the
declared boundary. They do not depend on a schedule or map input. -/
structure StaticArguments (inv : Inventory) (app : Application) (sel : Specialization) : Prop where
  fixed : app.name ∈ fixedStorage → ∀ a ∈ sel.consts, ∃ n, a = .lit n ∧ n < 2^64
  page : app.name = "paged_page_len" → ∀ t ∈ app.types, ∃ pair, layoutOf inv t = some pair
  window : ∀ row, windowRows.find? (·.op.spelling == app.name) = some row →
    Ty.holdsNameList app.types = false

set_option maxHeartbeats 4000000 in
private theorem inventory :
    Prelude.functions.all (fun f => coveredImplementations.contains f.name ||
      (windowRows.find? (·.op.spelling == f.name)).isSome ||
      fixedStorage.contains f.name || boxedStorage.contains f.name ||
      f.name == "paged_page_len") = true := by decide

private theorem storage {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (other : app.name ∉ coveredImplementations)
    (noneFound : windowRows.find? (·.op.spelling == app.name) = none)
    (args : StaticArguments inv app sel) {t : Ty} (result : sel.fn.boundary.results = [t]) :
    ∃ build, construction (P := SourcePt) (executionCells inv {}) app.name app.types sel.consts t =
      some build := by
  have fixedArgs := fixedArity chosen
  have pageArgs := pageArity chosen
  have box := boxedResult chosen (t := t)
  unfold specializationOf at chosen
  obtain ⟨f, found, _⟩ := Option.bind_eq_some_iff.mp chosen
  unfold function? at found
  have hit := List.find?_some found
  have name : f.name = app.name := eq_of_beq hit
  have kinds := List.all_eq_true.mp inventory f (List.mem_of_find?_eq_some found)
  simp [name, other, noneFound] at kinds
  rcases kinds with (fixed | boxed) | page
  · obtain ⟨_, a, _, cs⟩ := fixedArgs fixed
    obtain ⟨n, rfl, small⟩ := args.fixed fixed a (by rw [cs]; simp)
    simp only [fixedStorage, List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with h|h|h|h|h <;> rw [h, cs] <;>
      simp [construction, guard, small]
  · obtain ⟨inner, content⟩ := box boxed result
    simp only [boxedStorage, List.mem_cons, List.not_mem_nil, or_false] at boxed
    rcases boxed with h|h|h <;> rw [h] <;> simp [construction, content]
  · obtain ⟨elem, ts⟩ := pageArgs page
    obtain ⟨_, layout⟩ := args.page page elem (by rw [ts]; simp)
    have positive := positivePage layout
    rw [page, ts]
    simp [construction, guard, positive]

private theorem windowBuild {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (args : StaticArguments inv app sel) (name : sel.fn.name = app.name)
    (single : (function? app.name).map (fun f => f.header.params.length) = some 1 →
      ∃ p, sel.fn.boundary.params = [p])
    {row : WindowRow} (lookup : windowRows.find? (·.op.spelling == app.name) = some row)
    (i : Nat) : ∃ d, supplyWindow (executionCells inv {}) sel.fn app.types row
      (suppliedPt i) (resumePt i) = some d := by
  have closed := args.window row lookup
  have admits := windowResult chosen lookup closed
  have types := (windowOperands chosen lookup closed).2
  unfold supplyWindow
  dsimp only
  rw [name, admits, types]
  have self : (sel.fn.boundary.results.head? == sel.fn.boundary.results.head?) = true := by
    cases sel.fn.boundary.results.head? with
    | none => rfl
    | some t => exact L3.RootCycles.ty_beq_refl t
  rw [self, ite_eq_left (by rfl)]
  by_cases consumes : row.consumes = true
  · have table : windowRows.all (fun r => !r.consumes || r.op == .freeEmpty) = true := by decide +kernel
    have free := List.all_eq_true.mp table row (List.mem_of_find?_eq_some lookup)
    simp only [consumes, Bool.not_true, Bool.false_or] at free
    have hit := List.find?_some lookup
    have spelling : row.op.spelling = app.name := eq_of_beq hit
    rw [show row.op = .freeEmpty from eq_of_beq free] at spelling
    obtain ⟨p, params⟩ := single (by rw [← spelling]; decide)
    rw [consumes, params]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right consumes]
    split <;> exact ⟨_, rfl⟩

theorem linkStatic {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (args : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∉ coveredImplementations →
      ∀ sel, specializationOf app.name app.types app.consts r.built.parts.inv = some sel →
        StaticArguments r.built.parts.inv app sel)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine linkRemaining read library ?_ inputs
  intro i app s index other sel chosen _
  have staticArgs := args app (List.mem_map.mpr ⟨(app, s), List.mem_of_getElem? index, rfl⟩)
    other sel chosen
  obtain ⟨name, supplied, host, body, ⟨t, results⟩, single⟩ := shape chosen
  unfold supply
  rw [ite_eq_left (by simp [supplied, host, body, results])]
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rw [name]
    cases lookup : windowRows.find? (·.op.spelling == app.name) with
    | some row => exact windowBuild chosen staticArgs name single lookup i
    | none =>
      obtain ⟨build, made⟩ := storage chosen other lookup staticArgs results
      simp only [results, List.head?_cons, Option.bind_some, made]
      exact ⟨_, rfl⟩

/-- Obtain one prepared attempt for the specified environment. The consumer
supplies the actual overlapping execution on this code. -/
theorem staticAttempt {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (args : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∉ coveredImplementations →
      ∀ sel, specializationOf app.name app.types app.consts r.built.parts.inv = some sel →
        StaticArguments r.built.parts.inv app sel)
    (w : Witness R) (types : R.BodyTy = Ty)
    (bodies : cast (congrArg OwnProgram types) (R.bodies src) = r.calls.points.bodies.prog)
    (env : Env) {start : EntryStart} (formed : start.Formed) :
    ∃ c, ∃ prepared : R.codeFor src env.inputs = some c,
      let S := r.preparedRun (env := env) w types formed prepared
      R.codeFor src S.env.inputs = some S.code.code ∧
      S.prog = r.calls.points.bodies.prog ∧
      S.nodeOf = r.linkedNodes S.code.code (cast (congrArg (NodeMap SourcePt) types) w.nodeOf) ∧
      ∀ ms, Execution S.code S.env ms ↔
        ExecutionFrom S.code.code S.env (R.startOf src S.code.start) ms := by
  obtain ⟨c, prepared⟩ := linkStatic read library args env.inputs
  exact ⟨c, prepared, r.preparedAttempt (env := env) w types bodies formed prepared⟩

#print axioms staticAttempt
#print axioms linkStatic

end Kernel.ReadProgram.Parallel
