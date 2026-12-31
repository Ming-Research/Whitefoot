import Fixtures.StateJudgments
import Whitefoot.StatePlaces
import Whitefoot.StateProof.Bounds.Contents

/-!
# The places of small programs, read by the rows and by a setting

The two whole programs select no field, read no measure, match, construct and
destructure nothing, return no list and propagate nothing. The programs here
do, and `PlacesRead` is asked of the rows' parameters and the setting that
`DeclaredPlaces.lean` compares step by step with the machine's runs.

Each check decides, at sampled values, what a clause of `PlacesRead` asks,
and the theorems before the programs say so: where a clause holds, its check
does. So a check that fails on a true reading is a clause that refuses it,
and a check that fails on an altered reading is a refusal. What is true is
read off the specification: a field and a payload field are numbered in the order of
their declaration, a variant in its enum's [TYPE-5], an array's `len` is its
`N` [TYPE-12], `v[i]` is the element at offset `i` [OP-4], `propagate`
gives an `Ok`'s payload and passes an `Err` on [ERR-3], and an arm names a
literal only of an integer [GRAM-12].

Of a value that is no integer, the rows of a match with such an arm would take
the `else` arm, and the fact its edge states would have no truth value
(`else_taken`, `no_difference`), so no arrival would take that edge's acts.
`PlacesRead.integers` refuses such a reading.
-/

namespace StatePlacesTesting

open Kernel Fixture DeclaredPlaces

/-! ## What a clause makes hold -/

section Checks

variable {σ : StateSetting}

/-- `MeasureSelects` at the values `ws`. -/
def measureOk (σ : StateSetting) (t : σ.Ty) (m : String) (ws : List Owned) : MeasureRead → Bool
  | .constant n => σ.hasMeasure t m && ws.all fun w => !σ.typed w t || σ.measure t m w == some (n : Int)
  | .word path => !path.isEmpty && σ.hasMeasure t m && ws.all fun w => !σ.typed w t || (σ.measure t m w).isSome
  | .pages path size => !path.isEmpty && σ.hasMeasure t m && ws.all fun w => !σ.typed w t ||
      match w.at? path with
      | some (.int 64 false z) => σ.measure t m w == some (pageCount size z.toNat : Int)
      | _ => false
  | .elements | .entries => true

theorem measureOk_of {t : σ.Ty} {m : String} {how : MeasureRead} (ws : List Owned) (h : MeasureSelects σ t m how) :
    measureOk σ t m ws how = true := by
  cases how with
  | elements | entries => rfl
  | constant n =>
    refine Bool.and_eq_true_iff.mpr ⟨h.1, List.all_eq_true.mpr fun w _ => ?_⟩
    cases ht : σ.typed w t with
    | false => rfl
    | true => simp [h.2 w ht]
  | word path =>
    obtain ⟨below, has, each⟩ := h
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simpa using below, has⟩,
      List.all_eq_true.mpr fun w _ => ?_⟩
    cases ht : σ.typed w t with
    | false => rfl
    | true =>
      obtain ⟨z, _, hz⟩ := each w ht
      simp [hz]
  | pages path size =>
    obtain ⟨below, has, each⟩ := h
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simpa using below, has⟩,
      List.all_eq_true.mpr fun w _ => ?_⟩
    cases ht : σ.typed w t with
    | false => rfl
    | true =>
      obtain ⟨z, stored, counted⟩ := each w ht
      simp [stored, counted]

/-- `SlotSelects` at the values `ws` and the offset `z`, for a cell that reads
no word of the value. -/
def slotOk (σ : StateSetting) (t : σ.Ty) (sub : Subscript) (ws : List Owned) (z : Nat) : Bool :=
  sub.reads || ws.all fun w => !σ.typed w t ||
    match σ.measure t "len" w with
    | some n => !decide ((z : Int) < n) ||
        (σ.slot t w (z : Int)).map (σ.toRelSetting.slotPath t) == some (Layout.slotPath (sub.slot 0 0 z))
    | none => false

theorem slotOk_of {t : σ.Ty} {sub : Subscript} (ws : List Owned) (z : Nat) (h : SlotSelects σ t sub) :
    slotOk σ t sub ws z = true := by
  unfold slotOk
  cases hr : sub.reads with
  | true => rfl
  | false =>
    refine List.all_eq_true.mpr fun w _ => ?_
    cases ht : σ.typed w t with
    | false => rfl
    | true =>
      obtain ⟨n, a, c, hn, _, direct, slots⟩ := h w ht
      obtain ⟨rfl, rfl⟩ := direct hr
      rw [hn]
      by_cases hz : z < n
      · obtain ⟨k, hk, hp⟩ := slots z hz
        simp [hk, hp]
      · simp [hz]

/-- `VariantRead`. -/
def variantOk (σ : StateSetting) (t : σ.Ty) (v : String) (tag : Nat) (fields : List String) : Bool :=
  (σ.variants t).bind (indexIn v) == some tag &&
    fields.zipIdx.all fun x => (σ.payloadField t v x.1).map (·.1) == some x.2

theorem variantOk_of {t : σ.Ty} {v : String} {tag : Nat} {fields : List String} (h : VariantRead σ t v tag fields) :
    variantOk σ t v tag fields = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by simp [h.1], List.all_eq_true.mpr fun x hx => ?_⟩
  simp [h.2 x.2 x.1 (List.mem_zipIdx_iff_getElem?.mp hx)]

/-- `StructRead`. -/
def structOk (σ : StateSetting) (t : σ.Ty) (tag : Nat) (fields : List String) : Bool :=
  (σ.variants t).isNone && (tag == 0 && fields.zipIdx.all fun x => (σ.field t x.1).map (·.1) == some x.2)

theorem structOk_of {t : σ.Ty} {tag : Nat} {fields : List String} (h : StructRead σ t tag fields) :
    structOk σ t tag fields = true := by
  obtain ⟨none_, zero, order⟩ := h
  refine Bool.and_eq_true_iff.mpr ⟨by simp [none_], Bool.and_eq_true_iff.mpr ⟨by simp [zero],
    List.all_eq_true.mpr fun x hx => ?_⟩⟩
  simp [order x.2 x.1 (List.mem_zipIdx_iff_getElem?.mp hx)]

/-- `OutcomeRead` of one value: the row goes on with a success and returns a
failure, of the variants the setting numbers so, and the failure is of the
function's `result` type. -/
def outcomeOk (σ : StateSetting) (prm : RowParams) (src : Source) (t : σ.Ty) (result : Option σ.Ty) (w : Owned) :
    Bool :=
  match σ.variants t, w.tag? with
  | some vs, some tag =>
    match prm.outcome src w with
    | .ok (true, _) => indexIn "Ok" vs == some tag
    | .ok (false, failed) => indexIn "Err" vs == some tag && result.any (σ.typed failed)
    | .error _ => false
  | _, _ => false

theorem outcomeOk_of {prm : RowParams} {src : Source} {t : σ.Ty} {result : Option σ.Ty} {w : Owned}
    (h : OutcomeRead σ prm src t result w) : outcomeOk σ prm src t result w = true := by
  obtain ⟨vs, tag, parts, hv, rfl, ⟨index, k, y, _, _, out⟩ | ⟨index, k, y, r, n, _, _, rfl, _, _, typed, out⟩⟩ := h
  · simp [outcomeOk, hv, Owned.tag?, out, index]
  · simp [outcomeOk, hv, Owned.tag?, out, index, typed]

end Checks

/-! ## A program's problems -/

/-- Values of a type: each variant of a declared enum, each field of one value. -/
def samples (d : TypeDecls) : Nat → Whitefoot.Ty → List Owned
  | 0, _ => []
  | fuel + 1, ty =>
    let whole := fun (tag : Nat) (fs : List (String × Whitefoot.Ty)) =>
      Owned.agg false tag (Parts.ofList (fs.map fun f => (samples d fuel f.2).head?))
    match ty with
    | .int t => [.int t.bits t.signed 1, .int t.bits t.signed 0]
    | .bool => [.agg false 0 .nil, .agg false 1 .nil]
    | .unit => [.unit]
    | .array _ n => (Fixture.operation "array_filled" ["u64", toString n] [.int 64 false 7]).toOption.toList
    | .named [x] =>
      match d.structs.lookup x, d.enums.lookup x with
      | some fs, _ => [whole 0 fs]
      | none, some vs => vs.zipIdx.map fun (v, i) => whole i v.2
      | none, none => []
    | _ => []

section Program

variable (prm : RowParams) (src : Source) (σ : StateSetting) (values : σ.Ty → List Owned)

/-- What a step asks (`StepSelects`, `PlacesRead.measures`), by its name. -/
def stepProblems (t : σ.Ty) (last : Bool) (s : Tree) : List String :=
  let bad := fun (ok : Bool) (what : String) => if ok then [] else [s!"{what} {String.join (s.tokens.map (·.text))}"]
  match s.kids with
  | [.leaf _, .leaf f] =>
    match (if last then prm.measure src s else none) with
    | some how => bad ((σ.field t f.text).isNone && measureOk σ t f.text (values t) how) "measure" ++
        bad (prm.step src s).isNone "a measure taken as the field"
    | none => bad ((prm.step src s).all fun i => (σ.field t f.text).map (·.1) == some i) "field"
  | [.leaf _, .leaf v, .leaf _, .leaf f] =>
    bad ((prm.step src s).all fun i => (σ.payloadField t v.text f.text).map (·.1) == some i) "payload"
  | .leaf _ :: _ :: _ =>
    (if hasNode s.kids "range_tail" then []
    else bad ((prm.subscript src s).all fun sub => (List.range 4).all (slotOk σ t sub (values t))) "slot") ++
    bad ((prm.key src s).isNone || (entryTy σ t).isSome && (σ.element t).isNone && (prm.subscript src s).isNone) "key"
  | _ => []

/-- What a place's steps ask (`StepsSelect`). -/
def stepsProblems : σ.Ty → List Tree → List String
  | _, [] => []
  | t, s :: rest => stepProblems prm src σ values t rest.isEmpty s ++
      if hasNode s.kids "range_tail" then stepsProblems t rest
      else if rest.isEmpty then []
      else match wildStep s with
        | none => []
        | some step => match reachTy σ t step with
          | some u => stepsProblems u rest
          | none => [s!"no type after {String.join (s.tokens.map (·.text))}"]

/-- What each clause of `PlacesRead` asks of a program, its bindings typed by
`rootTy`, its expressions by `exprTy` and what each function returns by `resultTy`. -/
def readingProblems (exprTy : SourceFn → SPos → Tree → Option σ.Ty)
    (resultTy : String → Option σ.Ty) (rootTy : SourceFn → String → Option σ.Ty) : List String :=
  src.fns.flatMap fun f =>
    let result := resultTy f.name
    let lists := if f.results.length == 1 then [] else
      match result with
      | none => ["a list with no type"]
      | some t => f.results.zipIdx.flatMap fun (r, k) =>
          if (σ.field t r).map (·.1) == some k then [] else [s!"list {r}"]
    let exprs := (typedExprs f).flatMap fun (pos, e) =>
      let place := match e.kids with
        | [.node "atom" [p]] => match placeBase? f pos p with
          | some (b, held, steps) => match Kernel.baseTy σ (rootTy f) b held with
            | some t => stepsProblems prm src σ values t steps
            | none => [s!"no type of {b}"]
          | none => []
        | _ => []
      let made := match e.kids with
        | [.node "call" ck] => match resolveCall prm src (.node "call" ck), exprTy f pos e with
          | .construction tag fields, some t =>
            if structOk σ t tag fields || variantOk σ t (calleeVariant ck) tag fields then []
            else [s!"construction {calleeVariant ck}"]
          | .construction .., none => [s!"no type of {calleeVariant ck}"]
          | _, _ => []
        | _ => []
      place ++ made
    let parts := (statementsOf f).flatMap fun (pos, s) =>
      let matched := (((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr")).bind fun e => exprTy f pos (dispatchedExpr e)
      let arms := (armsOf s).flatMap fun arm => match firstLeaf? arm.kids with
        | some n => match prm.arm src arm, matched with
          | some (tag, fields), some t =>
            if n.shape != .upper then []
            else (if variantOk σ t n.text tag fields then [] else [s!"arm {n.text}"]) ++
              ((armBinders arm).filter fun b => !fields.contains b.1).map fun b => s!"arm field {b.1}"
          | some _, none => [s!"no type of the value matched with {n.text}"]
          | _, _ => []
        | none => []
      let scrutinee := if (armsOf s).isEmpty || matched.isSome then [] else ["no type of a scrutinee"]
      let integers := (armsOf s).flatMap fun arm => match firstLeaf? arm.kids with
        | some n => if n.shape == .upper || n.text == "else" then [] else match matched with
          | some t => if (σ.range t).isSome then [] else [s!"integer arm {n.text}"]
          | none => [s!"no type of the value matched with {n.text}"]
        | none => []
      let apart := if hasNode s.stmt.kids "fieldbind_list" && s.stmt.prod == "let_stmt" then
          match prm.callee src (destructuredPath s.stmt),
            (s.stmt.kids.find? (·.prod == "place")).bind fun p => exprTy f pos (placeExpr p) with
          | .construction tag fields, some t => (if structOk σ t tag fields then [] else ["destructuring"]) ++
              ((fieldsBound s.stmt.kids).filter fun b => !fields.contains b.1).map fun b => s!"destructured field {b.1}"
          | _, _ => ["a destructuring that is not read"]
        else []
      let passed := match propagated? s.stmt with
        | some e => match exprTy f pos e with
          | some t =>
            let ws := (values t).filter fun w => σ.typed w t
            if ws.length < 2 then ["a propagation with no value"]
            else if ws.all (outcomeOk σ prm src t (resultTy f.name)) then [] else ["propagation"]
          | none => ["a propagation with no type"]
        | none => []
      arms ++ scrutinee ++ integers ++ apart ++ passed
    lists ++ exprs ++ parts

end Program

/-! ## The programs -/

/-- A field, a length, an element, a construction, an assigned field, a
destructuring, a propagation, a match of each kind and a result list. -/
def partsText : String := program
  ("struct Pair {\n  left: u64;\n  right: u64;\n}\n\nstruct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n  len: u64;\n}\n\n" ++
    choiceDecl ++ sumDecl ++ FirstCaseCorners.textOf [
    "fn two(a: u64) -> (first: u64, second: u64) pure {",
    "  return a, 4_u64;",
    "}",
    "",
    "fn of(p: &Pair, w: &Row, v: &Array<u64, 3>, s: Sum) -> r: Sum reads(p), reads(w), reads(v) {",
    "  let a = p^.right;",
    "  let n = v^.len;",
    "  let e = v^[1_u64];",
    "  let c = w^.cells[2_u64];",
    "  let m = w^.cells.len;",
    "  let k = w^.len;",
    "  let b = &w^.len;",
    "  let j = b^;",
    "  let q = Pair(left: a, right: n);",
    "  set q.left = e;",
    "  let Pair(left: x, right: y) = move q;",
    "  let t = propagate s;",
    "  let o = Taken(amount: x, spare: t);",
    "  let u = o.Taken.spare;",
    "  let z = 0_u64;",
    "  match o {",
    "    Missing() => {",
    "    }",
    "    Taken(amount: g, spare: h) => {",
    "      set z = h;",
    "    }",
    "  }",
    "  match z {",
    "    0_u64 => {",
    "    }",
    "    else => {",
    "      set z = 1_u64;",
    "    }",
    "  }",
    "  return Ok(value: z);",
    "}",
    ""]) []

/-- The program, its functions' types and its declared types. -/
def parts? : Option (Source × List FnInfo × TypeDecls) :=
  (treeOf partsText).map fun tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    (src, fnInfos tree src d, d)

/-- The problems of the program where its types are declared to the setting as
`declare` changes them; the rows are `prm`'s and keep the source's. Where not
`types`, no expression has a type. -/
def problemsAs (declare : TypeDecls → TypeDecls) (prm : RowParams := DeclaredPlaces.params) (types : Bool := true) :
    List String :=
  match parts? with
  | none => ["the text derives no tree"]
  | some (src, fis, d) =>
    let d := declare d
    let sp := sourceParams src fis d
    readingProblems prm src (sourceStateSettingOf d) (samples d 5) (fun f pos e => if types then sp.exprTy f pos e else none)
      (fun f => (sp.declared f).map (·.resultTy))
      (fun f b => (fis.find? (·.fn.name == f.name)).bind fun fi => List.lookup b (fi.tys ++ fi.params))

/-- The problems where the setting's lengths and slots of an array are others,
or its fields. -/
def problemsWith (measure : Whitefoot.Ty → String → Owned → Option Int)
    (slot : Whitefoot.Ty → Owned → Int → Option Nat)
    (fields : (Whitefoot.Ty → String → Option (Nat × Whitefoot.Ty)) → Whitefoot.Ty → String →
      Option (Nat × Whitefoot.Ty) := id)
    (range : Whitefoot.Ty → Option (Int × Int) := (sourceStateSettingOf {}).range) : List String :=
  match parts? with
  | none => ["the text derives no tree"]
  | some (src, fis, d) =>
    let sp := sourceParams src fis d
    let σ : StateSetting := { sourceStateSettingOf d with
      measure := measure, slot := slot, field := fields (sourceStateSettingOf d).field, range := range }
    readingProblems DeclaredPlaces.params src σ (samples d 5) sp.exprTy
      (fun f => (sp.declared f).map (·.resultTy))
      (fun f b => (fis.find? (·.fn.name == f.name)).bind fun fi => List.lookup b (fi.tys ++ fi.params))

/-- Rows that know a struct and a variant but none of their fields. -/
def fieldless : RowParams :=
  { DeclaredPlaces.params with
    arm := fun src a => (DeclaredPlaces.params.arm src a).map fun x => (x.1, [])
    callee := fun src path => match DeclaredPlaces.params.callee src path with
      | .construction tag _ => .construction tag []
      | other => other }

/-- An altered setting whose problems leave one of these out. -/
def unrefused (what : String) (problems wanted : List String) : List String :=
  (wanted.filter fun w => !problems.contains w).map fun w => s!"{what}: nothing refuses {w}; found {problems}"

def rightMeasure : Whitefoot.Ty → String → Owned → Option Int := (sourceStateSettingOf {}).measure
def rightSlot : Whitefoot.Ty → Owned → Int → Option Nat := (sourceStateSettingOf {}).slot

/-- Keep the input variants and the decoder, but remove the result
type needed to type the propagated error. -/
def missingOutcomeResult : List String :=
  match parts? with
  | none => ["the text derives no tree"]
  | some (src, fis, d) =>
    let sp := sourceParams src fis d
    readingProblems DeclaredPlaces.params src (sourceStateSettingOf d) (samples d 5) sp.exprTy
      (fun _ => none)
      (fun f b => (fis.find? (·.fn.name == f.name)).bind fun fi => List.lookup b (fi.tys ++ fi.params))

#eval FirstCaseCorners.expectNone "missing outcome result"
  (unrefused "no result type" missingOutcomeResult ["propagation"])

-- The program's own reading meets every clause.
#eval FirstCaseCorners.expectNone "a true reading" (problemsAs id ++ problemsWith rightMeasure rightSlot)

#eval FirstCaseCorners.expectNone "an altered reading" <|
  unrefused "fields in the opposite order" (problemsAs fun d => { d with structs := d.structs.map fun (n, fs) => (n, fs.reverse) })
    ["field .right", "field .left", "field .len", "construction Pair", "destructuring", "list first", "list second"] ++
  unrefused "variants in the opposite order" (problemsAs fun d => { d with enums := d.enums.map fun (n, vs) => (n, vs.reverse) })
    ["construction Taken", "construction Ok", "arm Missing", "arm Taken", "propagation"] ++
  unrefused "payload fields in the opposite order"
    (problemsAs fun d => { d with enums := d.enums.map fun (n, vs) => (n, vs.map fun (v, fs) => (v, fs.reverse)) })
    ["payload .Taken.spare", "construction Taken", "arm Taken"] ++
  unrefused "a longer array" (problemsWith (fun t m w => (rightMeasure t m w).map (· + 1)) rightSlot) ["measure .len", "slot [1_u64]"] ++
  unrefused "an array whose length is a field"
    (problemsWith rightMeasure rightSlot fun own t f =>
      if f == "len" && (sourceStateSettingOf {}).hasMeasure t "len" then some (0, t) else own t f)
    ["measure .len"] ++
  unrefused "a type with no range"
    (problemsWith rightMeasure rightSlot id fun _ => none) ["integer arm 0_u64"] ++
  unrefused "rows that know no field" (problemsAs id fieldless)
    ["arm field amount", "arm field spare", "destructured field left", "destructured field right"] ++
  unrefused "a reader that types no expression" (problemsAs id DeclaredPlaces.params false) ["no type of a scrutinee"] ++
  unrefused "an array from its end"
    (problemsWith rightMeasure fun t w z => (rightSlot t w z).bind fun k => (rightMeasure t "len" w).map fun n => n.toNat - 1 - k)
    ["slot [1_u64]", "slot [2_u64]"] ++
  unrefused "a field at each name"
    (problemsAs id { DeclaredPlaces.params with step := fun src s => (DeclaredPlaces.params.step src s).or (some 0) })
    ["a measure taken as the field .len"]

/-! ## An integer's arm and a value that is no integer -/

/-- The arms of the program's match with a literal. -/
def literalArms : List Tree :=
  match parts? with
  | none => []
  | some (src, _, _) => (src.fns.flatMap statementsOf).flatMap fun x =>
      if (armsOf x.2).any fun a => (firstLeaf? a.kids).any (·.text == "0_u64") then armsOf x.2 else []

/-- The rows take the `else` arm of a value that is no integer. -/
def else_taken : Bool :=
  literalArms.length == 2 && match selectArm DeclaredPlaces.params default literalArms .unit with
    | .ok k => k == 1
    | .error _ => false

#guard else_taken

/-- What the edge of that arm states of the value, that it is not the literal,
has no truth value. -/
theorem no_difference {σ : RelSetting} {f : RelFrame σ} {x : String} {e : RootEntry σ} (bound : f.bound = [])
    (found : f.lookup x = some e) (held : e.held = .owned .unit) (z : Int) :
    evalRel σ f (.cmp .ne (.name x) (.lit 64 false z)) = none := by
  have left : evalVal σ f (.name x) = some (.other .unit) := by
    rw [StateProof.Bounds.evalVal_name bound found, held]
    rfl
  have right : evalVal σ f (.lit 64 false z) = some (.int z) := by simp [evalVal]
  simp only [evalRel, left, right]

/-! ## Names that two types declare -/

/-- Two structs with one name for fields at other places, and two enums with
one name for a variant of another tag and another order. -/
def sharedText : String := program
  ("struct Pair {\n  left: u64;\n  right: u64;\n}\n\nstruct Swapped {\n  right: u64;\n  left: u64;\n}\n\n" ++
    "enum First {\n  Made(a: u64, b: u64);\n}\n\nenum Second {\n  Empty();\n  Made(b: u64, a: u64);\n}\n\n" ++
    FirstCaseCorners.textOf [
    "fn of(p: &Pair, s: &Swapped, x: First, y: Second) -> r: u64 reads(p), reads(s) {",
    "  let a = p^.left;",
    "  let b = s^.left;",
    "  let c = x.Made.a;",
    "  let d = y.Made.a;",
    "  let z = 0_u64;",
    "  match x {",
    "    Made(a: g, b: h) => {",
    "      set z = g;",
    "    }",
    "  }",
    "  match y {",
    "    Empty() => {",
    "    }",
    "    Made(b: g, a: h) => {",
    "      set z = h;",
    "    }",
    "  }",
    "  return z;",
    "}",
    ""]) []

/-- The problems of that program under these parameters of the rows. -/
def sharedProblems (prm : RowParams) : List String :=
  match treeOf sharedText with
  | none => ["the text derives no tree"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let fis := fnInfos tree src d
    let sp := sourceParams src fis d
    readingProblems prm src (sourceStateSettingOf d) (samples d 5) sp.exprTy
      (fun f => (sp.declared f).map (·.resultTy))
      (fun f b => (fis.find? (·.fn.name == f.name)).bind fun fi => List.lookup b (fi.tys ++ fi.params))

/-- Rows that find a field by its name, as `Pair` and `First` declare it. -/
def stepOfFirst (s : Tree) : Option Nat :=
  match s.kids with
  | [.leaf _, .leaf f] => indexIn f.text ["left", "right"]
  | [.leaf _, .leaf _, .leaf _, .leaf f] => indexIn f.text ["a", "b"]
  | _ => none

/-- Rows that find an arm's variant by its name, as `First` declares it. -/
def armOfFirst (arm : Tree) : Option (Nat × List String) :=
  (firstLeaf? arm.kids).map fun n => (0, if n.text == "Made" then ["a", "b"] else [])

-- Each field and variant is that of the type it is taken of.
#eval FirstCaseCorners.expectNone "a true reading of shared names" (sharedProblems DeclaredPlaces.params)

-- With the other type's answer, the places and the arm of that type alone are refused.
#eval FirstCaseCorners.expectNone "another type's field"
  (let found := sharedProblems { DeclaredPlaces.params with step := fun _ s => stepOfFirst s }
   if found.eraseDups == ["field .left", "payload .Made.a"] then [] else [s!"found {found}"])

#eval FirstCaseCorners.expectNone "another enum's arm"
  (let found := sharedProblems { DeclaredPlaces.params with arm := fun _ a => armOfFirst a }
   if found == ["arm Made"] then [] else [s!"found {found}"])

end StatePlacesTesting
