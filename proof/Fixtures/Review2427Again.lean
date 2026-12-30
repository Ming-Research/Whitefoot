import Fixtures.ReadingAdmission
import Whitefoot.StateTypesProof
import Whitefoot.ReadProgram.StateEvidence

namespace Kernel.Review2427Again
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427
local instance : DecidableEq Ty := Ty.decEq

def moreLoop := bundle "fn main() -> result: unit pure {\n  for (j in 5_u64..9_u64) {\n    let r = j * j;\n  }\n  return unit;\n}\n"
def lower := bundle "fn main(s: &Segments<u64>) -> result: unit reads(s) {\n  if 1_u64 < s^.len {\n    let r = &s^[1_u64];\n  }\n  return unit;\n}\n"
def deeper := bundle "fn main() -> result: u64 pure {\n  let ns = array_filled::<u64, 2>(value: 3_u64);\n  let s = box_segments_filled::<u64>(lengths: &ns[0_u64..2_u64], value: 7_u64);\n  let a = &s.inner.all;\n  let b = &a^[0_u64..2_u64];\n  let r = &b^[0_u64..1_u64];\n  return r^.len;\n}\n"
def arithmetic := ["255_u8 +checked 1_u8","1_i32 -checked 3_i32","200_u8 *checked 8_u8",
 "10_u8 /checked 0_u8","23_u8 %checked 0_u8","0_u8 -defined 1_u8","1_i32 *defined 2_i32",
 "1_u8 /defined 0_u8","1_u8 %defined 0_u8","1_u8 +sat 2_u8","1_u8 != 2_u8",
 "cvt.checked::<u64, i8>(130_u64)","reinterpret::<i8, u8>(1_i8)"].map boundary
def generic (ty arg expr : String) := bundle
  ("fn process<T: Int>(x: T) -> result: T pure {\n  return " ++ expr ++ ";\n}\n\nfn main() -> result: unit pure {\n  let z = process::<" ++ ty ++ ">(x: " ++ arg ++ ");\n  return unit;\n}\n")
def other := [generic "unit" "unit" "imin(x, x)", generic "u8" "4_u8" "imin(x, x)",
  generic "unit" "unit" "x *wrap x",generic "u16" "12_u16" "x *wrap x",
  generic "unit" "unit" "iand(x, x)",generic "unit" "unit" "ishl.wrap(x, 1_u32)",
  lower, deeper,moreLoop, afterReturn "let z = True(value: 1_u8);",afterReturn "let r = array_filled::<u8, 4>();",
  bundle "fn main() -> (a: u8, b: u64, c: u8) pure {\n  return 1_u8, 2_u64, 3_u8;\n}\n",
  bundle "fn main() -> result: Result<u8, DivError> pure {\n  let z = 1_u8 /checked 0_u8;\n  let n = propagate z;\n  return Ok<u8, DivError>(value: n);\n}\n"]
def report (p : SourceProgram) := (check p, probe p, admission p Laws.resultLookup, rowSummary p,projections p)
def clean (p : SourceProgram) :=
  let (c,v,a,_,e) := report p
  c.isEmpty && v.isEmpty && a.isEmpty && e.isEmpty
#guard arithmetic.all clean
#guard [1,3,6,12].all fun i => (other[i]?).any clean
#guard [0,4,5].all fun i => (other[i]?).any fun p =>
  complete p && check p == ["FN-2","state"] && admission p Laws.resultLookup == ["row"]
#guard (other[0]?).any fun p => rowSummary p == List.replicate 2 "imin:unit,unit→unit"
#guard (tableOperation "imin" [] [.unit,.unit]).toOption.isNone
#guard (tableOperation "iand" [] [.unit,.unit]).toOption.isNone
#guard (tableOperation "ishl.wrap" [] [.unit,.int 32 false 1]).toOption.isNone
#guard ["imin(x, x)", "iand(x, x)", "ishl.wrap(x, 1_u32)"].all fun e =>
  clean (generic "u8" "4_u8" e)
#guard (other[2]?).any fun p => complete p && check p == ["FN-2","state"] &&
  (admission p Laws.resultLookup).isEmpty
#guard (other[9]?).any fun p => check p == ["calls"] && probe p == ["nullary"]
#guard (other[10]?).any fun p => check p == ["calls","missing call"] && probe p == ["arity"]
#guard check moreLoop == ["sites"] && bounds moreLoop == some [[some (5,8),some (5,8)]]
#guard segmentTest lower && oldBorrowMismatch lower
#guard DescriptorPrograms.measuredOwner deeper == some (true,true,[.field "inner"])
#guard runs deeper == "1" && check deeper == ["partial"]
#guard (readParallel given simple).toOption.any fun r =>
  [["not_found"],["Thing","Absent"],["pkg","a","b","f"],["",""],["Result"]].all fun path =>
    match r.code.base.params.callee r.built.source path with
    | .unresolved why => fine (α := Unit) (.error why)
    | _ => false

end Kernel.Review2427Again

namespace Kernel.Review2427Again
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427
local instance : DecidableEq Ty := Ty.decEq

-- No origin information is required for this premise, even on an infix.
theorem origins_iff (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput) :
    Laws.RowOrigins b o p I ↔
      (b.source.fns.all fun f => (typedExprs f).all (Laws.agrees b o p I (Laws.resultLookup I) f)) = true := by
  constructor
  · exact Laws.RowOrigins.comparison b o p I
  · intro same f hf x hx
    exact .inr (List.all_eq_true.mp (List.all_eq_true.mp same f hf) x hx)

def threeOK (p : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given p | return false
  let some f := r.built.source.fn? "main" | return false
  let some d := r.params.declared f.name | return false
  let σ := r.input.chapterSetting
  let ts : List MT := [.owned Ty.u8,.owned Ty.u64,.owned Ty.u8]
  let ws := [Owned.int 8 false 1,val64 2,Owned.int 8 false 3]
  return f.results == ["a","b","c"] && f.results.zipIdx.all (fun (x,i) =>
    (σ.field d.resultTy x).map Prod.fst == some i) &&
    (show List (Option MT) from f.results.map (@fieldTyOf σ (some d.resultTy))) == ts.map some &&
    (ws.zip ts).all (fun (w,t) => σ.typed w t) && σ.typed (packResults ws) d.resultTy

def missingChecked (op : String) := bundle ("fn main() -> result: unit pure {\n  return unit;\n  return 1_u8 " ++ op ++ " 2_u64;\n}\n")
def assorted := [
  small "let z = if True() {\n    give False();\n  } else {\n    give True();\n  }",
  small "let z = if 3_u8 -defined 1_u8 {\n    give 3_u8 -checked 1_u8;\n  } else {\n    give 1_u8 -checked 0_u8;\n  }",
  small "let z = if True() {\n    give array_filled::<u8, 2>(value: 1_u8);\n  } else {\n    give array_filled::<u8, 2>(value: 3_u8);\n  }",
  small "let z = if True() {\n    give cvt::<u8, u64>(1_u8);\n  } else {\n    give 1_u64;\n  }",
  small "let z = Err<u64, Overflow>(error: unit);",
  small "let x = 2_i8;\n  let y = &x;\n  let z = &y;",
  small "let x = 2_i8;\n  let y = &x;\n  let z = &y^;",
  small "let x = 2_i8;\n  let y = &x;\n  let z = y^ +checked y^;",
  bundle "fn main() -> (a: u8, a: u8) pure {\n  return 1_u8, 2_u8;\n}\n",
  bundle "fn main() -> result: u8 pure {\n  return 1_u16;\n}\n",
  bundle "fn main() -> result: Result<u64, Overflow> pure {\n  let z = 1_u8 /checked 0_u8;\n  let n = propagate z;\n  return Ok<u64, Overflow>(value: 1_u64);\n}\n",
  missingChecked "+checked", missingChecked "+", missingChecked "+defined",
  bundle "fn main() -> result: unit pure {\n  let z = 0_i8;\n  let y = Ok<i8, Overflow>(value: &z);\n  return unit;\n}\n",
  bundle "fn get<const n: u16>() -> result: u16 pure {\n  return n;\n}\n\nfn main() -> result: unit pure {\n  let x = get::<65536>();\n  return unit;\n}\n",
  bundle "fn main() -> result: unit pure {\n  let x = array_filled::<u8, 4>(value: 0_u8);\n  let z = &x[0_u64..3_u64][1_u64..2_u64];\n  return unit;\n}\n"]
-- The probe checks the complete three-field result.
#guard (other[11]?).any fun p =>
  threeOK p && signatureFields p && check p == [] && projections p == [] && probe p == []
#guard [0,1,2,3,6,7].all fun i => (assorted[i]?).any clean
#guard (assorted.map check).drop 4 == [["TYPE-5"],["ownership","unformed step"],[],[],
  ["TYPE-6"],["calls"],["calls"],["calls"],["calls"],["calls"],["ownership","TYPE-5"],
  ["CONST-1"],["ownership"]]
#guard [4,5,8,9,14,15].filterMap (fun i => (assorted[i]?).map probe) ==
  [["TYPE-5"],["borrow"],["list","TYPE-6"],["passed"],["plain","TYPE-5"],["literal","CONST-1"]]
#guard ["+checked","+","+defined"].all fun op =>
  let p := missingChecked op
  Probes.numbered p == some [true,false] && (admission p Laws.resultLookup).isEmpty &&
    rowSummary p == [op ++ ":u8,u64→-"] &&
    projections p == ["fixed"]
open Laws
variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput) (f : SourceFn)
local notation "sp" => stateParams b o p I
local notation "root" => rootFor b o p I f

-- Compare the new assumptions to the old projections with the chosen maps.
theorem local_iff : LocalTypes b o p I f ↔
    AllGiven (typeEquations p sp b.source f root (Laws.pageOf I)) := by
  refine ⟨LocalTypes.equations b o p I, ?_⟩
  intro h
  have binds : ∀ k t, (k,t) ∈ bindingTypes b.source p sp f →
      t.isSome = true ∧ t = root k := by
    intro k t mem
    have eq : (t,root k) ∈ typeEquations p sp b.source f root (Laws.pageOf I) := by
      apply List.mem_append_left
      rcases List.mem_append.mp mem with param | let_
      · obtain ⟨⟨x,u,v⟩,hx,eq⟩ := List.mem_map.mp param
        cases eq
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(k,u,v),hx,rfl⟩)
      · obtain ⟨⟨i,s⟩,hs,hk⟩ := List.mem_flatMap.mp let_
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(i,s),hs,List.mem_map.mpr ⟨(k,t),hk,rfl⟩⟩)
    obtain ⟨a,ha,hb⟩ := h _ eq
    change t = some a at ha
    exact ⟨by rw [ha]; rfl,ha.trans hb.symm⟩
  refine ⟨fun x hx => (binds x.1 x.2 hx).1,
    fun k a c ha hc => (binds k a ha).2.trans (binds k c hc).2.symm,?_⟩
  rintro ⟨i,e⟩ hx t ht
  have eq : (t,(sp).exprTy f i e) ∈ typeEquations p sp b.source f root (Laws.pageOf I) := by
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(i,e),hx,?_⟩)
    exact Option.map_eq_some_iff.mpr ⟨t,ht,rfl⟩
  obtain ⟨a,ha,hb⟩ := h _ eq
  change t = some a at ha
  exact ⟨by rw [ha]; rfl,hb.trans ha.symm⟩

theorem selection_iff (h : LocalTypes b o p I f) (pos : SPos) (q : Tree) :
    Laws.SelectionAt b o p I f pos q ↔
      @PlaceSelects I.chapterSetting p b.source f root pos q := by
  constructor
  · intro k name held steps eq
    obtain ⟨ty,t,m,start,rest⟩ := k name held steps eq
    obtain ⟨u,hu,found⟩ := h.binding b o p I m
    cases hu
    refine ⟨t,?_,rest⟩
    unfold baseTy
    rw [found]
    exact start
  · intro k name held steps eq
    obtain ⟨t,start,rest⟩ := k name held steps eq
    unfold baseTy rootFor at start
    cases get : (bindingTypes b.source p sp f).lookup name with
    | none => cases held <;> simp [get] at start
    | some a =>
      cases a with
      | none => cases held <;> simp [get] at start
      | some ty =>
        rw [get] at start
        exact ⟨ty,t,ReadRecords.mem_of_lookup get,start,rest⟩
end Kernel.Review2427Again

namespace Kernel.Review2427Again
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427 Laws

/-- No successful signature is lost in the three rejected instances.
The second operand can have any type. -/
theorem noUnitResult {I : ChapterInput} {ws : List Owned} {t : MT}
    (typed : TypedAs I.chapterSetting [.owned Ty.unit,t] ws) :
    (tableOperation "imin" [] ws).toOption = none ∧
    (tableOperation "iand" [] ws).toOption = none ∧
    (tableOperation "ishl.wrap" [] ws).toOption = none := by
  obtain ⟨a,b,rfl,first,_⟩ := typedAs_two typed
  change I.typed a (.owned Ty.unit) = true at first
  have pair : int2? [a,b] = none := by
    cases a <;> try rfl
    cases ChapterInput.int_type first
  have shift : intShift? [a,b] = none := by
    cases a <;> try rfl
    cases ChapterInput.int_type first
  have facts (o : Op) (name : String) (family : OpFamily.ofSpelling? name = some (.op o))
      (row : ScalarRow) (rows : o.rows = [row]) (miss : row.decode o [] [a,b] = none) :
      (tableOperation name [] [a,b]).toOption = none := by
    simp [tableOperation,family,Op.apply,Op.domainAt,rows,miss]
    rfl
  exact ⟨facts .imin _ rfl rowImin rfl pair, facts .iand _ rfl rowIand rfl pair,
    facts .ishlWrap _ rfl rowIshlWrap rfl shift⟩

-- Start at the binding and follow the same transitions as Prefixes.
-- A slice keeps the storage type for the element lookup, but the run
-- has no independent slot. An element resumes ordinary selection.
def prefixProbe (program : SourceProgram) : Option (List Bool) := do
  let r ← (readParallel given program).toOption
  let mut slots := []
  for f in r.built.source.fns do
    let bt ← bodyAt r.built f
    let bindings := bindingTypes r.built.source r.code.base.params r.params f
    for (name,t) in bindings do
      let some u := (show Option MT from t) | none
      match localAnswer bt f name with
      | some v => guard (v == u)
      | none => guard ((bindings.map Prod.fst).count name == 1)
    for (pos,e) in typedExprs f do
      let [.node "atom" [.node "place" ks]] := e.kids | continue
      let q := Tree.node "place" ks
      let some (key,held,steps) := placeBase? f pos q | continue
      let root := rootFor r.built r.outer r.code.base.params r.input f key
      let mut current ← @startTy r.input.chapterSetting root held
      let mut sliced := false
      for (s,i) in steps.zipIdx do
        let .owned ty := (show MT from current) | none
        let cell := indexedStep r s
        let range := hasNode s.kids "range_tail"
        match s.kids with
        | .leaf _ :: .node .. :: _ =>
          let slot := (cell.bind StepRead.subscript).isSome
          if sliced then
            guard (!slot)
          else
            let actual ← cell
            let expected := stepRead r.input.cells bt ty s
            guard (actual.subscript.isSome == expected.subscript.isSome)
          slots := slot :: slots
        | _ =>
          let actual ← cell
          if sliced then
            let [.leaf _,.leaf x] := s.kids | none
            guard (x.text == "len" && (r.input.field (.owned ty) "len").isNone)
            let some .elements := actual.measure | none
          else
            guard (actual.step == (stepRead r.input.cells bt ty s).step)
        if range then
          sliced := true
        else
          if sliced && (s.kids[1]?).any (fun | .node .. => true | _ => false) then
            current ← r.input.element (.owned ty)
          else if i + 1 < steps.length then
            let k ← wildStep s
            current ← reachTy r.input.chapterSetting current k
          sliced := false
  return slots

def ordinary := small "let xs = array_filled::<u64, 2>(value: 1_u64);\n  let r = &xs[1_u64];"
#guard (prefixProbe ordinary).any fun slots => !slots.isEmpty && slots.all id
#guard (prefixProbe lower).any fun slots => !slots.isEmpty && !slots.any id
#guard [Review2427.checked,canonicalTimes,wrapped "1_u64",many].all fun p => (prefixProbe p).isSome

end Kernel.Review2427Again
