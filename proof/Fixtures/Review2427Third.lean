import Fixtures.Review2427Again

namespace Kernel.Review2427Third
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427 Review2427Again ReadProgram.Laws
local instance : DecidableEq Ty := Ty.decEq

def guardedAtomic (cond body : String) := bundle ("fn main() -> result: unit pure waits {\n  let cell = shared_new::<u8>(value: 1_u8);\n  atomic s = &cell when " ++ cond ++ " {\n    " ++ body ++ "\n  }\n  return unit;\n}\n")
def atomicCases := [guardedAtomic "s^ == 1_u8" "set s^ = 2_u8;",
  guardedAtomic "1_u8 < 2_u8" "set s^ = 2_u8;",
  guardedAtomic "s^ +defined 1_u8" "set s^ = 2_u8;",
  guardedAtomic "s^ != 0_u8" "let z = 1_u8 +checked 2_u8;",
  guardedAtomic "s^ == 1_u8" "let z = s^;"]
def arr (s : String) := small ("let a = array_filled::<u16, 4>(value: 3_u16);\n  let x = " ++ s ++ ";")
def arrays := ["a[1_u64]","a[0_u64..3_u64][1_u64]","&a[0_u64..3_u64][1_u64]",
  "&a[0_u64..3_u64][1_u64..3_u64]", "a[0_u64..3_u64].len","&a[1_u64..4_u64]"].map arr
def segments2 := bundle "fn main(s: &Segments<u8>) -> result: unit reads(s) {\n  if 2_u64 < s^.len {\n    let x = &s^[2_u64];\n  }\n  return unit;\n}\n"
def sources := [segments2, Probes.nested, Probes.dispatch "x", Probes.splitField "x",
  small "let x = if 1_u8 == 2_u8 {\n    give 1_u16;\n  } else {\n    give 4_u16;\n  }",
  small "let a = 4_u8;\n  let x = a +checked 255_u8;",
  bundle "fn main(p: &Paged<u64>) -> result: u64 reads(p) {\n  return p^.pages.len;\n}\n",
  bundle "fn main(p: &Paged<u64>) -> result: unit reads(p) {\n  if 0_u64 < p^.pages.len {\n    let x = p^.pages[0_u64].len;\n  }\n  return unit;\n}\n"]
def tuples := [results "a: u64, b: u16, c: i8, d: u32" "4_u64, 8_u16, 7_i8, 1_u32",
  results "a: u16, b: u16, a: u16" "1_u16, 2_u16, 3_u16",
  results "a: u16, b: u16, a: u32" "1_u16, 2_u16, 3_u32",
  results "a: u8, b: Bool, c: unit" "1_u8, True(), unit"]
def moreOps := ["imax(x, x)", "ior(x, x)", "ishr.wrap(x, 1_u32)"]
def substitutions := (["unit","u16"] : List String).flatMap fun t =>
  moreOps.map fun e => generic t (if t == "unit" then "unit" else "3_u16") e

def infixSites (program : SourceProgram) : Option (List (SPos × String × List String)) := do
  let r ← (readParallel given program).toOption
  let mut found := []
  for f in r.built.source.fns do
    let b ← recordBody r.built f
    for (pos,e) in typedExprs f do
      let [_,.node "infix_tail" (op::_)] := e.kids | continue
      let ops := ((b.statement pos).map fun (_,stmt) => stmt.exprs.filterMap fun
         | .infix name _ _ _ => some name
         | _ => none).getD ["missing"]
      found := (pos,String.join (op.tokens.map (·.text)),ops) :: found
  return found

open ReadBodies
variable (r : Parallel)
local notation "σ" => r.input.chapterSetting
local notation "prm" => r.code.base.params
local notation "sp" => r.params
local notation "src" => r.built.source

def lostSlot (bt : BodyTypes Ty) (a s : Tree) (t : Ty) : Bool :=
  match s.kids with
  | .leaf _ :: .node .. :: _ =>
    hasNode a.kids "range_tail" && !pageStep σ (.owned t) a && !pageStep σ (.owned t) s &&
    ((indexedStep r s).bind StepRead.subscript).isNone &&
    (stepRead r.input.cells bt t s).subscript.isSome
  | _ => false

-- Preserve the old two-step requirement as a negative control. The
-- old range constructor resumed ordinary prefixes on the same type.
inductive OldPrefixes : MT → List Tree → Prop
  | range {t s rest} (ordinary : pageStep σ (.owned t) s = false)
      (cell : PrefixCell r t s) (tail : hasNode s.kids "range_tail" = true)
      (next : Prefixes r (.owned t) rest) : OldPrefixes (.owned t) (s :: rest)
  | part {t s rest} (ordinary : pageStep σ (.owned t) s = false)
      (cell : PrefixCell r t s) (tail : hasNode s.kids "range_tail" = false) :
      OldPrefixes (.owned t) (s :: rest)
  | page {t s rest} (page : pageStep σ (.owned t) s = true) : OldPrefixes (.owned t) (s :: rest)

structure OldLinks : Prop where
  selected : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ q, x.2 = placeExpr q →
    ∀ key held a s, placeBase? f x.1 q = some (key,held,[a,s]) →
      ∃ ty t, (key,some ty) ∈ bindingTypes src prm sp f ∧
        @startTy σ (some ty) held = some t ∧ OldPrefixes r t [a,s]

theorem lostSlot_impossible {bt : BodyTypes Ty} {a s : Tree} {t : Ty}
    (h : lostSlot r bt a s t = true) : ¬ OldPrefixes r (.owned t) [a,s] := by
  unfold lostSlot at h
  split at h <;> try contradiction
  rename_i shape
  simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨tail,pa⟩,ps⟩,miss⟩,present⟩ := h
  have no : ¬ PrefixCell r t s := by
    intro cell
    cases cell with
    | field _ _ eq => rw [shape] at eq; cases eq
    | payload _ _ _ _ eq => rw [shape] at eq; cases eq
    | slot bt' _ got =>
      rw [got,Option.bind_some] at miss
      have eq : stepRead r.input.cells bt t s = stepRead r.input.cells bt' t s := by simp [stepRead,shape]
      rw [eq,miss] at present
      cases present
  intro walk
  cases walk with
  | part _ _ wrong => simp [tail] at wrong
  | page wrong => simp [pa] at wrong
  | range _ _ _ rest =>
    cases rest with
    | page wrong => simp [ps] at wrong
    | last _ cell | part _ cell | range _ cell => exact no cell

-- The same missing slot now gives positive evidence. The continuation
-- is at the element type, even for a field or a further subscript.
theorem lostSlot_recovered {bt : BodyTypes Ty} {a s : Tree} {t : Ty} {u : MT} {rest : List Tree}
    (h : lostSlot r bt a s t = true) (first : PrefixCell r t a)
    (single : hasNode s.kids "range_tail" = false)
    (element : r.input.element (.owned t) = some u) (next : Prefixes r u rest) :
    Prefixes r (.owned t) (a :: s :: rest) := by
  unfold lostSlot at h
  split at h <;> try contradiction
  rename_i shape
  simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨tail,plain⟩,_⟩,empty⟩,_⟩ := h
  exact .range plain first tail (.element shape empty single element next)

def badPath (f : SourceFn) (bt : BodyTypes Ty) (x : SPos × Tree) : Bool :=
  match x.2 with
  | .node "expr" [.node "atom" [q]] =>
    match placeBase? f x.1 q with
    | some (key,false,[a,s]) =>
      let bs : List (String × Option MT) := bindingTypes src prm sp f
      bs.any fun (k,ty) => match ty with
        | some (.owned t) =>
          k == key && bs.all (fun y => y.1 != key || y.2 == some (.owned t)) && lostSlot r bt a s t
        | _ => false
    | _ => false
  | _ => false

theorem badPath_blocks {f : SourceFn} (hf : f ∈ (src).fns) {bt : BodyTypes Ty} {x : SPos × Tree}
    (hx : x ∈ typedExprs f) (h : badPath r f bt x = true) :
    ¬ OldLinks r := by
  intro links
  unfold badPath at h
  split at h <;> try contradiction
  rename_i q eq
  split at h <;> try contradiction
  rename_i key a s base
  obtain ⟨ty,u,mem,start,walk⟩ := links.selected f hf x hx q eq key false a s base
  obtain ⟨⟨k,m⟩,_,w⟩ := List.any_eq_true.mp h
  dsimp only at w
  split at w <;> try contradiction
  obtain ⟨both,lost⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨_,same⟩ := Bool.and_eq_true_iff.mp both
  have actual := List.all_eq_true.mp same (key,some ty) mem
  simp at actual
  cases actual
  cases start
  exact lostSlot_impossible r lost walk

-- This tests the retired requirement only.
def blocked (program : SourceProgram) : Bool := Id.run do
  let .ok rr := readParallel given program | return false
  return rr.built.source.fns.any fun f => (bodyAt rr.built f).any fun bt =>
    (typedExprs f).any (badPath rr f bt)

def moreSlices := [arr "a[1_u64..4_u64][2_u64]",arr "&a[1_u64..2_u64][0_u64]",
  small "let a = array_filled::<u64, 5>(value: 4_u64);\n  let r = a[1_u64..4_u64][1_u64];",
  small "let a = array_filled::<u64, 5>(value: 4_u64);\n  let b = &a[1_u64..4_u64];\n  let r = b^[1_u64];"]

theorem blocked_excludes (program : SourceProgram) (read : readParallel given program = .ok r)
    (test : blocked program = true) : ¬ OldLinks r := by
  simp only [blocked,read,Id.run] at test
  obtain ⟨f,hf,someBody⟩ := List.any_eq_true.mp test
  obtain ⟨bt,_,found⟩ := (Option.any_eq_true _ _).mp someBody
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp found
  exact badPath_blocks r hf hx h

#guard (arrays.map blocked) == [false,true,true,true,false,false]
#guard (arrays.map check) == [[],[],[],["ownership"],[],[]]
#guard (moreSlices.map blocked) == [true,true,true,false]
#guard moreSlices.all fun u => clean u && (prefixProbe u).isSome
#guard (arrays[1]?).any fun u => clean u && prefixProbe u == some [false,true,false,true,false,true]
#guard (arrays[2]?).any fun u => clean u && prefixProbe u == some [false,true]
#guard (arrays[0]?).any fun u => clean u && prefixProbe u == some [true,true,true]
#guard clean segments2 && prefixProbe segments2 == some [false]
#guard (tuples.map probe) == [[],["list","TYPE-6"],["list","packing","passed","TYPE-6"],[]]
#guard (tuples.map check) == [[],["TYPE-6"],["TYPE-6"],[]]
#guard (substitutions.take 3).all fun u => complete u && check u == ["FN-2","state"] &&
  admission u resultLookup == ["row"]
#guard (substitutions.drop 3).all clean
#guard ["-checked","*checked","/checked","%checked"].all fun op =>
  let u := missingChecked op
  check u == ["calls"] && projections u == ["fixed"] &&
    rowSummary u == [op ++ ":u8,u64→-"] && (admission u resultLookup).isEmpty

def advanced := [small "let z = if True() {\n    give 2_u8;\n  } else {\n    give 3_u8;\n  }",
  small "let z = if 3_u8 +defined 1_u8 {\n    give 1_u8 *checked 2_u8;\n  } else {\n    give 2_u8 *checked 3_u8;\n  }",
  small "let z = 0_u16;\n  let w = if z == 0_u16 {\n    give 0_u8;\n  } else {\n    give 1_u8;\n  }",
  small "let r = 1_u8 /checked 0_u8;\n  let z = match r {\n    Ok(value: v) => {\n      give v;\n    }\n    Err(error: e) => {\n      give 2_u8;\n    }\n  }",
  bundle "fn main(cell: Shared<u8>) -> result: unit pure waits {\n  atomic s = &cell when s^ == 1_u8 {\n    set s^ = 2_u8;\n  }\n  return unit;\n}\n",
  bundle "fn main(cell: Shared<u8>) -> result: unit pure waits {\n  atomic s = &cell when 1_u8 < 2_u8 {\n    set s^ = 2_u8;\n  }\n  return unit;\n}\n"]
#guard (advanced.take 4).all fun u => clean u && (prefixProbe u).isSome &&
  (infixSites u).any (fun xs => xs.all fun (_,n,ns) => ns.contains n)
#guard (atomicCases ++ advanced.drop 4).all fun u => check u == ["partial"]
#guard (sources.take 3).all fun u => clean u && (prefixProbe u).isSome
#guard ((sources.drop 4).take 2).all fun u => clean u && (prefixProbe u).isSome
#guard (sources.drop 6).all fun u => check u == ["partial"]

-- A bracket after a slice has no cell, which is allowed by the actual
-- StepSelects requirement, including when the range keeps its base type.
theorem emptyStep {g : ReadProgram.Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {s : Tree} {a : Tok} {n : String} {ks more : List Tree} (shape : s.kids = .leaf a :: .node n ks :: more)
    (miss : ((indexedStep r s).bind StepRead.subscript) = none) (t : MT) :
    StepSelects prm src σ t true s := by
  exact (sliceBracket read shape miss t true).2

-- Generalize the negative unit checks to the new operations.
theorem noMoreUnitResult {I : ChapterInput} {ws : List Owned} {t : MT}
    (typed : TypedAs I.chapterSetting [.owned Ty.unit,t] ws) :
    (tableOperation "imax" [] ws).toOption = none ∧
    (tableOperation "ior" [] ws).toOption = none ∧
    (tableOperation "ishr.wrap" [] ws).toOption = none := by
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
  exact ⟨facts .imax _ rfl rowImax rfl pair, facts .ior _ rfl rowIor rfl pair,
    facts .ishrWrap _ rfl rowIshrWrap rfl shift⟩

end Kernel.Review2427Third

namespace Kernel.Review2427Third
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427 Review2427Again

def runSource (program : SourceProgram) : Option Int := do
  let r ← (readParallel given program).toOption
  let env : Env := { inputs := { hostOutcome := fun _ _ => .owned .unit } }
  let c ← Prelude.LinkedCode.ofSource r.built.inv env.inputs r.code.base.params r.built.source
      posInfo (r.outer.apps.map Prod.fst) (r.outer.names r.built)
  let .ended [.owned (.int _ _ n)] _ := Kernel.run c env 4000 | none
  return n

def direct := bundle "fn main() -> result: u16 pure {\n  let a = array_filled::<u16, 4>(value: 7_u16);\n  return a[1_u64..4_u64][2_u64];\n}\n"
def viaRef := bundle "fn main() -> result: u16 pure {\n  let a = array_filled::<u16, 4>(value: 7_u16);\n  let b = &a[1_u64..4_u64];\n  return b^[2_u64];\n}\n"
def outside := bundle "fn main() -> result: u16 pure {\n  let a = array_filled::<u16, 4>(value: 7_u16);\n  return a[1_u64..4_u64][3_u64];\n}\n"
#guard [direct,viaRef].all fun p =>
  complete p && clean p && (prefixProbe p).isSome && runSource p == some 7
#guard blocked direct && !blocked viaRef
#guard check outside == ["state"]
end Kernel.Review2427Third

namespace Kernel.Review2427Third
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes Review2427 Review2427Again

def throughRef := small "let a = array_filled::<u16, 4>(value: 7_u16);\n  let b = &a;\n  let x = b^[1_u64..4_u64][2_u64];"
def sliceField := bundle "struct Pair {\n  x: u16;\n  y: u16;\n}\n\nfn main() -> result: u16 pure {\n  let d = Pair(x: 7_u16, y: 8_u16);\n  let a = array_filled::<Pair, 4>(value: d);\n  return a[1_u64..4_u64][2_u64].x;\n}\n"
def sliceBox := small "let d = box_new::<u16>(value: 7_u16);\n  let a = array_filled::<Box<u16>, 4>(value: move d);\n  let x = a[1_u64..4_u64][2_u64].inner;"
def nestedArray := small "let d = array_filled::<u16, 3>(value: 7_u16);\n  let a = array_filled::<Array<u16, 3>, 4>(value: d);\n  let x = a[1_u64..4_u64][2_u64][1_u64];"
def repeated := arr "a[0_u64..4_u64][1_u64..4_u64][2_u64]"
def boxParam := bundle "fn main(a: &Array<Box<u16>, 4>) -> result: u16 reads(a) {\n  return a^[1_u64..4_u64][2_u64].inner;\n}\n"
def runParam := bundle "fn main(a: &Run<u16>) -> result: unit reads(a) {\n  if 4_u64 <= a^.len {\n    let x = a^[1_u64..4_u64][2_u64];\n  }\n  return unit;\n}\n"
#guard [direct,throughRef].all fun p =>
  check p == [] && prefixProbe p == some [false,true,false,true,false,true]
-- The element before a name is itself a place whose reading is typed.
#eval [direct,throughRef,sliceField,boxParam].map fun p => (check p, prefixProbe p)
#eval arrays.map check
#eval (sources.drop 6).map check
#guard [sliceField,boxParam].all fun p =>
  check p == [] && prefixProbe p == some [false,true,false,true,false,true,false,true]
#guard runSource sliceField == some 7
#guard check runParam == [] && prefixProbe runParam == some (List.replicate 6 false)
#guard check nestedArray == [] &&
  prefixProbe nestedArray == some [true,false,true,true,false,true,true,false,true]
#guard prefixProbe viaRef == some [false,false,false,true]
#guard prefixProbe outside == prefixProbe direct && check outside == ["state"]
-- A second range stays on the run. Selection alone does not establish
-- ownership or flow. Synthetic prefix expressions are visited as well.
#guard (arrays[3]?).any fun p => check p == ["ownership"] && prefixProbe p == some [true,true,false,true]
#guard check repeated == ["flow"] &&
  prefixProbe repeated == some [true,false,false,true,false,false,true,false,false,true]
#guard check sliceBox == ["partial","FN-2"]
end Kernel.Review2427Third
