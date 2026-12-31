import Fixtures.Review2173Mend

namespace Review2173.Mend
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

def verdict (p : SourceProgram) :=
  let a := R p
  match Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p) with
  | .accept => "ok"
  | .reject r => r.rule ++ " " ++ String.intercalate " " r.payload
  | _ => "unfinished"

def stepOnly (extra : String) := bundle ("const seven: u64 = 7_u64;

fn main(a: u64, upper: u64, limit: u64) -> result: u64 pure contract {
  requires a < upper;
  requires forall low(t in 0_u64..upper): t <= limit;
} {
  invariant bounded: a <= limit {
    use low(a);
" ++ (if extra.isEmpty then "" else "    use (" ++ extra ++ ");
") ++ "  }
  return a;
}
")

-- Re-evaluate the steps from the actual entering state with the two
-- source products supplied as a separate diagnostic control.
def illustrate (r : Parallel) (supply : Bool) (addConsts : Bool := false) :=
  let I := r.input
  let base : CertSetting I.chapterSetting.toRelSetting (stateDerivation I.chapterSetting ObligationProblem.derives) :=
    { basis := fun (st : State I.chapterSetting) => basisDecides st
      outcome := fun _ _ => (.unproved, "")
      products := fun _ => if supply then [(.name "n",.name "x",.name "sx"),(.name "n",.name "y",.name "sy")] else []
      same := fun (st : State I.chapterSetting) => sameValue st
      declared := fun t : MT => (t.ownedTy?.map r.built.carrying.declared).getD []
      held := fun _ _ _ => none }
  r.symbolic.table.filterMap fun (q, into) => do
    let .invariant p acts inv _ := into | none
    let steps ← inv.certificate
    let f ← r.built.source.fn? q.fn
    let l := LocalScope.atPoint r.params f q.pos
    let st := (← stateAt r.symbolic r.derive p).applyAll acts
    let target := Stated.rel inv.rel
    let ctx := st.placeCtx target
    let sc := l.scope (rs := I.chapterSetting.toRelSetting)
      { ctx := if addConsts then { ctx with consts := r.built.constantNames } else ctx }
    let cfg := l.setting base
    let ob := Obligation.holds .localInvariant inv.proofOffset target inv.certificate
    let reason := match checkCertificate cfg sc (l.bindReads st) steps target with
      | .ok _ => "ok"
      | .error e => e.condition.tag
    return (r.derive st ob,reason,(certified cfg fun _ => sc).derives (l.bindReads st) ob)

def why (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  (illustrate r false,illustrate r true)
#eval [true,false].map fun w => ["writes(pair.left)", "writes(pair)", "writes(pair.right)", "reads(pair.left)", "reads(pair)"].map fun row => verdict (field row w)
#eval why (scaled "n times (x <= y)")
#eval ["","7_u64 == 7_u64","seven == 7_u64","seven < 7_u64"].map fun x => (certTest (stepOnly x),why (stepOnly x))
#eval ["low(a)","low(a, a)","gone(a)","low(a);\n    use (1_u64 < 0_u64)","low(a);\n    use low(a)"].map fun st => why (usingFact st)
end Review2173.Mend

namespace Review2173.Mend
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

def inactive (ty : String) (includeStep : Bool) := bundle ("struct Pair<T: copy> {
  x: T;
  y: T;
  invariant ordered(p): p.x <= p.y;
}

fn main(pair: Pair<" ++ ty ++ ">, a: u64, upper: u64, limit: u64) -> result: u64 pure contract {
  requires a < upper;
  requires forall low(t in 0_u64..upper): t <= limit;
} {
  invariant bounded: a <= limit {
    use low(a);
" ++ (if includeStep then "    use ordered(pair);
" else "") ++ "  }
  return a;
}
")

def compareScope (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  (r.built.constantNames,illustrate r false,illustrate r false true)

#eval ["seven == 7_u64","seven < 7_u64"].map fun x => compareScope (stepOnly x)
#eval ["Bool","u64","f64"].map fun t => [true,false].map fun b =>
  let p := inactive t b
  (certTest p,stages p,illustrate (project (inputs p none 64) p) false)

#guard [true,false].all fun b =>
  let p := generic b
  checksPass (R p) p && p.records.all record && verdict p == "ok"
#guard ["u8","i32","f32","Bool"].map concreteCarries == [some 1,some 1,some 0,some 0]
#guard ask == some (true,0,2,(false,false,none),true,false,some 2)
#guard [true,false].all fun w =>
  let p := field "writes(pair)" w
  (R p).readable p && verdict p == "ok" && checksPass (R p) p
#guard why (scaled "n times (x <= y)") == ([(true,"no fold",false)], [(true,"ok",true)])
#guard [false,true].map (fun m => let p := twoScopes m; checksPass (R p) p) == [true,false]
#guard [indexBinding "k" "h" "k",indexBinding "k" "h" "h"].map (fun p => checksPass (R p) p) == [true,false]
#guard [timeCall clockFace, timeCall (clockFace ++ "\n")].map (fun p => (R p).readable p) == [true,false]
#guard let p := reference
       let a := R p
       letI := a.bodyTypes p
       checksPass a p && SafetyControls.entryChecked a p ReferenceStart.start &&
         !ReferenceStart.check (ReferenceStart.view p) (a.started p ReferenceStart.start ReferenceStart.formed) (a.functions p)
end Review2173.Mend

namespace Review2173.Mend
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
#guard (compareScope (stepOnly "seven == 7_u64")).2 ==
  ([(true,"formation",false)],[(true,"ok",true)])
#guard (compareScope (stepOnly "seven < 7_u64")).2 ==
  ([(false,"formation",false)],[(false,"not derived",false)])
#guard ["u64","f64","Bool"].map (fun t =>
  [false,true].map fun b => let p := inactive t b; (checksPass (R p) p, (R p).readable p)) ==
  [[(true,true),(true,true)],[(true,true),(true,true)],[(true,true),(true,true)]]
#guard ["low(a)","low(a, a)","gone(a)","low(a);\n    use (1_u64 < 0_u64)","low(a);\n    use low(a)"].map
  (fun x => (certTest (usingFact x)).1) == [true,false,false,false,false]

-- Two files with equal-length prefixes, identical local proofs, and differing requirement order.
def oneFile (fn : String) (flip : Bool) :=
  let a := "  requires v < n;\n"
  let b := "  requires forall f(q in 0_u64..n): q <= m;\n"
  "fn " ++ fn ++ "(v: u64, n: u64, m: u64) -> r: u64 pure contract {\n" ++
    (if flip then b ++ a else a ++ b) ++ "} {
  invariant small: v <= m {
    use f(v);
  }
  return v;
}
"
def twoFiles :=
  Modules.Fixtures.Forms.inputOf (.bundle [([], "first.wf"),([],"second.wf")]) [[]]
    [(([], "first.wf"),oneFile "main" false),(([], "second.wf"),oneFile "also" true)]
#eval (detail twoFiles, (R twoFiles).source twoFiles |>.fns.flatMap fun f =>
  (statementsOf f).filterMap fun (pos,_) => ((R twoFiles).stateParams twoFiles |>.localInvariant f pos).map (·.proofOffset))
end Review2173.Mend

namespace Review2173.Mend
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
#guard [true,false].map (fun w =>
  ["writes(pair.left)", "writes(pair)", "writes(pair.right)", "reads(pair.left)", "reads(pair)"].map
    fun row => let p := field row w; checksPass (R p) p) ==
  [[true,true,false,false,false],[true,true,false,true,true]]
#guard ["","n times (x <= y)","x times (x <= y)"].map (fun step =>
  let p := scaled step; checksPass (R p) p) == [true,true,false]
#guard ["","7_u64 == 7_u64","seven == 7_u64","seven < 7_u64"].map
  (fun x => (certTest (stepOnly x)).1) == [true,true,true,false]
#guard checksPass (R twoFiles) twoFiles
end Review2173.Mend
