import Whitefoot.SuppliedConditions
import Fixtures.ProgramCorrespondence
import Fixtures.ProgramCalls

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

def leafCall (aliasing : Bool) := bundle ("struct Pair {
  left: u64;
  right: u64;
}

fn put(dst: &Pair, src: &Pair) -> result: unit writes(dst.left), reads(src.right) {
  let x = src^.right;
  set dst^.left = x;
  return unit;
}

fn main(a: Pair, b: Pair) -> result: unit pure {
  put(dst: &a, src: &" ++ (if aliasing then "a" else "b") ++ ");
  return unit;
}
")

def recurse := bundle "fn main(n: u64) -> result: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  return main(n: n - 1_u64);
}
"

def repeatCall := bundle "fn main() -> result: unit pure {
  return main();
}
"

def constantCall := bundle "const x: u64 = 4_u64;

fn put(a: &u64) -> result: unit writes(a) {
  set a^ = 0_u64;
  return unit;
}

fn main() -> result: unit pure {
  put(a: &x);
  return unit;
}
"

def checks (p : SourceProgram) :=
  ((R p).readable p,sample p)

#guard [leafCall true, leafCall false, fieldCall "a", fieldCall "b",recurse, repeatCall,constantCall,
  contracts,constants,twice,relying false,requiring "3_u64",savedOffset, ParallelVariants.boxed false,
  ParallelVariants.boxed true].map checks ==
  [(true,false,[22]),(true,false,[22]),(true,false,[17,22]),(true,false,[22]),(false,false,[]),
   (true,true,[]),(false,false,[]),(true,false,[22]),(true,true,[]),(false,false,[]),(true,true,[]),
   (true,true,[]),(true,true,[]),(false,false,[]),(false,false,[])]

def writePair (aliasing : Bool) := bundle ("struct Pair {
  left: u64;
  right: u64;
}

fn put(a: &Pair, b: &Pair) -> result: unit writes(a.left), writes(b.right) {
  set a^.left = 1_u64;
  set b^.right = 2_u64;
  return unit;
}

fn main(a: Pair, b: Pair) -> result: unit pure {
  put(a: &a, b: &" ++ (if aliasing then "a" else "b") ++ ");
  return unit;
}
")
#guard ([leafCall true, leafCall false, writePair true, writePair false, fieldCall "b"].map
  fun p => (checks p, callVerdicts p)) ==
  [((true,false,[22]),some ["EFF-1"]),((true,false,[22]),some ["EFF-1"]),
   ((false,false,[]),some []),((false,false,[]),some []),((true,false,[22]),some ["EFF-1"])]
end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def discardResult (ignored : Bool) := bundle ("struct Pair {
  left: u64;
  right: u64;
}

fn make() -> result: Pair pure {
  return Pair(left: 1_u64, right: 2_u64);
}

fn main() -> result: unit pure {
  " ++ (if ignored then "" else "let v = ") ++ "make();
  return unit;
}
")

def hostChecks (p : SourceProgram) :=
  let a := programReader p (some (.decl ⟨[], []⟩ "run")) 64
  (a.readable p,checksPass a p, (a.functions p).filterMap fun f =>
    (a.declaration p f.name).map fun (s,_,_) =>
      (s.formed, s.params.map Prod.fst == s.contract.params))

#guard [discardResult true,discardResult false].all fun p => checks p == (true,true,[])
#guard [outside,supplies].map hostChecks ==
  [(true,false,[(true,true)]),(true,false,List.replicate 5 (true,true))]

open Modules.Fixtures.Forms (inputOf mainFile libFile)

def withHost (main decl : String) :=
  inputOf (.bundle [mainFile]) [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["a"]]
    [(mainFile,main),((Modules.Reader.stdDir,"modules.wfg"),"pkg::a: [];\n"),
      (libFile "a" "module.wfm",decl)]

def hostWrite (contract : String) := withHost
  "fn main() -> result: unit pure {
  let x = 1_u64;
  let y = std::a::probe(p: &x);
  return unit;
}
" ("public fn probe(p: &u64) -> result: u64 writes(p)" ++ contract ++ " doc \"Asks.\";\n")

def libraryOnly := bundle "fn main() -> result: unit pure {
  let v = slots_new::<u64, 4>();
  place_back(window: &v, value: 2_u64);
  return unit;
}
"

def probes := [hostWrite "",hostWrite " contract {\n  ensures p^ < 9_u64;\n}",libraryOnly]
/-- The second interface's postcondition reads through a reference that the
function writes, so its declaration withholds the program's verdict. -/
#guard probes.map (fun p => (R p).readable p) == [true,false,true]
#guard probes.all fun p =>
  ((R p).functions p).all fun f => ((R p).declaration p f.name).all fun (s,_,_) => s.formed
#guard probes.map (fun p => checksPass (R p) p) == [false,false,true]

def packageOnly (p : SourceProgram) : Reader :=
  { R p with suppliedDecl := fun d => match d with
      | .decl m _ => m.pkg == p.stdRoot
      | _ => false }

#guard probes.map (fun p => checksPass (packageOnly p) p) == [true,false,true]

def selectionFound (a : Reader) (p : SourceProgram) (caller : String) (off : Nat) : Bool :=
  ((a.params p).target caller off).any fun t =>
    match t.kind with
    | .host .. => (a.declaration p t.name).any fun (s,_,_) =>
        s.contract.ensures.any fun e => (e.atResult s.contract.result).1.readUses.any fun u => u.selection.isSome
    | _ => false

def selectsHost (p : SourceProgram) :=
  (project (inputs p none 64) p).outer.calls.any fun c => selectionFound (R p) p c.caller c.offset

#guard probes.map selectsHost == [false,true,false]

theorem hostConflict {p : SourceProgram} (hit : selectsHost p = true) : ¬ DeclarationsAgree (R p) p := by
  intro agree
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp hit
  unfold selectionFound at h
  cases target : ((R p).params p).target c.caller c.offset with
  | none => rw [target] at h; contradiction
  | some t =>
    obtain ⟨s,ty,ws,d,decl,_,same⟩ := agree _ _ _ target
    rw [target,Option.any_some] at h
    cases kind : t.kind with
    | supplied => rw [kind] at h; contradiction
    | host =>
      rw [kind] at h
      dsimp only at h
      rw [decl,Option.any_some] at h
      obtain ⟨e,he,used⟩ := List.any_eq_true.mp h
      obtain ⟨u,hu,yes⟩ := List.any_eq_true.mp used
      rw [(same.host _ _ _ kind).2.2.2.2 e he u hu] at yes
      exact Bool.false_ne_true yes

end ProgramReader
