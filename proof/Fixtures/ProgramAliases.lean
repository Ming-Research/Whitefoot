import Fixtures.ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance aliasTyEq : DecidableEq Ty := Ty.decEq

def beside (aliasing : Bool) := bundle ("struct Owner {
  value: u64;
  box: Box<u64>;
}

fn both(r: &u64, owner: Owner) -> result: unit pure {
  return unit;
}

fn main(x: Owner, y: u64) -> result: unit pure {
  let z = both(r: &" ++ (if aliasing then "x.value" else "y") ++ ", owner: move x);
  return unit;
}
")

def coarser (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  letI := r.built.typeSys
  (callsAll r.calls.functions r.calls.nodeStates cutCallOk,
   callsAll r.calls.functions r.calls.nodeStates fun b o _ s => wholeCallOk b o s)

#guard [true,false].map (sample ∘ beside) == [(true,[17]),(true,[])]
#guard [true,false].map (coarser ∘ beside) == [(true,false),(true,true)]

#guard [true,false].map (fun b =>
  let p := beside b
  let r := project (inputs p none 64) p
  letI := r.built.typeSys
  (checksPass (R p) p,coarseCallsOk r.calls.functions r.calls.nodeStates)) == [(true,false),(true,true)]

def oneArray (aliasing : Bool) := bundle ("fn copy_at(src: &Array<u64, 4>, dst: &Array<u64, 4>, i: u64, j: u64) -> result: unit reads(src[i]), writes(dst[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  set dst^[j] = src^[i];
  return unit;
}

fn main(x: Array<u64, 4>, y: Array<u64, 4>) -> result: unit pure {
  let z = copy_at(src: &x, dst: &" ++ (if aliasing then "x" else "y") ++ ", i: 0_u64, j: 1_u64);
  return unit;
}
")
def stages (p : SourceProgram) :=
  let a := R p
  let c := a.symbolic p
  (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).map fun r =>
    match r.fault with
    | .unread w | .shadowing w | .repeated w => w
    | .noState => "state"
    | .operation _ => "op"
    | .obligation _ => "obl"
    | .unformed _ => "formation"
#guard [true,false].map (sample ∘ oneArray) == [(false,[17]),(false,[])]
#guard [true,false].all fun a =>
  stages (oneArray a) == ["the length a subscript by [0].0 written offset 0 selects in"]
end ProgramReader
