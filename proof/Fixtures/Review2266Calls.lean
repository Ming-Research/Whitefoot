import Whitefoot.ReadProgram.Parallel
import Fixtures.ProgramSource
namespace Review2266
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def through := bundle "fn echo(x: u64) -> result: u64 pure {
  return x;
}

fn read(a: &u64) -> result: unit reads(a) {
  let b = echo(x: a^);
  let c = echo(x: a^);
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

def generic (step : String) := bundle ("fn fill<T>() -> result: unit pure {
  for (
    i in 0_u64..2_u64,
    apart(a, b) {
" ++ step ++ "    }
  ) {
    let x = i;
  }
  return unit;
}

fn main() -> result: unit pure {
  fill::<u64>();
  return unit;
}
")

-- Both actual calls have by-value operands that the proved projection cannot read.
#guard (readParallel given through).toOption.any fun r =>
  let ns := r.calls.readings.flatMap fun (_,f) => f.view.nodes.filterMap fun n => do
    let site ← n.callSite?
    let b ← boundaryOf r.calls.functions site.callee
    let [.byValue false (some p) [] _] := site.args | none
    return (p.root, (List.range site.args.length).all (agrees b site.args))
  r.unread.isEmpty && ns == [(.refParam "a",false),(.refParam "a",false)] &&
    r.code.sites.any fun s => s.count == 2 && [0,1].all fun i =>
      (r.accesses s i).any fun xs => xs.length == 1 && xs.all fun a =>
        a.argument == some 0 && a.foot.place.any (fun p => p.root == .refParam "a")

open CallPlaces
example {σ : StateSetting} (b : Boundary Ty RelClause) (info : CallInfo σ) (v : String) (ss : List RStep) :
    let args := [CallArg.byValue false (some ⟨.refParam "a",ss⟩) [] v]
    ¬ Evaluated b (observedCall b args info) args operandPath (operand b args) := by
  intro args h
  have impossible := h.atArg 0
  have missing : operand b args 0 = none := by
    simp [args, operand, symbolicPlace]
  rw [missing] at impossible
  exact impossible _ _ _ _ rfl

-- A spare occurrence can itself be a second forwarded call write.
#guard let k := accessKey (some ([0],.binding "x")) (.callWrite 0 "put" "a")
       account [k] [k,k] && !account [k,k] [k]

def concreteCheck (steps : String) (rule : Option String) : Bool := Id.run do
  let src := generic steps
  let .ok r := readParallel given src | return false
  let j := r.judges
  let concrete := {j with steps := fun l => {j.steps l with written := false}}
  let [v] := r.certified | return false
  return r.unread.isEmpty && (allApart given src).map (fun a => concreteOf given src a.loop.f.name) == [true] &&
    (j.steps v).written && (j.certificate v).map (·.rule) == rule && (concrete.certificate v).isNone

#guard concreteCheck "" none
#guard concreteCheck "      use (a < b);\n" (some "PRF-1")

def unused := bundle "fn spare<T>() -> result: unit pure {
  for (
    i in 1_u64..3_u64,
    apart(a, b) {
    }
  ) {
    for (
      j in 0_u64..2_u64,
      apart(p, q) {
      }
    ) {
      let x = i;
    }
  }
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"
#guard (readParallel given unused).toOption.any fun r =>
  let ls := allApart given unused
  ls.map (·.loop.loop) == [[0],[0,0,0]] && ls.all (fun a => a.generic.isSome && a.origin.isSome) &&
    r.unread.length == 2 && r.answers.isNone
end Review2266
