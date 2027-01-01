import Whitefoot.ReadProgram.MemberCalls
import Fixtures.ParallelLaws
import Fixtures.ProgramSource
namespace ParallelCalls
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

-- Both reads keep the distinction between a reference parameter and a binding.
#guard (readParallel given through).toOption.any fun r =>
  let ns := r.calls.readings.flatMap fun (_,f) => f.view.nodes.filterMap fun n => do
    let site ← n.callSite?
    let b ← boundaryOf r.calls.functions site.callee
    let [.byValue false (some p) [] _] := site.args | none
    return (p.root, (List.range site.args.length).all (agrees b site.args))
  r.unread.isEmpty && ns == [(.refParam "a",true),(.refParam "a",true)] &&
    r.code.sites.any fun s => s.count == 2 && [0,1].all fun i =>
      (r.accesses s i).any fun xs => xs.length == 1 && xs.all fun a =>
        a.argument == some 0 && a.foot.place.any (fun p => p.root == .refParam "a")

open CallPlaces
#guard (symbolicPlace ⟨.refParam "a",[]⟩).map operandPath == some ⟨.refParam "a",[]⟩

-- A spare occurrence can itself be a second forwarded call write.
#guard let k := accessKey (some ([0],.binding "x")) (.callWrite 0 "put" "a")
       !account [k] [k,k] && !account [k,k] [k]

def concreteCheck (steps : String) : Bool := Id.run do
  let src := generic steps
  let .ok r := readParallel given src | return false
  let j := r.judges
  let written := {j with steps := fun l => {j.steps l with written := true}}
  let [v] := r.certified | return false
  return !r.unread.isEmpty && r.answers.isNone && (allApart given src).map (fun a => concreteOf given src a.loop.f.name) == [true] &&
    !(j.steps v).written && (j.certificate v).isNone &&
    (written.certificate v).map (·.rule) == (if steps.isEmpty then none else some "PRF-1")

#guard concreteCheck ""
#guard concreteCheck "      use (a < b);\n"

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

-- Match each of the two continuations only to its own numbered call.
-- The original transfer has no annotations in either program.
def matchedCalls (src : SourceProgram) (root : String) : Bool := Id.run do
  let .ok r := readParallel given src | return false
  let mut hits := []
  for (fn, body) in r.calls.readings do
    for (node,j) in body.view.nodes.zipIdx do
      if node.callSite?.isSome then
        let mut count := 0
        for (q,_) in r.symbolic.table do
          if let some x := r.transferAt fn j q then
            if !x.info.valueAccesses.isEmpty then return false
            let some [a] := actualAccesses x.before x.info | return false
            if a.argument != "x" || a.root != root || a.consumes || !a.path.isEmpty then return false
            if (actualAccesses [] x.info).isSome then return false
            hits := q :: hits
            count := count + 1
        if count != 1 then return false
  return hits.eraseDups.length == 2

#guard matchedCalls through "a^"
#guard matchedCalls ParallelLaws.echo "a@[0]"
#guard let k := accessKey (some ([0],.refParam "a")) .read
       !account [k] [k,k] && account [k,k] [k,k]
#guard (symbolicPlace ⟨.refParam "a",[.below 2 "holder"]⟩).isNone

-- A failure to project keeps the original unresolved occurrence.
#guard (readParallel given through).toOption.any fun r =>
  r.calls.readings.any fun (_,body) => body.view.nodes.any fun node =>
    node.callSite?.any fun site => (boundaryOf r.calls.functions site.callee).any fun b =>
      let path : CodePath := ⟨.refParam "a",[.below 2 "holder"]⟩
      let changed := {site with args := [.byValue false (some path) [] "v"]}
      !agrees b changed.args 0 &&
        (callPart 0 b changed (fun _ _ => (none : Option (Located CodePath)))).any fun a =>
          a.argument == some 0 && a.foot.place.isNone && !a.foot.use.writes

private def acts : List (Act (siteStateSetting { aliases := [], fns := [] })) :=
  [.read "v offset 0" "i" [], .read "v offset 1" "i" [],
   .read "v" "a^" [.index "v offset 0", .index "v offset 1"],
   .lit "w" (.int 64 false 0) (.owned Ty.u64)]

#guard (actionOperand acts "x" "v").any fun op =>
  op.accesses.map (·.root) == ["a^","i","i"]
#guard (actionOperand acts "x" "w").any (·.accesses.isEmpty)
#guard (actionOperand acts "x" "missing").isNone
-- Every row calls a function its instance calls: an ordinary one, an instance
-- of a generic one, and one a function parameter stands for. Without the names
-- of those calls the same check reports each of them.
def callees (src : SourceProgram) : Option (Nat × Nat) :=
  (readParallel given src).toOption.map fun r =>
    let prm := r.code.base.params
    ((r.built.strayCallees prm).length, (r.built.strayFrom prm fun _ => []).length)

def passing := bundle "fn echo(x: u64) -> result: u64 pure {
  return x;
}

fn apply<fn f(x: u64) -> result: u64 pure>(x: u64) -> result: u64 pure {
  return f(x: x);
}

fn main() -> result: unit pure {
  let a = apply::<fn echo>(x: 1_u64);
  return unit;
}
"

#guard callees through == some (0, 2)
#guard callees (generic "") == some (0, 1)
#guard callees passing == some (0, 2)

end ParallelCalls
