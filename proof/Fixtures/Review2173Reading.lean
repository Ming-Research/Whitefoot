import Fixtures.ProgramCorrespondence
import Fixtures.ProgramEntryPoints
import Fixtures.ProgramFiles
import Fixtures.ProgramInventory
import Fixtures.ProgramHosts
import Fixtures.ProgramAliases
import Fixtures.ProgramRanges

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

def divProgram (generic : Bool) (divisor : Nat) :=
  bundle ("fn divide" ++ (if generic then "<T: copy>" else "") ++ "() -> result: u64 pure {
  return 1_u64 / " ++ toString divisor ++ "_u64;
}

fn main() -> result: unit pure {
  return unit;
}
")

def observations (p : SourceProgram) :=
  let g := inputs p none 64
  (checksPass (R p) p, (R p).readable p, (uninstantiated g p).length, ((R p).bodies p).length)

#eval [false, true].flatMap fun g => [0,1].map fun d => observations (divProgram g d)

/-- The same function at an instance that `main` reaches. -/
def divInstance (divisor : Nat) := bundle ("fn divide<T: copy>() -> result: u64 pure {
  return 1_u64 / " ++ toString divisor ++ "_u64;
}

fn main() -> result: u64 pure {
  let x = divide::<u8>();
  return x;
}
")

-- A generic function is judged at its instances. With none it is no judgment
-- of the reader's, and the program still gets a verdict.
#guard [0,1].map (fun d => observations (divProgram true d)) == [(true,true,1,1),(true,true,1,1)]
#eval [0,1].map fun d => observations (divInstance d)
#guard [0,1].map (fun d => let o := observations (divInstance d); (o.1,o.2.1)) == [(false,true),(true,true)]
#guard !(observations (divProgram false 0)).1

def stale := bundle "fn main(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  let length = &entries^.len;
  set keys^ = key_set_new(capacity: 0_u64);
  return length^;
}
"

#guard checksPass (R stale) stale
#guard [ParallelLaws.loneReturn, ParallelLaws.pair,reference,ParallelVariants.indexed,ParallelPaths.constantIndex].all
  fun p => checksPass (R p) p
#guard ["first","second","third"].all fun x => byName graphProgram x |>.2.1
#guard !(R ParallelLaws.emptyBody).readable ParallelLaws.emptyBody
#guard !(programReader ParallelLaws.pair none 0).readable ParallelLaws.pair

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader ParallelPaths
#guard (problems ParallelVariants.indexed).contains (2,4,"Kernel.Sym.at 1",true,false) && mapped ParallelVariants.indexed 2 4
#guard (problems constantIndex).contains (2,0,"Kernel.Sym.at 0",false,true) && mapped constantIndex 2 0
#guard released ParallelLaws.pair == [("main",[2],0,["y@[1]", "x@[0]"])]
#guard checksPass (R (beside true)) (beside true) && coarser (beside true) == (true,false)
#guard rowProbe (prerequisite false) == ("[]", (true, []), some (true, false))
#guard rootedChecks "x#" == (true,true,[(true,true)])
#guard continuation ordinary == some (0,[1],[some 1],some ("main",1),none)
#guard continuation middle == some (0,[6],[some 1],some ("main",1),none)
#guard [swaps "u8",swaps "u64",libraryOnly,middle,branch].all fun p => checksPass (R p) p
#eval ["Shared<u64>","SharedRead<u64>"].map fun k => (targetModes k,domain (atomicSource k))
end Review2173
