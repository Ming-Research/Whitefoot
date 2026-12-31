import Fixtures.EntryArguments
import Fixtures.ParallelRuntime
import Fixtures.ParallelVariants

namespace ParallelExecution
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelRuntime ParallelVariants

def serial := prog "  let x = 0_u64;
  for (
    i in 1_u64..3_u64
  ) {
    set x = i;
  }
"

def fromMain (indexed : Bool) := bundle ("fn echo(x: u64) -> result: u64 pure {
  return x;
}

fn main(items: &Array<u64, 4>) -> result: unit reads(items) {
  let i = 1_u64;
" ++ (if indexed then "  let a = echo(x: items^[i]);
  let b = echo(x: items^[i]);
" else "  let a = echo(x: i);
  let b = echo(x: i);
") ++ "  return unit;
}
")

def reached (src : SourceProgram) (start : EntryStart) (ok : start.Formed) := (readParallel given src).toOption.map fun r => Id.run do
  let code : Started SiteCode := ⟨r.code, start, ok⟩
  let mut m := Machine.start code
  let mut seen := []
  for _ in [:100] do
    if m.ended.isSome then break
    for st in m.strands do
      if st.pending.isEmpty then
        if let .run := st.mode then
          if let some f := st.frames.head? then
            let p := f.point
            if p.fn == "main" && (p.phase == 3 || p.phase == 0) then
              seen := (p.pos,p.phase,(r.inMember p).isSome,ParallelLaws.points r p) :: seen
    let some nxt := (nextMachines code ({} : Env) m).head? | break
    m := nxt
  return (m.ended.isSome,seen)

open OwnFixture.EntryArguments
def input : EntryStart :=
  { args := passes "items" (lent "k")
    caller := [("k", .fullArray [.int 64 false 1,.int 64 false 2,.int 64 false 3,.int 64 false 4])] }

theorem formed : input.Formed := formed_of_check (by decide +kernel)
#guard results serial == some (0,[],true,true,true,12,[])
#guard (reached serial {} EntryStart.formed_empty).any fun (ended,ps) =>
  ended && (ps.filter fun (_,ph,_,_) => ph == 3) ==
    List.replicate 2 ([1],3,false,some (4,3,3,true,true))

-- Both calls are reached as members with numbered states.
#guard (reached (fromMain true) input formed).any fun (ended,ps) =>
  ended && (ps.filter fun (_,_,inside,_) => inside) ==
    [([2],0,true,some (4,0,0,true,true)),([1],0,true,some (3,0,0,true,true))]
#guard calls (fromMain true) == some (0,[2],[(true,[["items^","i@[0]"]]),(true,[["items^","i@[0]"]])])
#guard evidence (fromMain true) == some ([1,2].map fun j =>
  let x := "[" ++ toString j ++ "].0 argument x"
  (some (some ("items^",[.index "@pos0"]), [("i@[0]",[])]),
    [([("x",x)], some [("items^",[.index (x ++ " offset 0")]),("i@[0]",[])])]))
#guard (readParallel given (fromMain true)).toOption.any fun r =>
  r.answers.isSome && ParallelLaws.expectedViews (ParallelLaws.testViews r) && ParallelLaws.entriesRelated r &&
    r.code.sites.any fun s => s.first == [1] && s.count == 2 &&
      [0,1].all fun k => (r.accesses s k).any fun xs =>
        xs.map (·.argument) == [some 0,some 0] &&
        xs.map (fun a => a.foot.place.map (·.root)) == [some (.refParam "items"),some (.binding "i@[0]")]
#guard (reached (fromMain false) input formed).any fun (ended,ps) =>
  ended && (ps.filter fun (_,_,inside,_) => inside).length == 2
#guard calls (fromMain false) == some (0,[2],[(true,[["i@[0]"]]),(true,[["i@[0]"]])])
end ParallelExecution
