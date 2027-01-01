import Fixtures.ParallelBoundary
import Fixtures.ParallelEntry
import Fixtures.ParallelCalls

namespace ParallelVariants
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
def boxed (claim : Bool) : SourceProgram :=
  let t := FirstCaseCorners.textOf (ParallelBoundary.parcel claim)
  let t := t.replace "fn wrap_cell() -> result: Parcel" "nocopy struct Envelope {
  parcel: Parcel;
}
fn wrap_cell() -> result: Envelope"
  processBundle (t.replace "return move bundle;" "let result_box = Envelope(parcel: move bundle);
  return move result_box;")
#guard ParallelBoundary.compareReaders (boxed false) 0
#guard ParallelBoundary.compareReaders (boxed true) 0

#guard [false,true].all fun lp => ParallelEntry.entryNames "Result<u32, u8>" lp [] &&
  ParallelEntry.entryNames "Array<u32, 3>" lp ["a"]

open Kernel.Prelude
def takeBack : Option Bool := do
  let t := Ty.int 32 false
  let slots := Ty.prelude "Slots" [t] [.lit 4]
  let take ← specializationOf "take_back" [slots,t]
  let d ← linkedDecl take.fn take.contract (some take.fn.name)
  let check := fun row => windowsRead { SharedOffsets.program "lo" with linked := [("take",row)] }
  return check d && !check {d with effects := d.effects.drop 1} && !check {d with params := []}
#guard takeBack == some true

def fill (generic : Bool) := bundle ("fn fill" ++ (if generic then "<T>" else "") ++ "() -> result: unit pure {
  for (
    i in 3_u64..6_u64,
    apart(a, b) {
      use (a < b);
    }
  ) {
    let x = i;
  }
  return unit;
}

fn main() -> result: unit pure {
" ++ (if generic then "  fill::<u8>();
  fill::<u64>();
" else "  fill();
") ++ "  return unit;
}
")
#guard (readParallel given (fill true)).toOption.any fun r =>
  r.certified.length == 2 && r.answers.isNone && r.loops.unread.length == 2 &&
  r.certified.all fun l => !(r.judges.steps l).written && (r.judges.certificate l).isNone
#guard (readParallel given (fill false)).toOption.any fun r =>
  r.certified.length == 1 && r.unread.isEmpty && r.certified.all fun l =>
    (r.judges.steps l).written && (r.judges.certificate l).map (·.rule) == some "PRF-1"

#guard let w := accessKey (some ([1],.refParam "b")) (.callWrite 2 "inc" "b")
       let x := accessKey (some ([1],.refParam "b")) .read
       account [x,w,x] [w,x,x] && !account [x,w] [x,w,w] && !account [x] [w,x] &&
       !account [w,x] [x,w,x] && !account [x,w,x] [x,w]

def argText (t arg : String) : String := ("fn echo(x: u64) -> result: u64 pure {
  return x;
}

fn read(buffer: &" ++ t ++ ") -> result: unit reads(buffer) {
  let i = 1_u64;
  let b = echo(x: " ++ arg ++ ");
  let c = echo(x: " ++ arg ++ ");
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
")
def argProgram (t arg : String) := bundle (argText t arg)
#guard ParallelCalls.matchedCalls (argProgram "u64" "buffer^") "buffer^"

def calls (src : SourceProgram) := (readParallel given src).toOption.map fun r =>
  (r.unread.length,r.code.sites.map (·.count), r.calls.readings.flatMap fun (fn,body) =>
    body.view.nodes.zipIdx.filterMap fun (n,j) => do
      let site ← n.callSite?
      let b ← boundaryOf r.calls.functions site.callee
      let hits := r.symbolic.table.filterMap fun (q,_) => do
        let x ← r.transferAt fn j q
        return (← actualAccesses x.before x.info).map (·.root)
      return ((List.range site.args.length).all (agrees b site.args),hits))

def evidence (src : SourceProgram) := (readParallel given src).toOption.map fun r =>
  (r.calls.readings.flatMap fun (fn,body) =>
    body.view.nodes.zipIdx.filterMap fun (n,j) => do
      let site ← n.callSite?
      let b ← boundaryOf r.calls.functions site.callee
      let idx ← r.calls.points.bodies.parts.findIdx? (·.1 == fn)
      let pt ← r.calls.points.sourcePoint idx j
      let want := (operand b site.args 0).map fun a => (a.source,a.offsets)
      let hits := r.symbolic.table.filterMap fun (_,e) => do
        let .continuation p acts info _ := e | none
        guard (p == SPt.of pt)
        return (info.values, (actualAccesses acts info).map fun xs => xs.map fun a => (a.root,a.path))
      return (want,hits))
def indexed := argProgram "Array<u64, 4>" "buffer^[i]"
#guard calls indexed == some (0,[2],[(true,[["buffer^","i@[0]"]]),(true,[["buffer^","i@[0]"]])])
#guard calls (argProgram "Array<u64, 4>" "buffer^[0_u64]") == some (0,[3],[(true,[["buffer^"]]),(true,[["buffer^"]])])
#guard calls (argProgram "Array<u64, 4>" "4_u64") == some (0,[3],[(true,[[]]),(true,[[]])])
#guard evidence indexed == some ([1,2].map fun j =>
  let x := "[" ++ toString j ++ "].0 argument x"
  (some (some ("buffer^",[.index "@pos0"]), [("i@[0]",[])]),
    [([("x",x)], some [("buffer^",[.index (x ++ " offset 0")]),("i@[0]",[])])]))
#guard (readParallel given indexed).toOption.any fun r =>
  r.answers.isSome && r.code.sites.any fun s => s.first == [1] && s.count == 2 &&
    [0,1].all fun k => (r.accesses s k).any fun xs =>
      xs.map (·.argument) == [some 0,some 0] &&
      xs.map (fun a => a.foot.place.map (·.root)) == [some (.refParam "buffer"),some (.binding "i@[0]")]

def nested := argProgram "Array<Array<u64, 4>, 4>" "buffer^[i][0_u64]"
def indirect := argProgram "Array<u64, 4>" "buffer^[buffer^[i]]"
def owned := bundle (((argText "Array<u64, 4>" "buffer[buffer[i]]").replace "buffer: &" "buffer: ").replace "reads(buffer)" "pure")
#guard calls nested == some (0,[],[(true,[["buffer^","i@[0]"]]),(true,[["buffer^","i@[0]"]])])
#guard calls owned == some (0,[],[(true,[["buffer","i@[0]","buffer"]]),(true,[["buffer","i@[0]","buffer"]])])

-- An offset read through the same reference stays in the argument that
-- uses it. Both reads of the reference and the index are listed.
#guard calls indirect == some (0,[],[(true,[["buffer^","i@[0]","buffer^"]]),(true,[["buffer^","i@[0]","buffer^"]])])

def names (src : SourceProgram) := (readParallel given src).toOption.map fun r =>
  r.calls.readings.flatMap fun (fn,body) =>
    body.view.nodes.zipIdx.flatMap fun (_,j) =>
      r.symbolic.table.filterMap fun (q,_) => do
        let x ← r.transferAt fn j q
        return x.names.map fun a => (a.action, a.capture)

#guard names nested == some ([1,2].map fun j =>
  let x := s!"[{j}].0 argument x offset "
  [(x ++ "0","@pos1"),(x ++ "1","@pos0")])
#guard names owned == some ([1,2].map fun j =>
  let x := s!"[{j}].0 argument x offset 0"
  [(x ++ " offset 0","@pos1"),(x,"@pos0")])
#guard (translateIndex [] (.index "missing")).isNone
end ParallelVariants
