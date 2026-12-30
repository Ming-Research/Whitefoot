import Fixtures.ReadingProbe

namespace Kernel.ReadProgram.Probes
open Fixtures

def param (ty body : String) := bundle ("fn inspect(s: &" ++ ty ++ ", i: u64) -> result: unit reads(s) {\n  let r = " ++ body ++ ";\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
def boundary (body : String) := bundle ("fn main() -> result: unit pure {\n  let x = " ++ body ++ ";\n  return unit;\n}\n")
def wrongResult := bundle "fn main() -> result: unit pure {\n  let o = Ok<u64, Overflow>(value: 1_u64);\n  let x = propagate o;\n  return unit;\n}\n"
def constParam := bundle "fn get<const n: u8>() -> result: u8 pure {\n  return n;\n}\n\nfn main() -> result: unit pure {\n  let x = get::<256>();\n  return unit;\n}\n"
def runArray (ty : String) := bundle ("fn inspect(s: &" ++ ty ++ ") -> result: unit reads(s) {\n  let r = &s^[0_u64..1_u64];\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

-- Each negative observation below has a full reading. Chapter six
-- diagnoses some independently of the projections.
def wrongBorrow := small "let x = 1_u8;\n  let y = Ok<u64, Overflow>(value: &x);"
#guard probe wrongBorrow == ["plain","callee","TYPE-5"]
#guard probe wrongResult == ["failure","callee"]
#guard probe constParam == ["literal","callee","CONST-1"]
#guard probe (runArray "[Run<u64>]") == ["run","callee","TYPE-8"]
#guard probe (boundary "1_u64 +checked 2_u64") == ["expressions","callee"]
#guard probe (boundary "1_u64 +defined 2_u64") == ["expressions","callee"]

#guard [param "Paged<u64>" "&s^[0_u64..1_u64]",
  param "Array<Array<u64, 2>, 2>" "&s^[i][0_u64..1_u64]",
  param "Array<Array<u64, 2>, 2>" "&s^[0_u64..2_u64][i][0_u64..1_u64]",
  param "Array<u64, 2>" "&s^[0_u64..1_u64][0_u64..1_u64]",
  runArray "Paged<u64>", boundary "1_u64 + 2_u64", boundary "1_u64 == 2_u64",
  boundary "1_u64 < 2_u64", boundary "1_u64 +wrap 2_u64", boundary "ineg.checked(1_i8)",
  boundary "cvt.checked::<u64, u8>(2_u64)"].all (fun p => probe p == ["callee"])
end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures

-- In an infix expression fixedType consults neither of the two
-- existential maps. The original span knows the checked result type.
def infixConflict (program : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given program | return false
  let p := r.code.base.params
  let src := r.built.source
  return r.unread.isEmpty && src.fns.any fun f => (typedExprs f).any fun (pos,e) =>
    match e.kids with
    | [_,.node "infix_tail" (_::_)] =>
      let fixed := fixedType p r.params src (fun _ => none) (fun _ => none) f pos e
      (show Option (Option MT) from fixed) == some (some (.owned Ty.u64)) &&
        (show Option MT from r.params.exprTy f pos e) == some (.owned (Ty.result Ty.u64 Ty.overflow))
    | _ => false
#guard infixConflict (boundary "1_u64 +checked 2_u64")
#guard !infixConflict (boundary "1_u64 + 2_u64")

-- A source with the record reader, the state data and the body
-- reader all complete can still have a chapter six diagnostic.
def complete (p : SourceProgram) (g : Given := Fixtures.given) : Bool :=
  (ReadRecords.unreadProgram p).isEmpty && (unreadData g p).isEmpty &&
    (readParallel g p).toOption.any (·.unread.isEmpty)
#guard [wrongBorrow, wrongResult, constParam, runArray "[Run<u64>]", wrapped "1_u8",
  boundary "1_u64 +checked 2_u64",segments,
  small "let x = 1_u64;\n  let y = &x;\n  let z = &y;",
  bundle "fn main() -> result: u64 pure {\n  return 1_u8;\n}\n"].all (fun p => complete p)

end Kernel.ReadProgram.Probes
