import Whitefoot.ReadProgram.ReferenceReading
import Fixtures.ProgramCorrespondenceDefs

/-!
# Borrows through reference variables [REF-1]

A borrow of a field goes through the reference's referent. The same borrow
without that step is refused, whether it is bound, written after the reference
is assigned again, or passed to a call.
-/

namespace ProgramBorrows
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

private def pair := "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n"

private def once (borrow use : String) := bundle (pair ++
  "fn main(a: Pair) -> result: unit pure {\n  let r = &a;\n  let s = " ++ borrow ++ ";\n  let e = " ++ use ++
  ";\n  return unit;\n}\n")

private def again (borrow : String) := bundle (pair ++
  "fn main(a: Pair, b: Pair) -> result: unit pure {\n  let r = &a;\n  set r = &b;\n  let s = " ++ borrow ++
  ";\n  let e = s^;\n  return unit;\n}\n")

private def param (borrow : String) := bundle (pair ++
  "fn main(r: &Pair) -> result: u64 reads(r.left) {\n  let s = " ++ borrow ++ ";\n  let e = s^;\n  return e;\n}\n")

private def passed (borrow : String) := bundle (pair ++
  "fn see(p: &u64) -> result: u64 reads(p) {\n  return p^;\n}\n\nfn main(a: Pair) -> result: unit pure {\n  let r = &a;\n" ++
  "  let e = see(p: " ++ borrow ++ ");\n  return unit;\n}\n")

private def judged (p : SourceProgram) :=
  (functionChecks (R p) p, (project (inputs p none 64) p).referencesFit)

#guard [once "&r^.left" "s^", once "&r^" "s^.left", again "&r^.left", param "&r^.left", passed "&r^.left"].all
  fun p => judged p == (true,true)
#guard [once "&r.left" "s^", once "&r" "s^.left", again "&r.left", param "&r.left", passed "&r.left"].all
  fun p => judged p == (false,false)

end ProgramBorrows
