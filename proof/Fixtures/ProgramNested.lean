import Fixtures.ProgramCorrespondenceDefs

/-!
# Runs of calls inside a parallel loop body and after a library call

A run that ends the body of a launched loop goes on at the loop's update. A
call that is a member of a run ends with its return, so its result has no
destination. A binding made by a library function has the declared type.
-/

namespace ProgramNested
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

private def calls (rest : String) := bundle (
  "fn spin() -> result: unit pure {\n  return unit;\n}\n\nfn put(s: &u64, v: u64) -> result: unit writes(s) {\n  set s^ = v;\n  return unit;\n}\n\n" ++
  "fn see(p: &u64) -> result: u64 reads(p) {\n  return p^;\n}\n\n" ++ rest)
private def mainOf (body : String) := calls ("fn main() -> result: unit pure {\n" ++ body ++ "  return unit;\n}\n")
private def filled := "  let a = array_filled::<u64, 2>(value: 0_u64);\n"
private def loop (body : String) := "  for (i in 0_u64..2_u64) {\n" ++ body ++ "  }\n"

private def spins := mainOf (loop "    spin();\n    spin();\n")
private def writes := mainOf (filled ++ loop "    spin();\n    put(s: &a[i], v: i);\n")
private def throughParam := calls ("fn work(a: &Array<u64, 2>) -> result: unit writes(a) {\n" ++
  loop "    spin();\n    put(s: &a^[i], v: i);\n" ++ "  return unit;\n}\n\nfn main() -> result: unit pure {\n" ++ filled ++
  "  work(a: &a);\n  return unit;\n}\n")
private def afterFilled := mainOf (filled ++ "  spin();\n  spin();\n")
private def discarded := mainOf "  let x = 1_u64;\n  let e = see(p: &x);\n  see(p: &x);\n"

private def shape (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  (sample p, r.code.sites.map fun s => (s.first,s.count,s.form == .loop))

#guard [spins,writes,throughParam].map shape ==
  [((true,[]),[([0],1,true),([0,0,0],2,false)]),
   ((true,[]),[([1],1,true),([1,0,0],2,false)]),
   ((true,[]),[([0],1,true),([0,0,0],2,false)])]
#guard shape afterFilled == ((true,[]),[([0],3,false)])
#guard shape discarded == ((true,[]),[([1],2,false)])

end ProgramNested
