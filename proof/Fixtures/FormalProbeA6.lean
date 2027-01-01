import Fixtures.FormalProbeDefs

#eval show IO Unit from do
  let mut out := ""
  for f in ["small-take-back.ok", "small-take-back-ordinary.ok", "struct-equality-ordinary.ok", "struct-equality-frame.ok", "case-struct-keeps.ok",
      "case-small-invariant.ok", "results-in-order.ok", "direct-results.ok", "results-member.ok", "results-without-clauses.ok"] do
    let p := FormalProbe.plain (← IO.FS.readFile s!"Fixtures/FormalProbe/{f}.wf")
    out := out ++ s!"{f}: {Kernel.ReadProgram.Fixtures.refusedBy p}, unread {reprStr (Kernel.ReadProgram.Fixtures.unreadIn p)}\n"
  throw (IO.userError out)
