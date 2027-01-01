import Fixtures.CaseSources

namespace Kernel.CaseSources

#eval show IO Unit from do
  let root : System.FilePath := "../tests/conformance/cases"
  let file := "form8-neg-ill-formed-utf8-in-a-doc.wf"
  let (main, src) ← read (root / file)
  let [(f, .source, bs)] := src.records | throw (IO.userError "missing source record")
  unless main == .bundle [f] && name f == file && src.host.files == [f] &&
      bs == bytesOf "fn ill_formed() -> result: u8 pure {\n  doc \"a" ++ [195] ++
        bytesOf "z\";\n  return 1_u8;\n}\n" do
    throw (IO.userError "source bytes or bundle identity changed")
  let input ← read (root / "diag1-neg-graph-row-errors")
  let p := program input ⟨{}, []⟩
  let [(([], "modules.wfg"), .graph, _)] := p.records | throw (IO.userError "missing graph record")
  unless p.main == .graph [] && (graphs p).toOption.isNone do
    throw (IO.userError "malformed graph lost")

end Kernel.CaseSources
