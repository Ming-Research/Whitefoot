import Cases

namespace Conformance.ArrangementTests

private def read (arrange : String) : IO (Except String Case) :=
  parseLine ("{\"id\":\"sample\",\"status\":\"runnable\",\"rules\":[],\"expect\":{\"kind\":\"run\",\"exit\":0},\"arrange\":" ++
    arrange ++ "}")

#eval show IO Unit from do
  let .ok _ ← read "{}" | throw <| IO.userError "empty arrangement refused"
  let mut accepted := []
  for bad in [r#"{"argv":[]}"#, r#"{"argv":["F0"]}"#, r#"{"stdin":"a"}"#,
      r#"{"argv":[{"initial":"61","extra":true}]}"#,
      r#"{"files":[{"path":"61","directory":true,"bytes":""}]}"#,
      r#"{"redirect":{"stdin":"sink"}}"#] do
    if let .ok _ ← read bad then accepted := bad :: accepted
  unless accepted.isEmpty do
    throw <| IO.userError s!"ignored invalid invocation inputs {accepted}"

#eval show IO Unit from do
  let .ok empty ← read "{}" | throw <| IO.userError "missing defaults"
  unless empty.arrange == some {} && (empty.arrange.getD {}).arguments [47] [99] == [[99]] do
    throw <| IO.userError "default argument vector"
  let input := r#"{"argv":["ff",{"initial":"61"}],"stdin":"00ff","files":["# ++
    r#"{"path":"61","directory":true},{"path":"62","link":"61"},"# ++
    r#"{"path":"63","bytes":{"initial":"ff"}}],"redirect":{"stdout":"x","stderr":"x"}}"#
  let .ok c ← read input | throw <| IO.userError "arranged invocation refused"
  let some a := c.arrange | throw <| IO.userError "lost arrangement"
  unless a.arguments [47,100] [99] == [[255], [47,100,47,97]] &&
      a.stdin == some [0,255] && a.stdout == some "x" && a.stderr == a.stdout &&
      a.files == [([97], .directory), ([98], .link [97]), ([99], .file (.initial [255]))] do
    throw <| IO.userError "invocation bytes, fixture order or common sink changed"

end Conformance.ArrangementTests
