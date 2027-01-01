import Cases

namespace Conformance.ArrangementTests

private def read (arrange : String) : IO (Except String Case) :=
  parseLine ("{\"id\":\"sample\",\"rules\":[],\"expect\":{\"kind\":\"run\",\"exit\":0},\"arrange\":" ++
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

end Conformance.ArrangementTests
