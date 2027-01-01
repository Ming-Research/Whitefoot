import Cases

namespace Conformance.ManifestTests

private def exampleLine (expect : String) :=
  r#"{"id":"sample","rules":["GRAM-4"],"status":"runnable","expect":"# ++ expect ++ "}"

private def first := r#"{"rule":"GRAM-4","source_ordinal":0,"byte_start":3,"byte_end":4,"expected":["=","::"]}"#
private def second := r#"{"rule":"GRAM-4","source_ordinal":1,"byte_start":0,"byte_end":0}"#
private def ordered (ds : List String) :=
  r#"{"kind":"reject","diagnostics":["# ++ String.intercalate "," ds ++ "]}"

#eval show IO Unit from do
  let mut missed := []
  for bad in [ordered [], ordered [second, first], ordered [r#"{"rule":"GRAM-4"}"#],
      ordered [first.replace "::" "="], ordered [second.replace "GRAM-4" "GRAM-1"],
      r#"{"kind":"reject","rule":"GRAM-4","span":{"start":2,"end":1}}"#,
      r#"{"kind":"accept","diagnostics":[]}"#, r#"{"kind":"reject","rule":"GRAM-4","diagnostics":[]}"#] do
    if let .ok _ ← parseLine (exampleLine bad) then missed := bad :: missed
  unless missed.isEmpty do throw (IO.userError s!"accepted malformed expectations {missed}")

end Conformance.ManifestTests
