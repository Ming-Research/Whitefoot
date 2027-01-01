import Cases

namespace Conformance.ManifestTests

private def exampleLine (expect : String) :=
  r#"{"id":"sample","rules":["GRAM-4"],"status":"runnable","expect":"# ++ expect ++ "}"

private def earlier := r#"{"rule":"GRAM-4","source_ordinal":0,"byte_start":3,"byte_end":4,"expected":["=","::"]}"#
private def later := r#"{"rule":"GRAM-4","source_ordinal":1,"byte_start":0,"byte_end":0}"#
private def ordered (ds : List String) :=
  r#"{"kind":"reject","diagnostics":["# ++ String.intercalate "," ds ++ "]}"

#eval show IO Unit from do
  let mut missed := []
  for bad in [ordered [], ordered [later, earlier], ordered [r#"{"rule":"GRAM-4"}"#],
      ordered [earlier.replace "::" "="], ordered [later.replace "GRAM-4" "GRAM-1"],
      r#"{"kind":"reject","rule":"GRAM-4","span":{"start":2,"end":1}}"#,
      r#"{"kind":"accept","diagnostics":[]}"#, r#"{"kind":"reject","rule":"GRAM-4","diagnostics":[]}"#] do
    if let .ok _ ← parseLine (exampleLine bad) then missed := bad :: missed
  unless missed.isEmpty do throw (IO.userError s!"accepted malformed expectations {missed}")

#eval show IO Unit from do
  let a : Diagnostic := ⟨"GRAM-4", 0, 3, 4, some ["=", "::"]⟩
  let b : Diagnostic := ⟨"GRAM-4", 1, 0, 0, none⟩
  for (raw, wanted) in [(ordered [earlier], Rejection.ordered [a]),
      (ordered [earlier, later], .ordered [a,b]),
      (r#"{"kind":"reject","rule":"GRAM-4","span":{"start":0,"end":0}}"#, .single "GRAM-4" (some (0,0))),
      (r#"{"kind":"reject","rule":"GRAM-4"}"#, .single "GRAM-4" none)] do
    let c ← IO.ofExcept (← parseLine (exampleLine raw))
    unless c.rejection == some wanted do throw (IO.userError s!"lost diagnostic {raw}")

private def audit (xs ys : List String) :=
  match checkIds xs ys "source" with
  | .ok _ => "complete"
  | .error e => e

#guard audit ["a","b"] ["b","a"] == "complete"
#guard audit ["a","a"] ["a"] == "duplicate case a"
#guard audit ["a"] ["a","a"] == "duplicate source a"
#guard audit ["a","b"] ["a"] == "missing source b"
#guard audit ["a"] ["a","b"] == "unexpected source b"

end Conformance.ManifestTests
