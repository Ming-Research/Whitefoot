import Whitefoot.StuckOwners

/-!
# Every stuck reason has an owner

The reasons are read out of the source text of the files that give them, so
a reason added there without an entry in `stopTable` fails here. A reason is
the string literal after `.stuck`, `.outside`, `.error` or `.unresolved`
(a callee's, which the row then stops with), or the value of a `String`
definition; of an interpolated one, the text with its names
replaced by `x`.
-/

namespace Kernel.StuckOwnersTest

/-- The definition of a name in a source text, up to the blank line after it. -/
def definition (text name : String) : String :=
  match text.splitOn s!"\ndef {name} " with
  | _ :: after :: _ => (after.splitOn "\n\n").headD ""
  | _ => ""

/-- The files whose steps give reasons: the interpreter, the rows and what
they call. -/
def sources : List String :=
  -- Of the map rows, those the construct table calls.
  ["readKeyBytes", "readKeySet", "mapEntries"].map (definition (include_str "../Whitefoot/Prelude/MapRows.lean")) ++
  [include_str "../Whitefoot/Interpreter.lean", include_str "../Whitefoot/Step.lean",
   include_str "../Whitefoot/Objects.lean", include_str "../Whitefoot/Rows.lean",
   include_str "../Whitefoot/Forward.lean", include_str "../Whitefoot/SourceSites.lean",
   include_str "../Whitefoot/MemberRows.lean", include_str "../Whitefoot/OpTable.lean",
   include_str "../Whitefoot/ArrayRows.lean"]

/-- The literal a text begins with, after white space and parentheses: its
characters, each interpolated part replaced by `x`. -/
def literal? (text : List Char) : Option String :=
  let text := text.dropWhile fun c => c.isWhitespace || c == '('
  let go (interpolated : Bool) (cs : List Char) : String := Id.run do
    let mut out := ""
    let mut depth := 0
    for c in cs do
      if depth > 0 then
        if c == '}' then depth := depth - 1
      else if c == '"' then return out
      else if interpolated && c == '{' then
        depth := 1
        out := out.push 'x'
      else out := out.push c
    return out
  match text with
  | '"' :: cs => some (go false cs)
  | 's' :: '!' :: '"' :: cs => some (go true cs)
  | _ => none

/-- The reasons a source text gives. -/
def reasonsOf (text : String) : List String :=
  [".stuck", ".outside", ".error", ".unresolved", "String :="].flatMap fun mark =>
    ((text.splitOn mark).drop 1).filterMap fun rest => literal? (rest.toList.take 300)

def reasons : List String := (sources.flatMap reasonsOf).eraseDups

def unowned (whys : List String) : List String := whys.filter fun why => (stuckOwner why).isNone

-- Every reason in those files has an owner.
#guard unowned reasons == ([] : List String)

-- The scan reads literals, definitions and interpolated texts.
#guard reasons.contains whyReturnRef
#guard reasons.contains "a second end of life of an object"
#guard reasons.contains "no row of x takes these operands"
#guard reasons.contains (domainFailureText "x")
#guard reasons.contains "a call with no callee"

-- A reason with no entry is reported, in each form.
#guard unowned (reasonsOf "| none => .outside \"a step of no kind\"") == ["a step of no kind"]
#guard unowned (reasonsOf "def whyNew : String :=\n  \"a new reason\"") == ["a new reason"]
#guard unowned (reasonsOf "| none => .unresolved \"a callee of no kind\"") == ["a callee of no kind"]

/-- The text of a table entry, its name replaced by `x`. -/
def textOf : ReasonText → String
  | .exact t => t
  | .around b a => b ++ "x" ++ a

-- Every entry of the table is a reason those files give, and none is listed
-- for two parts.
#guard ((stopTable.flatMap (·.2)).map textOf).filter (fun t => !reasons.contains t) == ([] : List String)
#guard (stopTable.flatMap (·.2)).eraseDups.length == (stopTable.flatMap (·.2)).length

-- The name of a domain failure is its operation's, whatever it is.
#guard stuckOwner (domainFailureText "/") == some .operations
#guard stuckOwner "no function main" == some .form
#guard stuckOwner "a site in no function of the source" == some .contexts

-- A staged guard needs its caller, target and result binding, and
-- may only retry after the temporary storage is gone.
#guard ["a guard call without a caller", "a guard call without a result binding",
    "a guard call without a target", "a guard retry before private cleanup"].all
  (stuckOwner · == some .contexts)

-- Calls without a continuation and missing supplied definitions.
#guard ["a function call outside a call position",
    whyUnlinked, "the name LIMIT is not in scope",
    "an atomic statement that may write a settled state beside its target"].all (stuckOwner · == some .unmodeled)
-- Two objects that may change more than once are SHARE-2's to refuse.
#guard stuckOwner "an atomic statement naming two objects that may change more than once" == some .contexts

end Kernel.StuckOwnersTest
