/-!
# Reading the specification's rule blocks

The rule IDs and rule blocks of a specification text, as `lake exe coverage`
reads them to check sentence coverage and `lake exe runs` reads them to
check the module fixtures' rule order against the specification.
-/

def ofChars (cs : List Char) : String :=
  cs.foldl String.push ""

/-- Whether `cs` is a rule ID: capitals and digits, a hyphen, then a digit
followed by letters, digits and dots, as in `OP-2` or `ENT-4.OT`. -/
def validId (cs : List Char) : Bool :=
  match cs.span (· != '-') with
  | (c :: pre, '-' :: d :: post) =>
    c.isUpper && pre.all (fun x => x.isUpper || x.isDigit) &&
      d.isDigit && post.all (fun x => x.isAlphanum || x == '.')
  | _ => false

/-- The rule ID a line opens, `OP-2` for a line starting `[OP-2]`. -/
def ruleIdOf (line : String) : Option String :=
  match line.toList with
  | '[' :: rest =>
    let body := rest.takeWhile (· != ']')
    if (rest.drop body.length).head? == some ']' && validId body then
      some (ofChars body)
    else
      none
  | _ => none

/-- A Markdown heading: one to six `#` and a space. -/
def isHeading (line : String) : Bool :=
  let cs := line.toList
  let marks := cs.takeWhile (· == '#')
  0 < marks.length && marks.length ≤ 6 && (cs.drop marks.length).head? == some ' '

def isBlank (line : String) : Bool :=
  line.toList.all Char.isWhitespace

/-- One rule's text: its ID and its lines other than blank and code-fence lines. -/
structure RuleText where
  id : String
  lines : Array String

/-- The rules of the specification in order. A rule's text runs from the line
that opens it to the next rule or heading outside a code fence. -/
def parseSpec (text : String) : Array RuleText := Id.run do
  let mut out : Array RuleText := #[]
  let mut cur : Option RuleText := none
  let mut inFence := false
  for line in text.splitOn "\n" do
    if line.startsWith "```" then
      inFence := !inFence
    else if !inFence && (ruleIdOf line).isSome then
      if let some r := cur then
        out := out.push r
      cur := some { id := (ruleIdOf line).getD "", lines := #[line] }
    else if !inFence && isHeading line then
      if let some r := cur then
        out := out.push r
      cur := none
    else if !isBlank line then
      if let some r := cur then
        cur := some { r with lines := r.lines.push line }
  if let some r := cur then
    out := out.push r
  return out
