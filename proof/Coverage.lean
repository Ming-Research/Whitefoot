/-!
`lake exe coverage`, run from this directory, checks two models' sentence
coverage, in two passes.

The first pass is the model of the active specification: every line of every
covered rule of `spec/kernel-spec.md` and `spec/kernel-appendix.md`, read as
one text, is marked as formalized by a
`-- spec <ID> <hash>` comment in a source file under `WhitefootProof/`, or
listed in `coverage.txt` as outside the model, every mark and listing names a
line the specification still has, and `WhitefootProof.lean` imports every
source file there. `coverage.txt` gives the list's format.

The second pass is the model of the redesigned specification in `spec/next/`
(`kernel-spec.md` and `kernel-appendix.md`), whose list is
`Whitefoot/coverage.txt` and whose marks are in the source files under
`Whitefoot/`. Every block, each rule, the data rows of the construct table
and of the operation table, and the lines under a heading before its first
rule (`leadBlocks`), has exactly one `rule`, `skip` or `pending` entry, so
what remains to model shows in the list; every line of a `rule` block is
marked or listed outside. `Whitefoot.lean` imports every source file
under `Whitefoot/`, and `Fixtures.lean` every one under `Fixtures/`.
`Whitefoot/coverage.txt` gives that list's format.

`lake exe coverage --show <ID>` prints each line of a rule of the active
specification with its hash and disposition, and `--show <ID> --next` each
line of a block of the draft.
-/

/-- The 64-bit FNV-1a hash of a line's UTF-8 bytes. It detects a changed line;
nothing relies on it resisting a deliberate collision. -/
def lineHash (line : String) : UInt64 :=
  line.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

def ofChars (cs : List Char) : String :=
  cs.foldl String.push ""

/-- The hash as 16 lowercase hexadecimal digits. -/
def hex16 (h : UInt64) : String :=
  let digits := Nat.toDigits 16 h.toNat
  digits.foldl String.push ("".pushn '0' (16 - digits.length))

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

def words (line : String) : List String :=
  (line.splitOn " ").filter (· != "")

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

/-- An entry of `coverage.txt` or a mark in a model source file. -/
inductive Entry where
  /-- `family P`: every rule `P-…` is named by a `rule` or `skip` entry. -/
  | family (prefix_ : String)
  /-- `rule ID`: every line of the rule is marked or listed outside. -/
  | rule (id : String)
  /-- `skip ID reason`: a rule of a covered family left outside as a whole. -/
  | skip (id : String)
  /-- `outside ID HASH reason`: one line of a covered rule left outside. -/
  | outside (id hash : String)
  /-- `-- spec ID HASH` in a model source file: the line is formalized there. -/
  | mark (id hash : String)
  /-- `pending ID Lk`: a block of the draft not modeled yet, which part `Lk`
  of the model owns. -/
  | pending (id part : String)

/-- The entries of a coverage list, with a problem for each line that is none. -/
def parseList (file text : String) : Array (String × Entry) × Array String := Id.run do
  let mut entries := #[]
  let mut problems := #[]
  let mut number := 0
  for line in text.splitOn "\n" do
    number := number + 1
    let place := s!"{file}:{number}"
    match words line with
    | [] => pure ()
    | ["family", p] => entries := entries.push (place, .family p)
    | ["rule", id] => entries := entries.push (place, .rule id)
    | "skip" :: id :: _ :: _ => entries := entries.push (place, .skip id)
    | "outside" :: id :: hash :: _ :: _ => entries := entries.push (place, .outside id hash)
    | ["pending", id, part] => entries := entries.push (place, .pending id part)
    | w :: _ =>
      if !w.startsWith "#" then
        problems := problems.push s!"{place}: not an entry: {line}"
  return (entries, problems)

/-- The `-- spec ID HASH` marks of one model source file. -/
def parseMarks (file : String) (text : String) : Array (String × Entry) := Id.run do
  let mut marks := #[]
  let mut number := 0
  for line in text.splitOn "\n" do
    number := number + 1
    match words line with
    | ["--", "spec", id, hash] => marks := marks.push (s!"{file}:{number}", .mark id hash)
    | _ => pure ()
  return marks

/-- The module a source file under `WhitefootProof/` defines:
`WhitefootProof.Integers` for `WhitefootProof/Integers.lean`. -/
def moduleOf (file : System.FilePath) : String :=
  let cs := file.toString.toList
  ofChars ((cs.take (cs.length - ".lean".length)).map fun c => if c == '/' then '.' else c)

/-- A problem for each source file under a library's directory that its root,
named `rootFile`, does not import, with `why` saying what that costs. -/
def unimported (rootFile root : String) (files : Array System.FilePath) (why : String) :
    Array String :=
  let imports := (root.splitOn "\n").filterMap fun line =>
    match words line with
    | ["import", m] => some m
    | _ => none
  files.filterMap fun file =>
    if file.extension == some "lean" && !imports.contains (moduleOf file) then
      some s!"{file} is not imported by {rootFile}, {why}"
    else
      none

/-- Why a model's root imports every file of its library: Lake builds only
what the root imports and the axiom check reads only what it builds, so such
a file's proofs would go unchecked while its marks claimed lines. -/
def modelUnimported : String :=
  "so it is not built, its proofs are not checked and its marks count for nothing"

/-- Why `Fixtures.lean` imports every file under `Fixtures/`: the library
builds every one of them (`globs` in `lakefile.lean`), and its root names each
script whose `#guard`s that build runs, so that the list of scripts is read in
one place. -/
def fixtureUnimported : String :=
  "which names every script whose guards the build of MachineFixtures runs"

def shorten (line : String) : String :=
  let cs := line.toList
  if cs.length ≤ 100 then line else ofChars (cs.take 100) ++ "…"

/-- Every coverage problem, each a line of explanation. -/
def check (rules : Array RuleText) (entries : Array (String × Entry)) : Array String := Id.run do
  let mut problems := #[]
  let known := rules.map (·.id)
  let covered := entries.filterMap fun
    | (_, .rule id) => some id
    | _ => none
  let named := entries.filterMap fun
    | (_, .rule id) => some id
    | (_, .skip id) => some id
    | _ => none
  for (place, entry) in entries do
    match entry with
    | .family p =>
      for id in known do
        if id.startsWith (p ++ "-") && !named.contains id then
          problems := problems.push
            s!"{place}: {id} is in family {p} but has no `rule` or `skip` entry"
    | .rule id | .skip id =>
      if !known.contains id then
        problems := problems.push s!"{place}: the specification has no rule {id}"
    | .pending _ _ =>
      problems := problems.push s!"{place}: `pending` belongs to the list of the draft's model"
    | .outside id hash | .mark id hash =>
      match rules.find? (·.id == id) with
      | none => problems := problems.push s!"{place}: the specification has no rule {id}"
      | some r =>
        if !covered.contains id then
          problems := problems.push s!"{place}: {id} has no `rule {id}` entry in coverage.txt"
        else if !r.lines.any (fun l => hex16 (lineHash l) == hash) then
          problems := problems.push
            (s!"{place}: {id} has no line with hash {hash}; the line changed or was " ++
              "removed, so revisit what this entry claims and give the current line's hash")
  for r in rules do
    if covered.contains r.id then
      for l in r.lines do
        let hash := hex16 (lineHash l)
        let claimed := entries.any fun
          | (_, .outside id h) => id == r.id && h == hash
          | (_, .mark id h) => id == r.id && h == hash
          | _ => false
        if !claimed then
          problems := problems.push
            (s!"{r.id} {hash} is neither marked nor listed outside: {shorten l}\n" ++
              s!"  mark the definition that formalizes it with `-- spec {r.id} {hash}`, " ++
              s!"or list it in coverage.txt as `outside {r.id} {hash} <reason>`")
  return problems

/-- Each line of one rule with its hash and the entries that claim it. -/
def showRule (rules : Array RuleText) (entries : Array (String × Entry)) (id : String) :
    Array String := Id.run do
  match rules.find? (·.id == id) with
  | none => return #[s!"the specification has no rule {id}"]
  | some r =>
    let mut out := #[]
    for l in r.lines do
      let hash := hex16 (lineHash l)
      let claims := entries.filterMap fun
        | (place, .outside i h) => if i == id && h == hash then some s!"outside at {place}" else none
        | (place, .mark i h) => if i == id && h == hash then some s!"modeled at {place}" else none
        | _ => none
      let disposition := if claims.isEmpty then "unclaimed" else ", ".intercalate claims.toList
      out := out.push s!"{hash}  {disposition}\n  {shorten l}"
    return out

/-- The block a table heading of the draft opens: the data rows of the
construct table and of the operation table. -/
def tableOfHeading (line : String) : Option String :=
  match line with
  | "### Construct table" => some "TABLE.construct"
  | "### Operation table" => some "TABLE.operation"
  | _ => none

/-- The part of the model that a table block belongs to while it is pending:
the grammar's part for the construct table, the operations' part for the
operation table. -/
def tablePart (id : String) : Option String :=
  match id with
  | "TABLE.construct" => some "L2"
  | "TABLE.operation" => some "L5"
  | _ => none

/-- The draft with the first table under each table heading taken out, its
lines left blank, and that table's data rows as a block of their own. The
header row and the separator row state no rule and count in no block, and a
data row counts in its table's block and in no rule's. -/
def tableBlocks (text : String) : String × Array RuleText := Id.run do
  let mut out : Array String := #[]
  let mut blocks : Array RuleText := #[]
  let mut current : Option String := none
  let mut rows : Array String := #[]
  let mut seen : Nat := 0
  let mut done := false
  for line in text.splitOn "\n" do
    if isHeading line then
      if let some id := current then
        blocks := blocks.push { id, lines := rows }
      current := tableOfHeading line
      rows := #[]
      seen := 0
      done := false
      out := out.push line
    else if current.isSome && !done && line.startsWith "|" then
      seen := seen + 1
      if seen > 2 then
        rows := rows.push line
      out := out.push ""
    else
      if seen > 0 then
        done := true
      out := out.push line
  if let some id := current then
    blocks := blocks.push { id, lines := rows }
  return ("\n".intercalate out.toList, blocks)

/-- The slug of a heading: its text in lowercase, each run of characters
other than letters and digits one hyphen, with none at either end, as in
`b-host-module-interfaces` for `## B. Host module interfaces`. -/
def headingSlug (line : String) : String :=
  let cs := (line.toList.dropWhile (· == '#')).map fun c => if c.isAlphanum then c.toLower else '-'
  let reversed := cs.foldl (fun acc c =>
    if c == '-' && (acc.isEmpty || acc.head? == some '-') then acc else c :: acc) []
  ofChars (reversed.dropWhile (· == '-')).reverse

/-- Whether a line is the sentence that opens a chapter or an appendix by
saying what it owns, which states no behavior of its own. -/
def isOwnershipSentence (line : String) : Bool :=
  line.startsWith "This chapter owns" || line.startsWith "This appendix owns"

/-- The lead blocks of a text: under each heading, the lines before its first
rule or the next heading, as the block `LEAD.<slug of the heading>`, when
there are any. A line under a heading that no rule opens would otherwise be
in no block, so nothing would ask that the model state it. The first line
under a heading that says what its chapter or appendix owns is left out, and
so are a table's header row and separator row, which count in no block, as in
`tableBlocks`; lines inside a code fence count, as in `parseSpec`. -/
def leadBlocks (text : String) : Array RuleText := Id.run do
  let mut blocks : Array RuleText := #[]
  let mut current : Option String := none
  let mut rows : Array String := #[]
  let mut first := false
  let mut inFence := false
  for line in text.splitOn "\n" do
    if line.startsWith "```" then
      inFence := !inFence
    else if !inFence && (isHeading line || (ruleIdOf line).isSome) then
      if let some id := current then
        if !rows.isEmpty then
          blocks := blocks.push { id, lines := rows }
      current := if isHeading line then some s!"LEAD.{headingSlug line}" else none
      rows := #[]
      first := isHeading line
    else if current.isSome && !isBlank line then
      if first && isOwnershipSentence line then
        pure ()
      else if line.startsWith "| ---" then
        if rows.back?.any (·.startsWith "|") then
          rows := rows.pop
      else
        rows := rows.push line
      first := false
  if let some id := current then
    if !rows.isEmpty then
      blocks := blocks.push { id, lines := rows }
  return blocks

/-- Whether a part names one of the model's fourteen parts, `L1` to `L14`. -/
def validPart (part : String) : Bool :=
  (List.range 14).any fun k => part == s!"L{k + 1}"

/-- The entry to add for a block that has none. -/
def suggestion (id : String) : String :=
  match tablePart id with
  | some part => s!"pending {id} {part}"
  | none => s!"pending {id} L<k>, k being the part of SKELETON.md's table that models it,"

/-- Every coverage problem of the draft's model, each a line of explanation. -/
def checkNext (blocks : Array RuleText) (entries : Array (String × Entry)) : Array String := Id.run do
  let mut problems := #[]
  let known := blocks.map (·.id)
  let covered := entries.filterMap fun
    | (_, .rule id) => some id
    | _ => none
  for (place, entry) in entries do
    match entry with
    | .family p =>
      problems := problems.push
        s!"{place}: `family {p}` is not used here: every block has an entry of its own"
    | .rule id | .skip id =>
      if !known.contains id then
        problems := problems.push s!"{place}: the draft has no block {id}"
    | .pending id part =>
      if !known.contains id then
        problems := problems.push s!"{place}: the draft has no block {id}"
      if !validPart part then
        problems := problems.push s!"{place}: {part} is not a part of the model, L1 to L14"
    | .outside id hash | .mark id hash =>
      match blocks.find? (·.id == id) with
      | none => problems := problems.push s!"{place}: the draft has no block {id}"
      | some r =>
        if !covered.contains id then
          problems := problems.push s!"{place}: {id} has no `rule {id}` entry in Whitefoot/coverage.txt"
        else if !r.lines.any (fun l => hex16 (lineHash l) == hash) then
          problems := problems.push
            (s!"{place}: {id} has no line with hash {hash}; the line changed or was " ++
              "removed, so revisit what this entry claims and give the current line's hash")
  let mut repeated : Array String := #[]
  for b in blocks do
    let same := blocks.filter (·.id == b.id)
    if same.size > 1 && !repeated.contains b.id then
      repeated := repeated.push b.id
      problems := problems.push
        (s!"the draft has {same.size} blocks {b.id}; give the headings or rules distinct names " ++
          "so that each block has one entry")
    let named := entries.filter fun
      | (_, .rule id) => id == b.id
      | (_, .skip id) => id == b.id
      | (_, .pending id _) => id == b.id
      | _ => false
    if named.isEmpty then
      problems := problems.push
        s!"{b.id} has no entry: add `{suggestion b.id}` to Whitefoot/coverage.txt"
    else if named.size > 1 then
      problems := problems.push
        (s!"{b.id} has {named.size} entries, at " ++ ", ".intercalate (named.map (·.1)).toList ++
          "; a block has exactly one `rule`, `skip` or `pending` entry")
    if covered.contains b.id then
      for l in b.lines do
        let hash := hex16 (lineHash l)
        let claimed := entries.any fun
          | (_, .outside id h) => id == b.id && h == hash
          | (_, .mark id h) => id == b.id && h == hash
          | _ => false
        if !claimed then
          problems := problems.push
            (s!"{b.id} {hash} is neither marked nor listed outside: {shorten l}\n" ++
              s!"  mark the definition that formalizes it with `-- spec {b.id} {hash}`, " ++
              s!"or list it in Whitefoot/coverage.txt as `outside {b.id} {hash} <reason>`")
  return problems

/-- The marks of every source file under a directory. -/
def marksUnder (dir : System.FilePath) : IO (Array (String × Entry) × Array System.FilePath) := do
  let files ← System.FilePath.walkDir dir
  let mut marks := #[]
  for file in files do
    if file.extension == some "lean" then
      marks := marks ++ parseMarks file.toString (← IO.FS.readFile file)
  return (marks, files)

def main (args : List String) : IO UInt32 := do
  -- The specification is the core followed by its appendix, read as one text.
  let spec := (← IO.FS.readFile "../spec/kernel-spec.md") ++
    (← IO.FS.readFile "../spec/kernel-appendix.md")
  let rules := parseSpec spec
  let (listed, listProblems) := parseList "coverage.txt" (← IO.FS.readFile "coverage.txt")
  let (marks, files) ← marksUnder "WhitefootProof"
  let entries := listed ++ marks
  let (draft, tables) := tableBlocks (← IO.FS.readFile "../spec/next/kernel-spec.md")
  let appendix ← IO.FS.readFile "../spec/next/kernel-appendix.md"
  let blocks := parseSpec draft ++ parseSpec appendix ++ tables ++ leadBlocks draft ++
    leadBlocks appendix
  let (nextListed, nextListProblems) :=
    parseList "Whitefoot/coverage.txt" (← IO.FS.readFile "Whitefoot/coverage.txt")
  let (nextMarks, nextFiles) ← marksUnder "Whitefoot"
  let nextEntries := nextListed ++ nextMarks
  match args with
  | ["--show", id] =>
    for line in showRule rules entries id do
      IO.println line
    return 0
  | ["--show", id, "--next"] =>
    for line in showRule blocks nextEntries id do
      IO.println line
    return 0
  | [] =>
    let fixtureFiles ← System.FilePath.walkDir "Fixtures"
    let problems := listProblems ++
      unimported "WhitefootProof.lean" (← IO.FS.readFile "WhitefootProof.lean") files
        modelUnimported ++
      check rules entries ++ nextListProblems ++
      unimported "Whitefoot.lean" (← IO.FS.readFile "Whitefoot.lean") nextFiles modelUnimported ++
      unimported "Fixtures.lean" (← IO.FS.readFile "Fixtures.lean") fixtureFiles
        fixtureUnimported ++
      checkNext blocks nextEntries
    if problems.isEmpty then
      for (name, es) in [("the active specification", entries), ("the draft", nextEntries)] do
        let covered := es.filter fun
          | (_, .rule _) => true
          | _ => false
        let pending := es.filter fun
          | (_, .pending _ _) => true
          | _ => false
        let markList := es.filterMap fun
          | (_, .mark id h) => some (id, h)
          | _ => none
        let marked := markList.foldl (fun seen m => if seen.contains m then seen else seen.push m)
          (#[] : Array (String × String))
        let outside := es.filter fun
          | (_, .outside _ _) => true
          | _ => false
        IO.println (s!"coverage of {name}: {covered.size} blocks covered, {pending.size} pending, " ++
          s!"{marked.size} lines marked as modeled by {markList.size} marks, {outside.size} listed outside")
      return 0
    else
      for p in problems do
        IO.eprintln p
      IO.eprintln s!"coverage: {problems.size} problems"
      return 1
  | _ =>
    IO.eprintln "usage: lake exe coverage [--show ID [--next]]"
    return 2
