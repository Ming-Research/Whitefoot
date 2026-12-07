import Whitefoot.Modules.Graph

/-!
# A provisional reader of graph records and directory trees

`lake exe runs` judges graph formation on every conformance case with a
`modules.wfg` and on the standard library (`Runs.lean`). This reader gives it
each graph record as `graph_file` derives it [GRAM-2] and the directory tree
the host gives. It is provisional: part L2's derivation of `graph_file`
(#490) replaces it, and that work deletes this file. It reads a graph
record's tokens and its three item forms in their order; a record it cannot
read is reported as unreadable, which a case whose expected rejection is a
lexical, grammar or canonical one is. The conformance cases hold no symbolic
link, so the tree it reads has none.
-/

namespace Kernel.Modules.Reader

open Kernel.Modules

/-- The directory the standard library's records are read under. -/
def stdDir : DirId := ["<std>"]

/-- A token of a graph record. -/
inductive GTok where
  | ident (s : String)
  | str (s : String)
  | sym (s : String)
  deriving Repr, BEq, Inhabited

/-- A token and its byte span. -/
abbrev Spanned := GTok × Nat × Nat

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

def lexLoop : Nat → List Char → Nat → List Spanned → Except String (List Spanned)
  | _, [], _, acc => .ok acc.reverse
  | 0, _ :: _, _, _ => .error "the lexer ran past its bound"
  | fuel + 1, c :: cs, pos, acc =>
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then lexLoop fuel cs (pos + 1) acc
    else if c == '"' then
      let body := cs.takeWhile (· != '"')
      if body.length == cs.length then .error s!"an unterminated string at byte {pos}"
      else
        let n := body.length + 2
        lexLoop fuel (cs.drop (body.length + 1)) (pos + n) ((.str (String.ofList body), pos, pos + n) :: acc)
    else if isIdStart c then
      let more := cs.takeWhile isIdChar
      let n := more.length + 1
      lexLoop fuel (cs.drop more.length) (pos + n) ((.ident (String.ofList (c :: more)), pos, pos + n) :: acc)
    else if c == ':' && cs.head? == some ':' then
      lexLoop fuel cs.tail (pos + 2) ((.sym "::", pos, pos + 2) :: acc)
    else if "[],;={}:".toList.contains c then
      lexLoop fuel cs (pos + 1) ((.sym (String.ofList [c]), pos, pos + 1) :: acc)
    else .error s!"an unexpected character at byte {pos}"

def lexGraph (src : String) : Except String (List Spanned) :=
  lexLoop (src.length + 1) src.toList 0 []

/-- The `::` IDENT pairs after a path's first component. -/
def pathRest (acc : List String) (stop : Nat) : List Spanned → List String × Nat × List Spanned
  | (.sym "::", _, _) :: (.ident s, _, e) :: rest => pathRest (acc ++ [s]) e rest
  | ts => (acc, stop, ts)

/-- `module_path := ("pkg" | "std" | IDENT) ("::" IDENT)*`. -/
def parsePath (file : FileId) : List Spanned → Except String (Path × Site × List Spanned)
  | (.ident s, b, e) :: rest =>
    let root : Root := if s == "pkg" then .pkg else if s == "std" then .std else .ident s
    let (comps, stop, rest') := pathRest [] e rest
    .ok (⟨root, comps⟩, ⟨file, b, stop⟩, rest')
  | _ => .error "a module path was expected"

/-- The dependency list of a row after its `[`, through its `]`. -/
def parseDeps (file : FileId) : Nat → List Spanned → List (Path × Site) → Except String (List (Path × Site) × List Spanned)
  | 0, _, _ => .error "the dependency list ran past its bound"
  | _, (.sym "]", _, _) :: rest, acc => .ok (acc, rest)
  | fuel + 1, ts, acc => do
    let (q, s, rest) ← parsePath file ts
    match rest with
    | (.sym ",", _, _) :: rest' => parseDeps file fuel rest' (acc ++ [(q, s)])
    | (.sym "]", _, _) :: rest' => .ok (acc ++ [(q, s)], rest')
    | _ => .error "`,` or `]` was expected"

/-- `package_decl` after its `package`. -/
def parsePackage (file : FileId) (b : Nat) : List Spanned → Except String (Binding × List Spanned)
  | (.ident n, _, _) :: (.sym "=", _, _) :: (.str loc, _, _) :: (.sym ";", _, e) :: rest =>
    .ok ({ name := n, location := loc, site := ⟨file, b, e⟩ }, rest)
  | _ => .error "a malformed package binding"

/-- The end of an `entry_decl`: `;`, or `{ no_heap; }`. -/
def entryEnd : List Spanned → Except String (Bool × Nat × List Spanned)
  | (.sym ";", _, e) :: more => .ok (false, e, more)
  | (.sym "{", _, _) :: (.ident "no_heap", _, _) :: (.sym ";", _, _) :: (.sym "}", _, e) :: more =>
    .ok (true, e, more)
  | _ => .error "`;` or `{ no_heap; }` was expected"

/-- `entry_decl` after its `entry`. -/
def parseEntry (file : FileId) (b : Nat) : List Spanned → Except String (EntryDecl × List Spanned)
  | (.ident n, _, _) :: (.sym "=", _, _) :: rest => do
    let (q, _, rest') ← parsePath file rest
    let (noHeap, e, more) ← entryEnd rest'
    pure ({ name := n, path := q, noHeap, site := ⟨file, b, e⟩ }, more)
  | _ => .error "a malformed entry"

def rowOpen : List Spanned → Except String (List Spanned)
  | (.sym ":", _, _) :: (.sym "[", _, _) :: more => .ok more
  | _ => .error "`:` and `[` were expected after a registered path"

def rowClose : List Spanned → Except String (List Spanned)
  | (.sym ";", _, _) :: more => .ok more
  | _ => .error "`;` was expected after a row"

/-- `module_row`. -/
def parseRow (file : FileId) (ts : List Spanned) : Except String (Row × List Spanned) := do
  let (q, s, rest) ← parsePath file ts
  let more ← rowOpen rest
  let (deps, more') ← parseDeps file (more.length + 1) more []
  let more'' ← rowClose more'
  pure ({ path := q, deps, site := s }, more'')

/-- The items of a graph record in the order `graph_file` admits:
`package_decl* module_row+ entry_decl*`. -/
def parseItems (file : FileId) : Nat → Nat → List Spanned → GraphRecord → Except String GraphRecord
  | _, _, [], g => if g.rows.isEmpty then .error "a graph record with no row" else .ok g
  | 0, _, _ :: _, _ => .error "the reader ran past its bound"
  | fuel + 1, phase, ts@((.ident w, b, _) :: rest), g =>
    if w == "package" then
      if phase > 0 then .error "a package binding after a row"
      else
        match parsePackage file b rest with
        | .ok (x, more) => parseItems file fuel 0 more { g with bindings := g.bindings ++ [x] }
        | .error why => .error why
    else if w == "entry" then
      if g.rows.isEmpty then .error "an entry before any row"
      else
        match parseEntry file b rest with
        | .ok (x, more) => parseItems file fuel 2 more { g with entries := g.entries ++ [x] }
        | .error why => .error why
    else if phase > 1 then .error "a row after an entry"
    else
      (match parseRow file ts with
       | .ok (x, more) => parseItems file fuel 1 more { g with rows := g.rows ++ [x] }
       | .error why => .error why)
  | _, _, _, _ => .error "an item was expected"

/-- The graph record a `modules.wfg`'s bytes derive. -/
def parseGraph (file : FileId) (src : String) : Except String GraphRecord := do
  let ts ← lexGraph src
  parseItems file (ts.length + 1) 0 ts {}

/-- The components of a path below a root, which the path extends. -/
def below (root path : System.FilePath) : List String :=
  (path.components.drop root.components.length).filter (· != "")

/-- The directories and regular files under `root`, named below `pre`. -/
def readTree (root : System.FilePath) (pre : DirId) : IO Host := do
  let entries ← root.walkDir
  let mut dirs : List DirId := [pre]
  let mut files : List FileId := []
  for e in entries do
    let rel := below root e
    if ← e.isDir then
      dirs := dirs ++ [pre ++ rel]
    else
      files := files ++ [(pre ++ rel.dropLast, rel.getLast?.getD "")]
  return { dirs, files }

/-- The host path of a file read under `pre` from `root`. -/
def hostPath (root : System.FilePath) (pre : DirId) (f : FileId) : System.FilePath :=
  ((f.1.drop pre.length) ++ [f.2]).foldl (fun (acc : System.FilePath) (c : String) => acc / c) root

/-- Every graph record of a tree. -/
def readGraphs (root : System.FilePath) (pre : DirId) (h : Host) :
    IO (Except String (List (DirId × GraphRecord))) := do
  let mut graphs : List (DirId × GraphRecord) := []
  for f in h.files do
    if f.2 == "modules.wfg" then
      let src ← IO.FS.readFile (hostPath root pre f)
      match parseGraph f src with
      | .ok g => graphs := graphs ++ [(f.1, g)]
      | .error why => return .error s!"{hostPath root pre f}: {why}"
  return .ok graphs

/-- A case's module program as graph formation reads it: the case's tree
and the standard library's, their graph records, and no record content,
which graph formation does not read. -/
def readModuleProgram (caseRoot stdRoot : System.FilePath) : IO (Except String Program) := do
  let caseHost ← readTree caseRoot []
  let stdHost ← readTree stdRoot stdDir
  match ← readGraphs caseRoot [] caseHost, ← readGraphs stdRoot stdDir stdHost with
  | .ok g1, .ok g2 =>
    let host : Host := { dirs := caseHost.dirs ++ stdHost.dirs, files := caseHost.files ++ stdHost.files }
    return .ok { host, stdRoot := stdDir, graphs := g1 ++ g2, records := [], main := .graph [] }
  | .error why, _ => return .error why
  | _, .error why => return .error why

/-- The standard library as a program of its own. -/
def readStdProgram (stdRoot : System.FilePath) : IO (Except String Program) := do
  let stdHost ← readTree stdRoot stdDir
  match ← readGraphs stdRoot stdDir stdHost with
  | .ok g => return .ok { host := stdHost, stdRoot := stdDir, graphs := g, records := [], main := .graph stdDir }
  | .error why => return .error why

/-- A graph record without its sites, for comparing a transcription with
what the reader reads. -/
def graphShape (g : GraphRecord) : GraphRecord :=
  { bindings := g.bindings.map (fun b => { b with site := default }),
    rows := g.rows.map (fun r => { r with site := default, deps := r.deps.map fun d => (d.1, default) }),
    entries := g.entries.map (fun e => { e with site := default }) }

end Kernel.Modules.Reader
