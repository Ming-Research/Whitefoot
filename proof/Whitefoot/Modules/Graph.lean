module

public import Whitefoot.Modules.Written

/-!
# Graph formation and the bound unit (part L13)

Which packages a module program reads and in what order, the labels of bound
packages, the modules each graph registers and the modules each row lists,
the first failure of graph formation in the order MOD-1 states, and the
bound unit's module and record order [MOD-1, MOD-2, MOD-9, MOD-10, MOD-11,
MOD-16].
-/

@[expose] public section


namespace Kernel.Modules

/-- How a judgment over the host's tree ends: with its result, with a
rejection, or with an input-envelope failure, which BUILD-1
states is not a source-language rejection. -/
inductive Formed (α : Type) where
  | ok (a : α)
  | reject (r : Rejection)
  | input (why : String)
  deriving Repr, BEq

instance : Monad Formed where
  pure a := .ok a
  bind x f := match x with
    | .ok a => f a
    | .reject r => .reject r
    | .input why => .input why

/-- A rejection of a rule at a site. -/
def rej (rule : String) (site : Site) (payload : List String) : Rejection :=
  { rule, site, payload }

/-- The text of a path below a package, `pkg::a::b`. -/
def pathText (root : String) (comps : List String) : String :=
  "::".intercalate (root :: comps)

def Path.text (q : Path) : String :=
  match q.root with
  | .pkg => pathText "pkg" q.comps
  | .std => pathText "std" q.comps
  | .ident n => pathText n q.comps
  | .here => "::".intercalate q.comps

def ModId.text (m : ModId) : String := pathText "pkg" m.path

/-- A list without its repeated elements, each kept at its first place. -/
def dedup {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The first element whose key an earlier element already has. -/
def firstRepeat {α : Type} (key : α → String) : List α → List String → Option α
  | [], _ => none
  | x :: xs, seen => if seen.contains (key x) then some x else firstRepeat key xs (seen ++ [key x])

/-- Insert into a list sorted by `lt`. -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt y x then y :: insertBy lt x ys else x :: y :: ys

def sortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α :=
  l.foldr (insertBy lt) []

/-- The position of the first element equal to `x`, or the length. -/
def indexOf {α : Type} [BEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y == x then 0 else indexOf x ys + 1

/-- Whether a string is a logical path component [BUILD-1]: nonempty, of
ASCII letters, digits, `.`, `_` and `-`, and neither `.` nor `..`. -/
def isComponent (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." &&
    s.toList.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

-- spec MOD-11 182f492f1d6b56c4
/-- A relative location: one or more components separated by exactly one
`/`, each `..` or a logical path component. `none` when a binding's STRING
is not one, which fails MOD-11. -/
def relativeLocation (s : String) : Option (List String) :=
  let cs := s.splitOn "/"
  if cs.all (fun c => c == ".." || isComponent c) then some cs else none

namespace Host

def link? (h : Host) (d : DirId) : Option DirId := (h.links.find? (·.1 == d)).map (·.2)

def isDir (h : Host) (d : DirId) : Bool := h.dirs.contains d

/-- One component of a location from directory `d`, as the host follows it:
`..` is the parent, a symbolic link is followed to the directory it
reaches, and a name that is neither reaches nothing. -/
def follow1 (h : Host) (d : DirId) (c : String) : Option DirId :=
  if c == ".." then (if d.isEmpty then none else some d.dropLast)
  else
    let child := d ++ [c]
    match h.link? child with
    | some t => if h.isDir t then some t else none
    | none => if h.isDir child then some child else none

def follow (h : Host) (d : DirId) : List String → Option DirId
  | [] => some d
  | c :: cs => (h.follow1 d c).bind fun d' => h.follow d' cs

end Host

/-! ## The program's packages -/

-- spec PROG-2 b0b593ac22962548
/-- The root directory of the program's own package. A source bundle
has no host directory. Its synthetic root is normally `[]`, but when
the reader starts there at the library, use a non-path component to
keep the two packages distinct. -/
def Program.ownRoot (p : Program) : DirId :=
  match p.main with
  | .bundle _ => if p.stdRoot.isEmpty then ["<bundle>"] else []
  | .graph r => r

/-- Whether `m` is a source bundle's one module. -/
def Program.isBundleModule (p : Program) (m : ModId) : Bool :=
  match p.main with
  | .bundle _ => m == ⟨p.ownRoot, []⟩
  | .graph _ => false

-- spec MOD-1 b1571b1053abcb04
/-- The graph record of the package whose root is `d`: the `modules.wfg` in
that directory, and no other location selects a module program. A directory
without one has no rows. -/
def Program.graphAt (p : Program) (d : DirId) : GraphRecord :=
  (p.graphs.lookup d).getD {}

/-- The paths below the package root that the graph at `d` registers, in row
order: a row rooted at `pkg` registers its path, and nothing else. -/
def registeredIn (g : GraphRecord) : List (List String) :=
  g.rows.filterMap fun r => if r.path.root == .pkg then some r.path.comps else none

-- spec MOD-1 af50d3b166b8db0c
/-- The modules a package registers: for a module program's package, each
row's path below the root, `pkg` alone the root module and `pkg::a::b` the
directory `a/b`, with no ancestor or descendant registered by it; a source
bundle's package has the root module alone. -/
def Program.registered (p : Program) (d : DirId) : List (List String) :=
  match p.main with
  | .bundle _ => if d == p.ownRoot then [[]] else registeredIn (p.graphAt d)
  | .graph _ => registeredIn (p.graphAt d)

def Program.isRegistered (p : Program) (m : ModId) : Bool :=
  (p.registered m.pkg).contains m.path

/-- The directory a registered module's records are in. -/
def ModId.dir (m : ModId) : DirId := m.pkg ++ m.path

/-- A module's interface record. -/
def ModId.interfaceFile (m : ModId) : FileId := (m.dir, "module.wfm")

/-- Whether a record is an interface record. -/
def isInterface (f : FileId) : Bool := f.2 == "module.wfm"

-- spec MOD-11 a1d60c879978cc9c
/-- The package a binding of the graph at `d` reaches: the directory the
host reaches from `d` by following the location's components in order, a
symbolic link on the way followed as the host follows it. A location that
reaches no directory, a package root without its graph record and a
symbolic link at a package root are BUILD-1's input failures. -/
def reach (p : Program) (d : DirId) (b : Binding) : Formed DirId :=
  match relativeLocation b.location with
  | none => .reject (rej "MOD-11" b.site [b.name, "the location is not a relative location"])
  | some cs =>
    match p.host.follow d cs.dropLast with
    | none => .input s!"the location of package {b.name} reaches no directory"
    | some d' =>
      let last := cs.getLast?.getD ".."
      if last != ".." && (p.host.link? (d' ++ [last])).isSome then
        .input s!"a symbolic link at the root of package {b.name}"
      else
        match p.host.follow1 d' last with
        | none => .input s!"the location of package {b.name} reaches no directory"
        | some t =>
          if (p.graphs.lookup t).isSome then .ok t
          else .input s!"the root of package {b.name} has no graph record"

-- spec MOD-16 8329b141fadec4fb
-- spec MOD-11 e77f7d3ce9b419e2
/-- The package a name reaches in the package whose root is `d`: only that
package's graph binds it, and the package is the directory its location
reaches, whichever graph's binding reaches it. -/
def Program.boundPackage (p : Program) (d : DirId) (n : String) : Option DirId :=
  match (p.graphAt d).bindings.find? (·.name == n) with
  | none => none
  | some b =>
    match reach p d b with
    | .ok t => some t
    | _ => none

-- spec MOD-10 97ebfcef20edac51
-- spec MOD-10 7734245e39c9681b
/-- The package a path's root names in the package whose root is `d`: `pkg`
names that package, in the standard library's records the standard library
itself; `std` the standard library, which the toolchain supplies; and a
name the package's graph binds, the bound package. -/
def Program.rootPackage (p : Program) (d : DirId) : Root → Option DirId
  | .pkg => some d
  | .std => some p.stdRoot
  | .ident n => p.boundPackage d n
  | .here => none

/-- A bundle's synthetic package has no graph bindings, even when the
host has a graph at the directory used for its root. -/
def Program.recordRoot (p : Program) (m : ModId) : Root → Option DirId
  | .ident n => if p.isBundleModule m then none else p.boundPackage m.pkg n
  | r => p.rootPackage m.pkg r

/-- The module a graph path written in the package at `d` names. -/
def Program.pathModule (p : Program) (d : DirId) (q : Path) : Option ModId :=
  (p.rootPackage d q.root).map fun t => ⟨t, q.comps⟩

-- spec PROG-2 ef215271298e72d8
-- spec MOD-5 5a4e9b2cf0ced2aa
/-- The modules a module's graph row lists. A source bundle's module lists
every standard library module. -/
def Program.deps (p : Program) (m : ModId) : List ModId :=
  if p.isBundleModule m then (p.registered p.stdRoot).map fun c => ⟨p.stdRoot, c⟩
  else
    match (p.graphAt m.pkg).rows.find? (fun r => r.path.root == .pkg && r.path.comps == m.path) with
    | none => []
    | some r => r.deps.filterMap fun q => p.pathModule m.pkg q.1

/-- Whether a record of `m` may name module `n`: its own module and the
modules its row lists. -/
def Program.mayName (p : Program) (m n : ModId) : Bool :=
  n == m || (p.deps m).contains n

-- spec MOD-2 0477f82e69eca56c
/-- A module's records: its interface record `module.wfm`, then the
directory's direct regular files whose names end in `.wf`, in byte order
of their names; a source bundle's records are its own, in order. Files of
child directories belong to no ancestor module. -/
def Program.recordsOf (p : Program) (m : ModId) : List FileId :=
  if p.isBundleModule m then
    match p.main with
    | .bundle rs => rs
    | .graph _ => []
  else
    let names := (p.host.files.filter (·.1 == m.dir)).map (·.2)
    let impl := sortBy (fun a b => decide (a < b)) (names.filter (·.endsWith ".wf"))
    (if names.contains "module.wfm" then [m.interfaceFile] else []) ++ impl.map (m.dir, ·)

/-- The implementation records of a module. -/
def Program.implRecords (p : Program) (m : ModId) : List FileId :=
  (p.recordsOf m).filter fun f => !isInterface f || p.isBundleModule m

/-- Whether two names differ only in letter case. -/
def caseTwins (a b : String) : Bool := a != b && a.toLower == b.toLower

/-- MOD-2's records of a registered module, or BUILD-1's input failure: an
absent registered directory, a missing `module.wfm`, a symbolic link on the
path of a module directory, a record name that is not a logical path
component, or two entries of the directory that differ only in letter
case. -/
def moduleRecords (p : Program) (m : ModId) : Formed (List FileId) :=
  if p.isBundleModule m then
    match p.recordsOf m with
    | [] => .input "a source bundle with no record"
    | rs => .ok rs
  else if (List.range m.path.length).any (fun k => (p.host.link? (m.pkg ++ m.path.take (k + 1))).isSome) then
    .input s!"a symbolic link on the path of module {m.text}"
  else if !p.host.isDir m.dir then .input s!"the directory of module {m.text} is absent"
  else
    let files := (p.host.files.filter (·.1 == m.dir)).map (·.2)
    let dirs := (p.host.dirs.filter fun c => c.length == m.dir.length + 1 && c.take m.dir.length == m.dir).map
      fun c => c.getLast?.getD ""
    let entries := files ++ dirs
    if !files.contains "module.wfm" then .input s!"module {m.text} has no module.wfm"
    else if (files.filter (·.endsWith ".wf")).any (!isComponent ·) then
      .input s!"a record name of module {m.text} is not a logical path component"
    else if entries.any (fun a => entries.any (caseTwins a)) then
      .input s!"two entries of the directory of module {m.text} differ only in letter case"
    else .ok (p.recordsOf m)

/-! ## The walk of package bindings -/

/-- The walk's result: the packages in package order, and each graph's
bindings with the package each reaches, in written order. -/
structure Walk where
  order : List DirId := []
  binds : List (DirId × List (String × DirId)) := []
  deriving Repr, BEq

/-- The package a name bound by the graph at `d` reaches in the walk. -/
def Walk.bound (w : Walk) (d : DirId) (n : String) : Option DirId :=
  ((w.binds.lookup d).getD []).lookup n

/-- A graph whose bindings the walk is visiting: its package, the bindings
not yet visited, and those visited with the package each reached. -/
structure Frame where
  dir : DirId
  rest : List Binding
  reached : List (String × DirId) := []

-- spec MOD-11 2ee79df96009ff74
-- spec MOD-11 f14e149c5bab1454
-- spec MOD-10 3cf904bab6d8e748
/-- The first judgments of a graph record that MOD-1 orders: the form of its
locations, then its repeated names. The standard library's graph binds no
package. -/
def formFailure (p : Program) (d : DirId) (g : GraphRecord) : Option Rejection :=
  if d == p.stdRoot && !g.bindings.isEmpty then
    g.bindings.head?.map fun b => rej "MOD-10" b.site [b.name, "the standard library's graph binds a package"]
  else
    match g.bindings.find? (fun b => (relativeLocation b.location).isNone) with
    | some b => some (rej "MOD-11" b.site [b.name, "the location is not a relative location"])
    | none => (firstRepeat (fun (b : Binding) => b.name) g.bindings []).map fun b =>
      rej "MOD-11" b.site [b.name, "the name is bound twice"]

/-- Read the graph record of a package the walk reaches for the first time,
and judge its form. -/
def openGraph (p : Program) (d : DirId) : Formed Frame :=
  match p.graphs.lookup d with
  | none => .input "a package root without its graph record"
  | some g =>
    match formFailure p d g with
    | some r => .reject r
    | none => .ok { dir := d, rest := g.bindings }

-- spec MOD-11 a37e645b5fda6d29
/-- The depth-first walk of the bindings: each graph's bindings in written
order, a package reached for the first time having its graph record read and
walked before the next binding. A binding that reaches its own graph's
package or a package whose bindings the walk is still visiting closes a
cycle, and one that reaches a package an earlier binding of its graph
reached repeats it; both fail MOD-11. -/
def walkLoop (p : Program) : Nat → List Frame → Walk → Formed Walk
  | _, [], w => .ok w
  | 0, _ :: _, _ => .input "the walk of package bindings ran past its bound"
  | fuel + 1, f :: stack, w =>
    match f.rest with
    | [] => walkLoop p fuel stack { w with binds := w.binds ++ [(f.dir, f.reached)] }
    | b :: bs =>
      match reach p f.dir b with
      | .input why => .input why
      | .reject r => .reject r
      | .ok t =>
        if t == f.dir || stack.any (fun g => g.dir == t) then
          .reject (rej "MOD-11" b.site [b.name, "the binding closes a cycle of bindings"])
        else if f.reached.any (fun x => x.2 == t) then
          .reject (rej "MOD-11" b.site [b.name, "the binding repeats a package of its graph"])
        else
          let f' := { f with rest := bs, reached := f.reached ++ [(b.name, t)] }
          if w.order.contains t then walkLoop p fuel (f' :: stack) w
          else
            match openGraph p t with
            | .ok g => walkLoop p fuel (g :: f' :: stack) { w with order := w.order ++ [t] }
            | .reject r => .reject r
            | .input why => .input why

/-- A bound on the walk's steps: each step visits a binding or leaves a
graph, and the walk opens each graph once. -/
def walkFuel (p : Program) : Nat :=
  (p.graphs.map fun g => g.2.bindings.length + 1).foldl (· + ·) 0 + 1

def walk (p : Program) (root : DirId) : Formed Walk := do
  let f ← openGraph p root
  walkLoop p (walkFuel p) [f] { order := [root] }

-- spec MOD-11 d60d470d543d7673
/-- The label of `n` that no earlier label uses: `n`, or `n` followed by `.`
and the least integer from 2 that none uses. -/
def freshLabel (used : List String) (n : String) : String :=
  if !used.contains n then n
  else (((List.range (used.length + 1)).map fun k => s!"{n}.{k + 2}").find? (!used.contains ·)).getD n

/-- Each bound package's label, given in binding order: the bindings of each
graph in package order and within a graph in written order, a package
taking the IDENT of its first binding. -/
def labels (w : Walk) : List (DirId × String) :=
  (w.order.flatMap fun d => (w.binds.lookup d).getD []).foldl
    (fun acc nt => if acc.any (·.1 == nt.2) then acc else acc ++ [(nt.2, freshLabel (acc.map (·.2)) nt.1)]) []

/-! ## Rows and entries -/

-- spec MOD-1 f9287d1a1ab4b559
-- spec MOD-1 108e400aee128a38
-- spec MOD-1 47035b1f28bcf870
-- spec MOD-16 aeacb0d26b1919da
-- spec MOD-16 140d2f10e0b44ffc
-- spec MOD-10 fbcc7851d6e72968
-- spec MOD-10 15caf77bbd71c236
/-- The first failing dependency of a row, in written order. A dependency
naming the row's own module or listed twice, and a `pkg` dependency that no
earlier row registers, fail MOD-1; a `std` dependency that names no
standard library module, or one written in the standard library, fails
MOD-10; a dependency rooted at an IDENT the graph binds to no package, or
naming no module of the bound package, fails MOD-16. -/
def depFailure (p : Program) (w : Walk) (d : DirId) (earlier : List (List String)) (row : Row) :
    List (Path × Site) → List Path → Option Rejection
  | [], _ => none
  | (q, s) :: qs, seen =>
    let fail : Option Rejection :=
      if q == row.path then some (rej "MOD-1" s [q.text, "the dependency names the row's own module"])
      else if seen.contains q then some (rej "MOD-1" s [q.text, "the dependency is listed twice"])
      else
        match q.root with
        | .pkg =>
          if earlier.contains q.comps then none
          else some (rej "MOD-1" s [q.text, "no earlier row registers the dependency"])
        | .std =>
          if d == p.stdRoot then some (rej "MOD-10" s [q.text, "a std prefix in a standard library record"])
          else if (registeredIn (p.graphAt p.stdRoot)).contains q.comps then none
          else some (rej "MOD-10" s [q.text, "the dependency names no standard library module"])
        | .ident n =>
          (match w.bound d n with
           | none => some (rej "MOD-16" s [n, q.text, "the graph binds no package to the name"])
           | some t =>
             if (registeredIn (p.graphAt t)).contains q.comps then none
             else some (rej "MOD-16" s [n, q.text, "the bound package registers no such module"]))
        | .here => some (rej "MOD-1" s [q.text, "a dependency without a root"])
    match fail with
    | some r => some r
    | none => depFailure p w d earlier row qs (seen ++ [q])

/-- The first failing row of a graph, in written order: a registered path
rooted at an IDENT or already registered fails MOD-1, one beginning with
`std` MOD-10, and then the row's dependencies. -/
def rowsFailure (p : Program) (w : Walk) (d : DirId) : List Row → List (List String) → Option Rejection
  | [], _ => none
  | r :: rs, earlier =>
    let fail : Option Rejection :=
      match r.path.root with
      | .ident _ => some (rej "MOD-1" r.site [r.path.text, "a registered path rooted at an IDENT"])
      | .std => some (rej "MOD-10" r.site [r.path.text, "a registered path that begins with std"])
      | .here => some (rej "MOD-1" r.site [r.path.text, "a registered path without a root"])
      | .pkg =>
        if earlier.contains r.path.comps then
          some (rej "MOD-1" r.site [r.path.text, "the module is already registered"])
        else depFailure p w d earlier r r.deps []
    match fail with
    | some x => some x
    | none => rowsFailure p w d rs (earlier ++ [r.path.comps])

-- spec MOD-9 c836b3c20d964484
-- spec MOD-9 4b80d26e6049bd6e
/-- The first failing entry of a graph, in written order: an entry path
rooted at an IDENT fails MOD-1 and one beginning with `std` MOD-10; an entry
name that is not fresh, or a path whose components before its last name no
registered module of the graph's package, fails MOD-9. -/
def entriesFailure (registered : List (List String)) : List EntryDecl → List String → Option Rejection
  | [], _ => none
  | e :: es, names =>
    let fail : Option Rejection :=
      match e.path.root with
      | .ident _ => some (rej "MOD-1" e.site [e.path.text, "an entry path rooted at an IDENT"])
      | .std => some (rej "MOD-10" e.site [e.path.text, "an entry path that begins with std"])
      | .here => some (rej "MOD-1" e.site [e.path.text, "an entry path without a root"])
      | .pkg =>
        if names.contains e.name then some (rej "MOD-9" e.site [e.name, "the entry name is not fresh"])
        else if e.path.comps.isEmpty then some (rej "MOD-9" e.site [e.name, "the entry names no function"])
        else if registered.contains e.path.comps.dropLast then none
        else some (rej "MOD-9" e.site [e.name, "the entry's module is not registered"])
    match fail with
    | some x => some x
    | none => entriesFailure registered es (names ++ [e.name])

-- spec MOD-1 7c3e6bd68719d27d
-- spec MOD-1 fbcf2b5722ec2a0c
-- spec MOD-11 fbcf2b5722ec2a0c
-- spec MOD-11 793246a4fe832e41
-- spec MOD-16 fbcf2b5722ec2a0c
-- spec MOD-10 f71e6a07550a2c70
-- spec MOD-9 66c7ee579979fa57
/-- Graph formation, in the order MOD-1 states, giving its first failure:
the program's own graph record first, each graph's form and then its
bindings, a package reached for the first time read and judged before the
next binding; after the walk, the rows and entries of each graph in package
order. A bound package's graph is judged as every graph is, and its entries
for a fresh name and a registered module alone. The derivation and
canonical stages that come before (GRAM-2, FORM-2) are part L2's, and the
model takes each graph record as derived. -/
def graphFormation (p : Program) (root : DirId) : Formed Walk := do
  let w ← walk p root
  let fails := w.order.findSome? fun d =>
    let g := p.graphAt d
    match rowsFailure p w d g.rows [] with
    | some r => some r
    | none => entriesFailure (registeredIn g) g.entries []
  match fails with
  | some r => .reject r
  | none => .ok w

/-! ## The bound unit -/

/-- Requested paths still to visit and the selected suffix in row order.
A selected row can request only earlier rows of a formed library graph. -/
def selectRow (r : Row) (state : List (List String) × List (List String)) :
    List (List String) × List (List String) :=
  if r.path.root == .pkg && state.1.contains r.path.comps then
    let deps := r.deps.filterMap fun q => if q.1.root == .pkg then some q.1.comps else none
    (deps ++ state.1, r.path.comps :: state.2)
  else state

def stdClose (p : Program) (start : List (List String)) : List (List String) :=
  ((p.graphAt p.stdRoot).rows.foldr selectRow (start, [])).2

/-- The view of a record; an absent record has no items. -/
def Program.view (p : Program) (f : FileId) : RecordView := (p.records.lookup f).getD {}

/-- A lowercase alias may name a whole module. The last two components
of an enum variant alias name the enum and the variant. -/
inductive AliasSlot where
  | module
  | item
  | variant

/-- Locate the interface from the graph before reading its declarations. -/
def aliasHome (p : Program) (m : ModId) (a : AliasView) : Option (ModId × AliasSlot) := do
  let d ← p.recordRoot m a.path.root
  let cs := a.path.comps
  let whole : ModId := ⟨d, cs⟩
  let outer : ModId := ⟨d, cs.dropLast⟩
  if !a.upper && p.isRegistered whole then return (whole, .module)
  if p.isRegistered outer then return (outer, .item)
  -- Only TYPEID::TYPEID can end a variant path. A missing lowercase
  -- module component cannot make its parent the supplying module.
  guard (a.upper && outer.path.getLast?.any isTypeId && cs.getLast?.any isTypeId)
  let owner : ModId := ⟨d, outer.path.dropLast⟩
  if p.isRegistered owner then return (owner, .variant)
  none

/-- Only the alias of a module can start a longer prefix. -/
def aliasModule (p : Program) (m : ModId) (f : FileId) (n : String) : Option ModId := do
  let a ← (p.view f).aliases.find? (fun a => a.name == n && !a.upper)
  let (x, .module) ← aliasHome p m a | none
  if p.mayName m x then some x else none

/-- What a module prefix names. -/
inductive PrefixResult where
  | module (n : ModId)
  /-- Rooted at an IDENT that is neither a bound name nor a module alias. -/
  | unbound (root : String)
  | unregistered (n : ModId)

/-- The registered module a package and the components below its root name. -/
def registeredOr (p : Program) (x : ModId) : PrefixResult :=
  if p.isRegistered x then .module x else .unregistered x

-- spec MOD-5 c550ae363ec80a87
/-- The module a qualified path's prefix names in record `f` of module `m`:
`pkg` with the components the registered module of `m`'s package, `std` the
standard library's, a name `m`'s package's graph binds the bound package's,
and a module alias of the record the module it binds extended by the
components. -/
def prefixModule (p : Program) (m : ModId) (f : FileId) (root : Root) (comps : List String) :
    PrefixResult :=
  match root with
  | .ident n =>
    (match aliasModule p m f n with
     | some a => registeredOr p ⟨a.pkg, a.path ++ comps⟩
     | none =>
       match p.recordRoot m (.ident n) with
       | some d => registeredOr p ⟨d, comps⟩
       | none => .unbound n)
  | .here => .unbound ""
  | r =>
    match p.recordRoot m r with
    | some d => registeredOr p ⟨d, comps⟩
    | none => .unbound ""

/-- The modules that the aliases and qualified uses of a record name.
A name used alone either stays local or uses an alias already counted. -/
def recordModules (p : Program) (m : ModId) (f : FileId) : List ModId :=
  let r := p.view f
  (r.aliases.filterMap fun a => (aliasHome p m a).map Prod.fst) ++
  (r.references m).filterMap fun q =>
    match prefixModule p m f q.root q.comps.dropLast with
    | .module n => some n
    | _ => none

def bundleSeeds (p : Program) (rs : List FileId) : List (List String) :=
  (rs.flatMap (recordModules p ⟨p.ownRoot, []⟩)).filterMap fun n =>
    if n.pkg == p.stdRoot then some n.path else none

/-- The bound unit: the packages in package order and their labels, every
selected module in the bound unit's order, the modules whose verdicts the
program's source check judges, and each module's records. -/
structure BoundUnit where
  walk : Walk
  labels : List (DirId × String) := []
  modules : List ModId
  own : List ModId
  records : List (ModId × List FileId)
  deriving Repr, BEq

/-- The records of the bound unit in order. -/
def BoundUnit.recordOrder (u : BoundUnit) : List FileId :=
  u.modules.flatMap fun m => (u.records.lookup m).getD []

/-- A record's ordinal in the bound unit. -/
def BoundUnit.ordinal (u : BoundUnit) (f : FileId) : Nat := indexOf f u.recordOrder

-- spec MOD-10 97ebfcef20edac51
/-- The standard library's graph, judged as every package's is when a
program selects any of its modules: its form, its rows and its entries. -/
def stdFormation (p : Program) (stds : List ModId) : Formed Unit :=
  if stds.isEmpty then .ok () else do
    let _ ← graphFormation p p.stdRoot
    pure ()

-- spec PROG-1 90ecc68f76a8b377
-- spec MOD-2 193c8e69773b135f
-- spec MOD-10 669a466b2d20333b
/-- The bound unit of a program. A module program reads its own package, the
packages its graphs bind and the standard library modules its packages'
rows list with their dependencies in the standard library's graph; a source
bundle its records and the standard library modules they name by a `std`
path, the standard library's graph formed once it selects any. Modules
are ordered by package, then by row, the program's own
modules first, then its bound packages' and then the selected standard
library modules in the standard library's row order, so a program record's
ordinal never depends on what it selects. Each module's records are read
once every graph has formed. -/
def boundUnit (p : Program) : Formed BoundUnit :=
  match p.main with
  | .bundle _ => do
    let m : ModId := ⟨p.ownRoot, []⟩
    let rs ← moduleRecords p m
    let named := bundleSeeds p rs
    let stds := (stdClose p named).map fun c => (⟨p.stdRoot, c⟩ : ModId)
    stdFormation p stds
    let recs ← stds.mapM fun n => do
      let r ← moduleRecords p n
      pure (n, r)
    pure { walk := { order := [p.ownRoot] }, modules := m :: stds, own := [m], records := (m, rs) :: recs }
  | .graph root => do
    let w ← graphFormation p root
    let own := w.order.flatMap fun d => (registeredIn (p.graphAt d)).map fun c => (⟨d, c⟩ : ModId)
    let listed := w.order.flatMap fun d => (p.graphAt d).rows.flatMap fun r =>
      r.deps.filterMap fun q => if q.1.root == .std then some q.1.comps else none
    let stds := if root == p.stdRoot then [] else (stdClose p listed).map fun c => (⟨p.stdRoot, c⟩ : ModId)
    stdFormation p stds
    let recs ← (own ++ stds).mapM fun n => do
      let r ← moduleRecords p n
      pure (n, r)
    pure { walk := w, labels := labels w, modules := own ++ stds, own, records := recs }

/-- A record's logical path: its path below its package's root, after
`package/` and the package's label for a bound package [MOD-11] and after
`std/` for the standard library [MOD-10]; a source bundle's record keeps
the path the build gives it [BUILD-1]. -/
def logicalPath (p : Program) (u : BoundUnit) (m : ModId) (f : FileId) : String :=
  let below := "/".intercalate (m.path ++ [f.2])
  if p.isBundleModule m then "/".intercalate (f.1 ++ [f.2])
  else if m.pkg == p.stdRoot then "std/" ++ below
  else
    match u.labels.lookup m.pkg with
    | some l => "package/" ++ l ++ "/" ++ below
    | none => below

/-- The modules reachable from `m` along rows, `m` included. -/
def reachLoop (p : Program) : Nat → List ModId → List ModId → List ModId
  | _, [], seen => seen
  | 0, _ :: _, seen => seen
  | k + 1, x :: xs, seen =>
    let new := dedup ((p.deps x).filter (!seen.contains ·))
    reachLoop p k (xs ++ new) (seen ++ new)

/-- The modules a module may name: itself and those its row lists. -/
def namedScope (p : Program) (m : ModId) : List ModId := m :: p.deps m

/-- The modules reachable from a module along the rows, its own included:
the interfaces a verdict reads through those it may name (the owner's
answer to `module-verdict-scope`). -/
def closureScope (p : Program) (m : ModId) : List ModId :=
  reachLoop p ((p.graphs.map fun g => g.2.rows.length).foldl (· + ·) 0 + 2) [m] [m]

end Kernel.Modules
