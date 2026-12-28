import Whitefoot.SourceHandles
import Fixtures.HandlePremises
import Fixtures.SiteViews

/-!
# The parts that make views tell the handles, on programs

`Whitefoot/SourceHandles.lean` gives `ViewsTellHandles` from three statements:
the answers follow types (`AnswersFollowTypes`), each write is covered at its
type, and one that defines a binding finds it empty (`MemberWritesTyped`), and
handles lie at the types of handles (`HandlesLieAtHandleTypes`). Each has here a
form that decides it at one machine or step. All three hold together, with both
conclusions, of overlapped pairs that the judgment permits beside a shared
handle, two `let` statements among them, and each form is false of an instance that breaks it. A view that answers wrongly of a
consumed handle fails `ViewsTellHandles`.
-/

namespace Probe.SourceHandles

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyLemmas
  Probe.HandlePremises Probe.SiteViews

/-! ## The types -/

/-- Four types: a word, a handle of a shared object, a window of words and
`unit`. -/
def handleCells : TypeCells String :=
  { siteCells with
    elem := fun t => if t == "window" then some "u64" else none
    handle := fun t => t == "shared"
    primitive := fun t => t == "u64" || t == "unit"
    object := fun t => if t == "shared" then some (.shared, "u64") else none }

/-- `TypeCells.HoldsShared` decided to a depth none of the four types
passes; true beyond it. -/
def holdsSharedB : Nat → String → Bool
  | 0, _ => true
  | n + 1, t =>
    (handleCells.state t).isSome || (!handleCells.handle t &&
      (handleCells.fields t ++ (handleCells.variants t).flatten ++ (handleCells.elem t).toList).any (holdsSharedB n))

#guard ["u64", "shared", "window", "unit"].map (holdsSharedB 3) == [false, true, false, false]

/-- What the three statements read: the judges, the views and places at a
machine, the type of a view's place, the declared type of a root, and the
types of the roots a member may write outside itself. -/
structure Reading (P Q : Type) where
  judges : Judges Q
  sites : Machine P → SitesOf Q
  typeOf : Q → Option String
  rootTy : Root → Option String
  outside : List String

/-- Judges whose `holdsHandle` answers by the types. -/
def byType {Q : Type} (J : Judges Q) (typeOf : Q → Option String) (outside : List String) : Judges Q :=
  { J with holdsHandle := fun
      | some q => (typeOf q).all (holdsSharedB 3)
      | none => outside.any (holdsSharedB 3) }

/-! ## The forms -/

mutual
/-- The handles in a value, each with its path. A map's are left out: no
program here has one. -/
def handlePaths : Owned → List (Path × ObjId)
  | .handle o => [([], o)]
  | .agg _ _ ps => partPaths 0 ps
  | _ => []

def partPaths : Nat → Parts → List (Path × ObjId)
  | _, .nil => []
  | i, .vacant r => partPaths (i + 1) r
  | i, .full x r => (handlePaths x).map (fun (p, o) => (i :: p, o)) ++ partPaths (i + 1) r
end

/-- `SharedHandlesTyped` at one machine. -/
def handlesTypedAt {P : Type} (rootTy : Root → Option String) (m : Machine P) : Bool :=
  m.store.roots.all fun (r, h) =>
    match h, rootTy r with
    | .owned x, some t => (handlePaths x).all fun (p, o) =>
        !m.holdsShared (.owned (.handle o)) ||
          (typeAtPath handleCells t x p).any fun u => handleCells.handle u && (handleCells.state u).isSome
    | _, _ => true

/-- `DescriptorWordAt` decided. -/
def descriptorWordAtB (t : String) (x : Owned) (path : Path) : Bool :=
  path.getLast?.any (fun i => decide (i < Layout.slots)) &&
    (typeAtPath handleCells t x path.dropLast).any fun s => (handleCells.elem s).isSome && !handleCells.handle s

section Forms
variable {C P Q : Type} [Code C P] [BEq P]

/-- `WritesTyped` at the step from `m₀` to `m₁`; where `words` is false, the
covering place must be a typed part. -/
def writesTypedAt (words : Bool) (R : Reading P Q) (m₀ m₁ : Machine P) : Bool :=
  let S := R.sites m₁
  m₀.members.all fun (y, k) => !k.taken ||
    (List.range m₁.trace.size).all fun i => decide (i < m₀.trace.size) ||
      match m₁.trace[i]? with
      | some e =>
        match e.kind with
        | .access a =>
          !y.isPrefixOf e.origin || !a.writes || m₁.objectReleaseAt i || ownRootB y a.place.root ||
            (R.rootTy a.place.root).any fun t => R.outside.contains t &&
              ((S.view k.origin k.site).member k.index).accesses.any fun u => !u.own && u.use.writes &&
                (!u.defines || (m₀.store.root? a.place.root).isNone) &&
                match u.place with
                | none => true
                | some q => (S.place k.origin k.site k.index q).any fun x => x.covers a.place &&
                    match m₀.store.root? a.place.root with
                    | some (.owned w) => typeAtPath handleCells t w x.path == R.typeOf q ||
                        (words && R.typeOf q == some handleCells.word && descriptorWordAtB t w x.path)
                    | _ => true
        | _ => true
      | none => true

/-- The accesses of the views of a machine's members. -/
def viewed (R : Reading P Q) (m : Machine P) : List (FootAccess Q) :=
  m.members.flatMap fun (_, k) => (((R.sites m).view k.origin k.site).member k.index).accesses

/-- `AnswersFollowTypes` of the places a machine's views name, and of an
access with no place. -/
def answersAt (R : Reading P Q) (m : Machine P) : Bool :=
  (R.judges.holdsHandle none || !R.outside.any (holdsSharedB 3)) &&
    (viewed R m).all fun u => u.place.all fun q =>
      R.judges.holdsHandle (some q) || (R.typeOf q).any fun t => !holdsSharedB 3 t

/-- Whether `ok` holds of every step every execution takes. -/
def everyStep (c : C) (env : Env) (ok : Machine P → Machine P → Bool) : Bool :=
  everyMachine c env fun e m => (stepsFrom c e m).all fun (_, m') => ok m m'

/-- The three statements at every machine and step. -/
def partsHold (words : Bool) (R : Reading P Q) (c : C) (env : Env) : Bool :=
  (everyMachine c env fun _ m => handlesTypedAt R.rootTy m && answersAt R m) &&
    everyStep c env (writesTypedAt words R)

/-- `ViewsTellHandles` at every step. -/
def tells (R : Reading P Q) (c : C) (env : Env) : Bool :=
  everyStep c env fun m m' => viewsTellAt R.judges (R.sites m') m m'

/-- `LaunchValuesCovered` at every machine. -/
def covered (R : Reading P Q) (c : C) (env : Env) : Bool :=
  everyMachine c env fun e m => launchCoveredAt c e R.judges (R.sites m) m

/-- How many machines of the executions have a write or consumption by a taken
member outside its own storage while a binding holds a handle of a shared
object: what the forms speak of. -/
def witnesses (c : C) (env : Env) : Nat :=
  ((Probe.Determinism.levels c env 61 [Machine.start c]).flatMap id).countP fun m =>
    (m.store.roots.any fun (r, h) => m.holdsShared h && (match r with | .binding _ _ => true | _ => false)) &&
      m.trace.toList.any fun e =>
        match e.kind with
        | .access a => a.writes && m.members.any fun (y, k) =>
            k.taken && y.isPrefixOf e.origin && !ownRootB y a.place.root
        | _ => false

end Forms

/-- The choice that takes every site, with every order open. -/
def taken : Env := ({ overlap := fun _ _ => true } : Env).unordered

/-! ## A source with two calls beside a shared handle -/

/-- A function that writes a word, for the sources here. -/
def storeLines : List String := [
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  set slot^ = value;",
  "  return unit;",
  "}",
  ""]

/-- The construct table's parameters, with the release of the handles of the
bindings listed by function. -/
def handleParams (handles : List (String × String)) : RowParams :=
  { overlapCaseParams with
    release := fun pt act gone =>
      (gone.filter fun b => handles.contains (pt.fn, b)).map fun b => (Place.binding act b, firstCaseWalk) }

/-- The code of a program's lines, with no site. -/
def baseOf (lines : List String) (handles : List (String × String)) : SourceCodeK :=
  { source := readSource (.node "program" (judgedItems (linesBytes lines))), params := handleParams handles }

/-- What a source's code is read with: the types of its bindings by name, and
the views of its sites by point. The boundary of a call reaches no one-word
cell, since no type here has one. -/
def readingOf (c : SiteCode) (views : SourcePt → SiteView SitePlace) (types : List (String × String)) :
    Reading SourcePt SitePlace :=
  let typeOf : SitePlace → Option String := fun q =>
    match q.place with
    | ⟨.binding n, []⟩ => types.lookup n
    | _ => none
  let outside := types.map (·.2)
  { judges := byType { c.judges with oneWord := fun _ => false } typeOf outside
    sites := fun m =>
      { view := viewsAt c views m
        place := fun _ _ _ q =>
          match q.place with
          | ⟨.binding n, []⟩ => some (Place.binding ([], 0) n)
          | _ => none }
    typeOf
    rootTy := fun
      | .binding _ n => types.lookup n
      | _ => none
    outside }

/-- `main` holds a shared handle while two calls each write a word of their
own. -/
def besideWrites : SiteCode := (⟨·, [{ fn := "main", first := [3], count := 2 }]⟩) <| baseOf (storeLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let s = shared_new::<u64>(value: 0_u64);",
  "  let a = 0_u64;",
  "  let b = 0_u64;",
  "  store(slot: &a, value: 1_u64);",
  "  store(slot: &b, value: 2_u64);",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]) [("main", binderName "s" [0])]

def besideTypes : List (String × String) :=
  [(binderName "s" [0], "shared"), (binderName "a" [1], "u64"), (binderName "b" [2], "u64")]

def besideReading : Reading SourcePt SitePlace := readingOf besideWrites (pointViews besideWrites) besideTypes

-- The judgment permits the site, with answers by type too.
#guard besideWrites.sites.all (sitePermitted besideWrites.base.params besideWrites.base.source)
#guard everyMachine besideWrites taken fun e m =>
  choicePermitted besideWrites e besideReading.judges (pointViews besideWrites) m
#guard witnesses besideWrites taken > 0
#guard partsHold true besideReading besideWrites taken
#guard tells besideReading besideWrites taken && covered besideReading besideWrites taken

/-! ## Two `let` statements beside a shared handle -/

/-- `main` holds a shared handle while two members each declare a word. -/
def besideLets : SiteCode := (⟨·, [{ fn := "main", first := [1], count := 2 }]⟩) <| baseOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let s = shared_new::<u64>(value: 0_u64);",
  "  let a = 1_u64;",
  "  let b = 2_u64;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"] [("main", binderName "s" [0])]

def besideLetsReading : Reading SourcePt SitePlace := readingOf besideLets (pointViews besideLets) besideTypes

#guard besideLets.sites.all (sitePermitted besideLets.base.params besideLets.base.source)
#guard witnesses besideLets taken > 0
#guard (everyMachine besideLets taken fun _ m => (viewed besideLetsReading m).all (·.defines)) &&
  partsHold true besideLetsReading besideLets taken
#guard tells besideLetsReading besideLets taken && covered besideLetsReading besideLets taken

/-! ## Two members that each append to a window -/

/-- An empty window of one word. -/
def emptyWindow : Owned :=
  .agg false 0 (.full (u64V 0) (.full (u64V 1) (.full (u64V 0) (.full (.agg false 0 (.vacant .nil)) .nil))))

/-- Fill the next slot of the window `r` names and write its length, each an
access of its own, as an append does [WIN-1]. -/
def appendRow (a : ActId) : Row Pt :=
  .read (v a "r") fun r =>
    match r with
    | .ref p _ => .write (p.below [Layout.slots, 0]) (.owned (u64V 9))
        (.write (p.below [Layout.len]) (.owned (u64V 1)) (.finish (.ret [])))
    | _ => .outside "not a reference"

/-- The root holds a shared handle while two members each append to a window
of their own. -/
def appends : Script := ⟨[
  [ fun a => .write (v a "A") (.owned emptyWindow) (.write (v a "B") (.owned emptyWindow)
      (.finish (.create .shared Owned.handles (u64V 7) (v a "s") (0, 1)))),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "A"))]), ((1, 0), [("r", .ref (v a "B"))])] [] (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [appendRow] ]⟩

/-- The declared types of the root's bindings in the scripts. -/
def scriptRoots (types : List (String × String)) : Root → Option String
  | .binding _ n => types.lookup n
  | _ => none

/-- The places of the two rows' entries, `writes(window.len)` and
`writes(window.next)`. -/
def windowPlace : Path' → Option Place
  | [n, "len"] => some ((v ([], 0) n).below [Layout.len])
  | [n, "next"] => some ((v ([], 0) n).below [Layout.slots, 0])
  | _ => none

/-- The two members' views, with the type of a window's length as given. -/
def appendReading (lenTy : String) : Reading Pt Path' :=
  let typeOf : Path' → Option String := fun
    | [_, "len"] => some lenTy
    | [_, "next"] => some "u64"
    | _ => none
  let outside := ["window"]
  { judges := byType pathJudges typeOf outside
    sites := fun _ =>
      { (oneSite [{ accesses := [wr ["A", "len"], wr ["A", "next"]] },
          { accesses := [wr ["B", "len"], wr ["B", "next"]] }]) with place := fun _ _ _ q => windowPlace q }
    typeOf
    rootTy := scriptRoots [("s", "shared"), ("A", "window"), ("B", "window")]
    outside }

/-- Whether the judgment permits the root's first site. -/
def permitted (R : Reading Pt Path') (c : Script) : Bool :=
  ((R.sites (Machine.start c)).view [] 0).permits R.judges

#guard permitted (appendReading "u64") appends
#guard witnesses appends taken > 0
#guard partsHold true (appendReading "u64") appends taken
#guard tells (appendReading "u64") appends taken && covered (appendReading "u64") appends taken
-- The length is no typed part, so the case of a word is what admits its write.
#guard !partsHold false (appendReading "u64") appends taken

/-! ## A view that answers wrongly of a handle -/

/-- The first of two calls consumes the handle `main` holds. -/
def consumes : SiteCode :=
  { base := baseOf (["fn finish(handle: Shared<u64>) -> result: unit pure {", "  return unit;", "}", ""] ++
      storeLines ++ [
        "fn main() -> status: std::process::ExitStatus pure waits {",
        "  let s = shared_new::<u64>(value: 0_u64);",
        "  let a = 0_u64;",
        "  finish(handle: move s);",
        "  store(slot: &a, value: 1_u64);",
        "  return std::process::exit_status(code: 0_u8);",
        "}"]) [("finish", "handle")]
    sites := [{ fn := "main", first := [2], count := 2 }] }

def consumedTypes : List (String × String) :=
  [(binderName "s" [0], "shared"), (binderName "a" [1], "u64"), ("handle", "shared")]

/-- The views with each access left without a place. -/
def unplacedViews (pt : SourcePt) : SiteView SitePlace :=
  match pointViews consumes pt with
  | .run ms => .run (ms.map fun m => { m with accesses := m.accesses.map fun u => { u with place := none } })
  | view => view

/-- The reading with judges that answer "no handle" everywhere. -/
def untold {P Q : Type} (R : Reading P Q) : Reading P Q :=
  { R with judges := { R.judges with holdsHandle := fun _ => false } }

/-- The point of the site of `consumes`. -/
def consumesAt : SourcePt := { fn := "main", pos := [2] }

-- With a place and without one: the wrong answer fails the premise, the
-- right one meets it with the other parts, and the judgment then refuses the
-- first call.
#guard [pointViews consumes, unplacedViews].all fun views =>
  let R := readingOf consumes views consumedTypes
  tells R consumes taken && partsHold true R consumes taken &&
    !tells (untold R) consumes taken && !(everyMachine consumes taken fun _ m => answersAt (untold R) m) &&
    ((views consumesAt).member 0).barred R.judges && !((views consumesAt).member 0).barred (untold R).judges

/-! ## The launch of a source -/

-- The launching row hands over no handle, so the premise holds even of views
-- with no access; the consumption of `s` is the first member's own.
-- `HandlePremises.lean` has the launches that fail it, of scripts that hand
-- over values (`nestedStuck`).
#guard covered (readingOf consumes (fun _ => .run []) consumedTypes) consumes taken
#guard ((Probe.Determinism.levels consumes taken 61 [Machine.start consumes]).flatMap id).any fun m =>
  m.trace.toList.any fun e =>
    match e.kind with
    | .access a => a.kind == .consume && a.place == Place.binding ([], 0) (binderName "s" [0]) && e.origin == [0]
    | _ => false

/-! ## A place that carries only a type -/

/-- The first of two members writes a word of the root, which holds a shared
handle; the second does nothing. -/
def writesOne : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (u64V 0))
      (.finish (.create .shared Owned.handles (u64V 7) (v a "s") (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "A"))]), ((2, 0), [])] [] (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u64V 1)) (.finish (.ret []))
      | _ => .outside "not a reference" ],
  [ fun _ => .finish (.ret []) ] ]⟩

/-- Judges that prove no place apart from one that carries only a type,
`["?", t]`, which stands for any place. -/
def typeOnlyJudges : Judges Path' :=
  let apart : Path' → Path' → Derived := fun p q =>
    if p.head? == some "?" || q.head? == some "?" then .unproved else pathJudges.separate p q
  { pathJudges with separate := apart, separateWith := fun _ => apart }

/-- The first member's write is known only to be of a place of type `t`, and
the second's view is `other`. -/
def typeOnly (t : String) (other : List (FootAccess Path')) : Reading Pt Path' :=
  let typeOf : Path' → Option String := fun
    | ["?", t] => some t
    | ["B"] => some "u64"
    | _ => none
  let outside := ["u64", "shared"]
  { judges := byType typeOnlyJudges typeOf outside
    sites := fun _ =>
      { (oneSite [{ accesses := [wr ["?", t]] }, { accesses := other }]) with
        place := fun _ _ _ _ => some (v ([], 0) "A") }
    typeOf
    rootTy := scriptRoots [("s", "shared"), ("A", "u64")]
    outside }

#guard permitted (typeOnly "u64" []) writesOne
#guard witnesses writesOne taken > 0
#guard partsHold true (typeOnly "u64" []) writesOne taken
#guard tells (typeOnly "u64" []) writesOne taken && covered (typeOnly "u64" []) writesOne taken
-- The type of a shared handle is refused, and so is a sibling with an access.
#guard !permitted (typeOnly "shared" []) writesOne
#guard !permitted (typeOnly "u64" [wr ["B"]]) writesOne

/-! ## Each part can fail -/

-- The answers, above (`untold`). A view that says of a write of a word already
-- there that it defines its binding.
#guard !everyStep writesOne taken (writesTypedAt true
  { typeOnly "u64" [] with
    sites := fun m =>
      { ((typeOnly "u64" []).sites m) with
        view := (oneSite [{ accesses := [{ wr ["?", "u64"] with defines := true }] }, { accesses := [] }]).view } })
-- A window's length whose view gives it another type than a word's.
#guard !everyStep appends taken (writesTypedAt true (appendReading "unit"))
-- A handle under a root declared a word.
#guard !everyMachine appends taken fun _ m => handlesTypedAt (scriptRoots [("s", "u64")]) m

end Probe.SourceHandles
