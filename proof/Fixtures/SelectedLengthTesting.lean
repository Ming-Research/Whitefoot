import Fixtures.MapMeasures
import Fixtures.ChapterSetting
import Fixtures.NumberChecks
import Whitefoot.MergedStates

/-!
# The length of selected entries, saved where a loop rebinds what it was taken of [REF-1, MSR-1, PRE-1]

`SelectedLength.lean` gives one holder the same length on both edges of a loop.
Here the edges give different ones. The answers are worked out by hand from the
draft: a reference keeps the place it was formed with, whatever the variable it
was taken through is bound to later [REF-1]; `es^.len` counts the entries of the
selection [MSR-1, PRE-1]; and a header describes a holder by one location for
each root, a static shape, or a cover of the longest common prefix, which
includes every place below that prefix [REF-1].
-/

namespace SelectedLengthTesting

open Kernel

local instance : DecidableEq Ty := Ty.decEq

private def local_ (x : String) : Place := .binding ([], 0) x
private def m := local_ "m"
private def table := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def view := MT.ref (.one (Ty.prelude "Entries" [Ty.u8]))
private def one := MT.ref (.one Ty.u64)
private def number (n : Nat) : Held := .owned (.int 64 false n)
private def len : SPath := [.field "len"]

/-- The length of the entries `ks` selects of the map at `map`, by the key set at `keys`. -/
private def lengthOf (map : Place) (ks : Prelude.KeySet) (keys : Place) : Held :=
  .ref (map.below [Layout.lengths, ks.keys.length]) [keys]

private def binding (x : String) (h : Held) : LastBinding :=
  ⟨(local_ x).root, h.targets.getD [], h.support, true⟩

private def check (ok : Bool) (what : String) : List String := if ok then [] else [what]

/-- What fails at a header, at one arrival, of a holder `r` that has `g` there:
the reference the header saves, its one active target, and that a location names
each place of it (`HeaderPlaced`). -/
private def savedAs {σ : StateSetting} (enter : State σ) (h : HeaderInfo) (v : SValuation) (r : String) (g : Held) :
    List String :=
  let S := headerSummaries enter h
  let memo := evalAll σ v S
  let active := ((h.summaries.lookup r).getD []).filter fun l => (h.target (headerBases enter h) r l).selected v memo
  check (((S.rootVer r).bind (contentIn memo)) == some g) (r ++ " saved") ++
  check (active.length == 1) (r ++ " active") ++
  check (active.all fun l =>
    let t := h.target (headerBases enter h) r l
    let referent := (t.choice.bind S.tyOf).bind σ.referent
    l.plain || (heldPlaces g).all fun q => t.placed σ l (v.place t.root) (t.projection.bind (contentIn memo))
      (S.tyOf t.ver) (contentValue memo t.ver)
      (match g with | .range .. => referent.bind σ.element | _ => referent) q) (r ++ " placed")

/-- What fails of a read of all of `r^`, whose holder is to have `g` and whose
value is to be `n`. A length is no place a write reaches [TYPE-2]: it is the number
`NumberAt` finds, also where the header names it by a cover alone. -/
private def readAs {σ : StateSetting} (st : State σ) (v : SValuation) (s : Store) (u64 : σ.Ty) (r : String) (g : Held)
    (n : Nat) (readonly : Bool) : List String :=
  let held := st.perform (.read "probe" r [])
  let act : Act σ := .readThrough "probed" "probe" []
  let after := held.perform act
  match (held.targetsOf held.nodes.length "probe").filter (RefTarget.selected v (evalAll σ v held)) with
  | [t] => check (targetAt σ held v s t g u64) (r ++ " target") ++
      check (throughReadPlace σ held v s "probe" t [] == g.targets.bind (·.head?)) (r ++ " address") ++
      check (act.formedIn held && contentIn (evalAll σ v after) (after.canon "probed") == some (number n)) (r ++ " value") ++
      check (!readonly || (throughPlace σ held v s "probe" t []).isNone) (r ++ " write") ++
      check (!readonly || (g.targets.bind (·.head?)).any fun p => (held.rootVer t.root).any fun ver =>
        NumberChecks.at_ held v s "probe" t [] ver ⟨⟨p.root, p.path.take (p.path.length - 2)⟩, n, g.selectors⟩)
        (r ++ " number")
  | _ => [r ++ " targets"]

/-! ## Two parameters, of which only the lengths are read

```
fn walk(es: &Entries<u8>, more: &Entries<u8>) reads(es.len), reads(more.len) {
  let r = &es^.len;
  let chosen = es;
  loop { let seen = r^; set r = &chosen^.len; set chosen = more; }
}
```

The holder of the selection is rebound to one of another size while `r` keeps
the length taken of the one before. -/

namespace Chosen

private def ctx (observes : Bool) : StateSetting :=
  { ChapterSettingCases.input.chapterSetting with
    rowPaths := fun _ _ => if observes then [{ path := [], selection := .measure "len" }] else [] }

private def sig (observes : Bool) : EntrySig (ctx observes) :=
  { fn := "walk", params := [("es", view, true), ("more", view, true)], ranges := [("es", .run), ("more", .run)],
    contract := { params := ["es", "more"], result := "result", requires := [], ensures := [] }, ctx := {} }

private def start : SPt := { fn := "walk", pos := [0] }
private def head : SPt := { fn := "walk", pos := [1] }

private def enterActs (observes : Bool) : List (Act (ctx observes)) :=
  [.read "whole" "es" [], .refPart "first" "whole" len one, .declare "r" "r" "first" "start r",
   .read "selected" "es" [], .declare "chosen" "chosen" "selected" "start chosen"]

private def rebinds (observes : Bool) : List (Act (ctx observes)) :=
  [.read "now" "chosen" [], .refPart "later" "now" len one, .write "r" [] (.value "later") "next r",
   .read "another" "more" [], .write "chosen" [] (.value "another") "next chosen"]

private def body (observes : Bool) : List (Act (ctx observes)) :=
  [.read "held" "r" [], .readThrough "seen" "held" []] ++ rebinds observes

private def code (observes : Bool) : FnCode (ctx observes) :=
  let info : HeaderInfo := { name := "each", writes := [] }
  { table := [(start, .entry (sig observes)), (head, .header start (enterActs observes) info)],
    nexts := [(head, [(head, body observes)])],
    headers := [(head, {
      info, holders := ["r", "chosen"], scope := ["es", "more", "r", "chosen"],
      written := [.known "r" { path := [] }, .known "chosen" { path := [] }], anywhere := [] })] }

/-- At the cut between the holder read and the length borrow, vary
only the candidate selection. The last two candidates are local probes,
not values supplied to the header by the execution. -/
private def selectionAt (st : State (ctx true)) (a : ArrivalAt (ctx true)) (v : SValuation)
    (g : Held) : List String := Id.run do
  let σ := ctx true
  let now := st.perform (.read "now" "chosen" [])
  let memo := evalAll σ v now
  let some t := NumberChecks.target now v "now" | return ["chosen targets"]
  let some ver := now.rootVer t.root | return ["chosen version"]
  let src := now.rangeSource t.root (now.canon "now")
  let parent := src.projection.bind (contentIn memo)
  let some ty := (now.tyOf src.ref).bind σ.referent | return ["chosen type"]
  let .range b es keys := g | return ["chosen kind"]
  let test := fun h =>
    let w := src.numberAtMap σ (v.place t.root) parent (some h) (some ty)
      (now.tyOf ver) (contentValue memo ver) len
    (t.fits σ v memo now.tyOf h, targetAt σ now v a.store t h ty, w.map (·.held))
  let act := Act.refPart (σ := σ) "later" "now" len one
  let after := now.perform act
  let expected := Held.ref (b.toPlace.below [Layout.lengths, es.length]) keys
  return check (parent == some g && contentIn memo src.ref == some g) "chosen capture" ++
    check ((now.formal? t.root).any fun d =>
      formalAgreement now d memo a.entry a.store t.root ver b.toPlace) "formal agreement" ++
    check (test g == (true, true, some expected)) "chosen number" ++
    check (NumberChecks.facts now a v "now" b.toPlace es keys) "chosen facts" ++
    check (act.formedIn now && contentIn (evalAll σ v after) (after.canon "later") == some expected) "fresh length" ++
    check (test (.range b es [local_ "different"]) == (true, true, none)) "changed keys" ++
    check (es.isEmpty || test (.range b [] keys) == (true, true, none)) "dropped elements"

private def failures (ks ls : Prelude.KeySet) : List String := Id.run do
  let σ := ctx true
  let some hs := (code true).settle 8 | return ["settle"]
  let some h := hs.lookup head | return ["header"]
  let states := (code true).statesWith hs
  let some st := states.lookup head | return ["state"]
  let [enter, back] := (code true).headerInputs states head | return ["inputs"]
  let store : Store := { acts := [([], 0)], roots := [(m.root, .owned (.emptyMap 0))] }
  let (one, two) := (Sel.entries m ks, Sel.entries m ls)
  let (es, more) := (one.capture [local_ "first"], two.capture [local_ "other"])
  let (r1, r2) := (lengthOf m ks (local_ "first"), lengthOf m ls (local_ "other"))
  let initial : SValuation :=
    { base := fun x => if x == entryVerName "es^" then some (projectRange store one.places)
        else if x == entryVerName "more^" then some (projectRange store two.places) else none
      own := fun x => if x == "&es" then some es else if x == "&more" then some more else none
      place := fun x => some (if x == "es^" || x == "more^" then m else local_ x)
      took := fun _ => none }
  let mut bad := check ((h.summaries.map fun (r, ls) => (r, ls.map (·.root))) ==
      [("r", ["es^", "more^"]), ("chosen", ["es^", "more^"])]) "locations" ++
    check (h.formedIn enter [back] && [enter, back].all h.describesInput) "formation" ++
    check (st.actsFormed (body true)) "body" ++
    check (!st.versionRead "es^" [] && !st.versionRead "more^" []) "whole read"
  let mut v := initial
  -- On entering, then after one, two and three rounds.
  for (input, r, chosen, n) in [(enter, r1, es, ks), (back, r1, more, ks), (back, r2, more, ls), (back, r2, more, ls)] do
    let a : ArrivalAt σ :=
      { store := { store with roots := ((local_ "r").root, r) :: ((local_ "chosen").root, chosen) :: store.roots }
        entry := store, history := [binding "r" r, binding "chosen" chosen], place := v.place, took := v.took }
    v := h.atArrival enter input a v (h.indexValues input v)
    let read := st.perform (.read "held" "r" [])
    let [key] := r.selectors | return ["selector"]
    let afterWrite := fun p =>
      { a with history := a.history.filterMap (ValidityDigest.leave (ValidityDigest.ends (.write p))) }
    let word : EntriesWord := ⟨m, n.keys.length, [key]⟩
    bad := bad ++
      check (NumberChecks.found read (afterWrite (local_ "unrelated")) v "held" [] word) "unrelated write" ++
      check (!NumberChecks.found read (afterWrite key) v "held" [] word) "ended selector" ++
      check (!NumberChecks.found read (afterWrite m) v "held" [] word) "ended map" ++
      savedAs enter h v "r" r ++ savedAs enter h v "chosen" chosen ++
      readAs st v a.store (.owned Ty.u64) "r" r n.keys.length true ++ selectionAt st a v chosen
  return bad

private def sizes : List (Prelude.KeySet × Prelude.KeySet) :=
  [({}, MapMeasures.twoKeys), (MapMeasures.twoKeys, MapMeasures.oneKey), (MapMeasures.oneKey, {}),
   (MapMeasures.twoKeys, MapMeasures.twoKeys), (MapMeasures.twoKeys, ⟨2, 18, [[1], [2]]⟩), ({}, {})]

#eval OwnFixture.expectEq "a length kept while the selection it was taken of is rebound"
  (sizes.map fun (ks, ls) => (failures ks ls).eraseDups) (sizes.map fun _ => [])

-- Without the lengths in the row the same loop reads nothing through `r`.
#eval OwnFixture.expectEq "a length no row observes" ((do
  let hs ← (code false).settle 8
  let st ← ((code false).statesWith hs).lookup head
  return (st.actsFormed ((body false).take 1), st.actsFormed ((body false).take 2))) : Option (Bool × Bool))
  (some (true, false))

end Chosen

/-! ## Two places below one root

```
struct State { users: ConcurrentHashMap<u8>; other: ConcurrentHashMap<u8>; hits: u64; maps: Array<ConcurrentHashMap<u8>, 2>;
               misses: u64; wide: ConcurrentHashMap<u64>; }

let r = &before^.len;                    // before = &s.users[..]
loop { let seen = r^; set r = &aside^.len; }   // aside = &s.other[..]
```

`users` and `other` are two shapes, so the header describes `r` by the cover of
their common prefix `s`, as it does two fields `s.left` and `s.right`
(`SummaryCover.lean`), and `r` still names one place each round [REF-1]. One
map selected twice, and two elements of one array of maps, are one shape. No
write reaches a length [TYPE-2], so neither `set r^ = 5` nor a call that writes
its argument is formed where `r` may be one, and both are where every place `r`
may name is an ordinary field. -/

namespace Below

private def σ : StateSetting :=
  let decl : Decl := { fields := [{ name := "users", ty := table }, { name := "other", ty := table },
    { name := "hits", ty := Ty.u64 }, { name := "maps", ty := Ty.prelude "Array" [table] [.lit 2] },
    { name := "misses", ty := Ty.u64 }, { name := "wide", ty := Ty.prelude "ConcurrentHashMap" [Ty.u64] }] }
  { ({ ChapterSettingCases.input with inv := Inventory.of [("State", decl)] } : ChapterInput).chapterSetting with
    rowWrites := fun fn => if fn == "put" then [("p", { path := [], selection := .whole })] else [] }

private def value : Owned := .agg false 0 (Parts.ofList [some (.emptyMap 0), some (.emptyMap 0), some (.int 64 false 5),
  some (ChapterSettingCases.storage 2 2 0 [some (.emptyMap 0), some (.emptyMap 0)]), some (.int 64 false 7),
  some (.emptyMap 0)])

/-- What one edge gives `r`: the place `suffix` below what a reference `held`
to `target` names, which is `word` and holds `n`. -/
structure Given where
  target : RefTarget
  held : Held
  ty : σ.Ty
  suffix : SPath
  word : Held
  n : Nat

private def selected (path : SPath) (map : Place) (ks : Prelude.KeySet) (keys : Place) : Given :=
  { target := { cond := [], root := "s", ver := "state", path, capture := .formal .run }
    held := (Sel.entries map ks).capture [keys], ty := view, suffix := len, word := lengthOf map ks keys,
    n := ks.keys.length }

private def users (ks : Prelude.KeySet) := selected [.field "users"] (m.below [0]) ks (local_ "first")
private def other (ks : Prelude.KeySet) := selected [.field "other"] (m.below [1]) ks (local_ "second")
private def usersAgain (ks : Prelude.KeySet) := selected [.field "users"] (m.below [0]) ks (local_ "second")
private def inArray (i : String) (k : Nat) (keys : String) (ks : Prelude.KeySet) :=
  selected [.field "maps", .index i] (m.below [3, Layout.slots, k]) ks (local_ keys)
private def hits : Given :=
  { target := { cond := [], root := "s", ver := "state", path := [.field "hits"] }
    held := .ref (m.below [2]) [], ty := one, suffix := [], word := .ref (m.below [2]) [], n := 5 }

private def misses : Given :=
  { target := { cond := [], root := "s", ver := "state", path := [.field "misses"] }
    held := .ref (m.below [4]) [], ty := one, suffix := [], word := .ref (m.below [4]) [], n := 7 }

/-- `put(held)`, for `fn put(p: &u64) writes(p)`. -/
private def put : CallInfo σ :=
  { callee := "put", refs := [("p", "held")], values := [], result := "out", resultTy := .owned Ty.u64, site := "call"
    ctx := { params := [("p", one)] }
    contract := { params := ["p"], result := "result", requires := [], ensures := [] } }

/-- What fails of the uses of `r` that write: through it, through a reference
formed of all of `r^`, and by a call. -/
private def writesAs (st : State σ) (writable : Bool) : List String :=
  let u64 : σ.Ty := .owned Ty.u64
  let held : List (Act σ) := [.read "held" "r" [], .lit "five" (.int 64 false 5) u64]
  let alias_ : List (Act σ) := held ++ [.refPart "alias" "held" [] one]
  check (st.actsFormed alias_) "alias" ++
  check (st.actsFormed (held ++ [.through "held" [] (.value "five") "written"]) == writable) "write formed" ++
  check (st.actsFormed (alias_ ++ [.through "alias" [] (.value "five") "written"]) == writable) "alias write formed" ++
  check (put.argumentsFormed (st.applyAll held) == writable) "call formed"

/-- What fails of a loop that enters with `a` in `r` and rebinds it to `b`.
`cover` says whether the two are different shapes. -/
private def failures (cover : Bool) (a b : Given) : List String := Id.run do
  let u64 : σ.Ty := .owned Ty.u64
  let base := (((({} : State σ).addNode "state" (.ver .base) (.owned (ChapterSettingCases.ownTy "State"))).setRoot "s" "state"
    |>.addNode "i" (.val .own) u64).addNode "k" (.val .own) u64 |>.addNode "before" (.val (.ref [a.target])) a.ty)
    |>.addNode "aside" (.val (.ref [b.target])) b.ty
  let enterActs : List (Act σ) := [.refPart "first" "before" a.suffix one, .declare "r" "r" "first" "start r"]
  let body : List (Act σ) := [.read "held" "r" [], .readThrough "seen" "held" [], .refPart "later" "aside" b.suffix one,
    .write "r" [] (.value "later") "next r"]
  let enter := base.applyAll enterActs
  -- Two rounds settle one holder of two locations: the second changes nothing.
  let round := fun (h : HeaderInfo) =>
    let give := fun (st : State σ) ls => ((st.rootVer "r").toList.flatMap (st.locations h.locOf)).foldl joinLoc ls
    { h with summaries := [("r", give ((headerSummaries enter h).applyAll body) (give enter ((h.summaries.lookup "r").getD [])))] }
  let entered : HeaderInfo := { name := "each", writes := [], summaries :=
    [("r", ((enter.rootVer "r").toList.flatMap (enter.locations fun _ => none)).foldl joinLoc [])] }
  let h := round entered
  let st := headerSummaries enter h
  let back := st.applyAll body
  let store : Store := { acts := [([], 0)], roots := [(m.root, .owned value)] }
  let mut v : SValuation :=
    { base := fun x => if x == "state" then some value else none
      own := fun x => if x == "before" then some a.held else if x == "aside" then some b.held
        else if x == "i" then some (number 0) else if x == "k" then some (number 1) else none
      place := fun x => some (if x == "s" then m else local_ x)
      took := fun _ => none }
  let mut bad := check (base.actsFormed enterActs) "borrow" ++
    check ((round h).summaries == h.summaries && (h.summaries.map fun (_, ls) => ls.map fun l => (l.root, l.cover)) ==
      [[("s", cover)]]) "locations" ++
    check (h.describesInput enter) "entering described" ++ check (h.describesInput back) "continuing described" ++
    check (h.formedIn enter [back]) "formation" ++ check (st.actsFormed body) "body" ++
    writesAs st (a.suffix.isEmpty && b.suffix.isEmpty)
  for (input, g) in [(enter, a), (back, b), (back, b)] do
    let at_ : ArrivalAt σ :=
      { store := { store with roots := ((local_ "r").root, g.word) :: store.roots }
        entry := store, history := [binding "r" g.word], place := v.place, took := v.took }
    v := h.atArrival enter input at_ v (h.indexValues input v)
    bad := bad ++ savedAs enter h v "r" g.word ++ readAs st v at_.store u64 "r" g.word g.n (!g.suffix.isEmpty)
  return bad.eraseDups

private def two := MapMeasures.twoKeys
private def single := MapMeasures.oneKey

#eval OwnFixture.expectEq "lengths of one shape"
  [failures false (users two) (usersAgain single), failures false (users {}) (usersAgain two),
   failures false (inArray "i" 0 "first" two) (inArray "k" 1 "second" single),
   failures false (inArray "k" 1 "first" {}) (inArray "i" 0 "second" two)] [[], [], [], []]

-- The harness on two ordinary places, one shape.
#eval OwnFixture.expectEq "an ordinary field" (failures false hits hits) []

#eval OwnFixture.expectEq "two ordinary fields of one state" [failures true hits misses, failures true misses hits] [[], []]

#eval OwnFixture.expectEq "lengths of two maps of one state"
  [failures true (users two) (other single), failures true (users {}) (other two), failures true (other single) (users {})]
  [[], [], []]

#eval OwnFixture.expectEq "a length and an ordinary field of one state"
  [failures true (users two) hits, failures true hits (users {})] [[], []]

/-! A cover of ordinary fields describes no length until one is joined to it,
which changes the mark alone. -/

private def fields : HeaderLoc := { root := "s", steps := [], cover := true }
private def lengths : HeaderLoc := { fields with lengths := true }
private def userLength : HeaderLoc :=
  { root := "s", steps := [.place (.field "users"), .run .entries, .place (.field "len")] }
private def userTarget : RefTarget :=
  { cond := [], root := "s", ver := "state", path := [.field "users"], capture := .element "before" len, entriesLength := true }

#guard joinLoc [fields] userLength == [lengths]
#guard joinLoc [lengths] { root := "s", steps := [.place (.field "hits")] } == [lengths]
#guard !fields.describes userTarget && lengths.describes userTarget
#guard !fields.takesIn userLength && lengths.takesIn userLength && lengths.takesIn lengths && !fields.takesIn lengths

-- The state two parallel members share renames a target and keeps what it says of lengths.
#guard [userTarget, { userTarget with entriesLength := false, lengths := true }].all fun t =>
  !t.writable && ({ node := id, join := id, root := id } : SideNames).target t == t

/-- The locations of what lies at `path` below a selection of entries that a
header saved by a cover. -/
private def belowSaved (path : SPath) (ty : σ.Ty) : List HeaderLoc :=
  let loc := { fields with mode := some .run }
  let run : RefTarget := { cond := [], root := "s", ver := "state", path := [], capture := .saved loc, choice := some "chosen" }
  let st := (((({} : State σ).addNode "state" (.ver .base) (.owned (ChapterSettingCases.ownTy "State"))).setRoot "s" "state"
    |>.addNode "i" (.val .own) (.owned Ty.u64)).addNode "es" (.val (.ref [run])) view).perform (.refPart "part" "es" path ty)
  (st.locations (fun _ => some loc) "part").foldl joinLoc []

#guard belowSaved len one == [lengths]
#guard belowSaved [.index "i"] (MT.ref (.one Ty.u8)) == [fields]

/-! The selection itself is rebound, and each round takes the length of the one the
round began with: `loop { let seen = r^; set r = &chosen^.len; set chosen = aside; }`.
`chosen` names the entries it was formed with at the header too [REF-1, PRE-1]. -/

private def chosenFailures (a b : Given) : List String := Id.run do
  let u64 : σ.Ty := .owned Ty.u64
  let base := ((((({} : State σ).addNode "state" (.ver .base) (.owned (ChapterSettingCases.ownTy "State"))).setRoot "s" "state"
    |>.addNode "i" (.val .own) u64).addNode "k" (.val .own) u64).addNode "before" (.val (.ref [a.target])) a.ty)
    |>.addNode "aside" (.val (.ref [b.target])) b.ty
  let enterActs : List (Act σ) := [.refPart "first" "before" len one, .declare "r" "r" "first" "start r",
    .declare "chosen" "chosen" "before" "start chosen"]
  let body : List (Act σ) := [.read "held" "r" [], .readThrough "seen" "held" [], .read "now" "chosen" [],
    .refPart "later" "now" len one, .write "r" [] (.value "later") "next r", .write "chosen" [] (.value "aside") "next chosen"]
  let enter := base.applyAll enterActs
  let round := fun (h : HeaderInfo) =>
    let join := fun (st : State σ) x ls => ((st.rootVer x).toList.flatMap (st.locations h.locOf)).foldl joinLoc ls
    let back := (headerSummaries enter h).applyAll body
    { h with summaries := h.summaries.map fun (x, ls) => (x, join back x ls) }
  let entered : HeaderInfo := { name := "each", writes := [], summaries := ["r", "chosen"].map fun x =>
    (x, ((enter.rootVer x).toList.flatMap (enter.locations fun _ => none)).foldl joinLoc []) }
  let h := round (round (round entered))
  let st := headerSummaries enter h
  let back := st.applyAll body
  let store : Store := { acts := [([], 0)], roots := [(m.root, .owned value)] }
  let mut v : SValuation :=
    { base := fun x => if x == "state" then some value else none
      own := fun x => if x == "before" then some a.held else if x == "aside" then some b.held
        else if x == "i" then some (number 0) else if x == "k" then some (number 1) else none
      place := fun x => some (if x == "s" then m else local_ x)
      took := fun _ => none }
  let mut bad := check (base.actsFormed enterActs) "borrow" ++ check ((round h).summaries == h.summaries) "settled" ++
    check ([enter, back].all h.describesInput) "described" ++ check (h.formedIn enter [back]) "formation" ++
    check (st.actsFormed body) "body"
  for (input, r, chosen) in [(enter, a, a), (back, a, b), (back, b, b)] do
    let at_ : ArrivalAt σ :=
      { store := { store with roots := ((local_ "r").root, r.word) :: ((local_ "chosen").root, chosen.held) :: store.roots }
        entry := store, history := [binding "r" r.word, binding "chosen" chosen.held], place := v.place, took := v.took }
    v := h.atArrival enter input at_ v (h.indexValues input v)
    bad := bad ++ savedAs enter h v "r" r.word ++ savedAs enter h v "chosen" chosen.held ++
      readAs st v at_.store u64 "r" r.word r.n true
  return bad.eraseDups

#eval OwnFixture.expectEq "a rebound selection of one map"
  [chosenFailures (users {}) (usersAgain {}), chosenFailures (users two) (usersAgain single)] [[], []]
#eval OwnFixture.expectEq "a rebound selection of two maps of one state"
  [chosenFailures (users {}) (other {}), chosenFailures (users two) (other single)] [[], []]
-- An array's elements are one shape with an opaque offset; one of them and a field are two.
#eval OwnFixture.expectEq "a rebound selection of maps in an array"
  [chosenFailures (inArray "i" 0 "first" single) (inArray "k" 1 "second" two),
   chosenFailures (inArray "k" 1 "first" two) (users single), chosenFailures (users single) (inArray "k" 1 "second" two)]
  [[], [], []]

/-- Whether a saved selection of `Entries`, of the maps at `path` or below it,
has an entry or a number at a place, and whether a write names the same place. A write
names an entry through the `Entries` view it was selected by, and no number. -/
private def entryPlaced (path : SPath) (cover : Bool) (p : Place) (view := view) : Bool × Bool :=
  let loc : HeaderLoc := { root := "s", steps := path.shape ++ (if cover then [] else [.run .entries]), mode := some .run, cover }
  let t : RefTarget := { cond := [], root := "s", ver := "state", path, capture := .saved loc, choice := some "chosen" }
  let root : Option σ.Ty := some (.owned (ChapterSettingCases.ownTy "State"))
  let src : RangeSource := ⟨"s", "", none, [loc]⟩
  (t.placed σ loc (some m) none root (some value) ((σ.referent view).bind σ.element) p,
    src.within σ (some m) none (some (.range (m.below [0]).keyedBase [p] [])) (some view) root (some value))

#guard (Sel.entries (m.below [0]) two).places.all fun p =>
  entryPlaced [.field "users"] false p == (true, true) && entryPlaced [] true p == (true, true) &&
    entryPlaced [.field "other"] false p == (false, false)
#guard (Sel.entries (m.below [3, Layout.slots, 1]) two).places.all fun p =>
  entryPlaced [.field "maps", .index "i"] false p == (true, true) && entryPlaced [] true p == (true, true) &&
    entryPlaced [.field "users"] false p == (false, false)
-- Neither a number of the map, the map itself nor an ordinary field is an entry.
#guard [m.below [0, Layout.lengths, 2], m.below [0], m.below [2]].all fun p =>
  [entryPlaced [.field "users"] false p, entryPlaced [] true p] == [(false, false), (false, false)]
-- An entry of a map of another type is none of the selection's [TYPE-2], and a place inside an entry is no entry.
#guard (Sel.entries (m.below [5]) two).places.all fun p =>
  let wide := MT.ref (.one (Ty.prelude "Entries" [Ty.u64]))
  [entryPlaced [.field "wide"] false p wide, entryPlaced [] true p wide] == [(true, true), (true, true)] &&
    [entryPlaced [.field "wide"] false p, entryPlaced [] true p] == [(false, false), (false, false)]
#guard (Sel.entries (m.below [0]) two).places.all fun p =>
  [entryPlaced [.field "users"] false (p.below [0]), entryPlaced [] true (p.below [0])] == [(false, false), (false, false)]

end Below

end SelectedLengthTesting
