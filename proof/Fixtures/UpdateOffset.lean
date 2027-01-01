import Fixtures.ViewsAgree
import Whitefoot.Attempts

/-!
# An offset in the direct borrow after an update take

The borrowed element is in a separate array. Only the choice of the update
target distinguishes the two descriptions. Check the same judgments
available to the proof that a later argument can still be evaluated.
-/

namespace UpdateOffset
open Kernel OwnFixture

/- Isolate chapter 7. An EFF-5 rejection cannot establish that chapter 7
   found an unavailable value while evaluating the second argument. -/
private def laterRules (target src : RPlace T) (byRef : Bool := false)
    (facts : List (Query T) := []) : List String :=
  let b : Body T := {
    locals := [("s", "Box<u64>", .own), ("j", "Box<u64>", .own),
      ("v", "Slots<Box<u64>>", .own), ("a", "Slots<u64>", .own)]
    offsets := #[none, none, some (src, .bare)] }
  let c := ctxAt cells (fun _ q => facts.contains q || q == .ltLen 2 (B "a")) b 0
  let st : AState T := { live := ["s", "j", "v", "a"], scope := ["s", "j", "v", "a"] }
  let p := at_ "a" [.index "Slots<u64>" 2]
  let arg := if byRef then Arg.ref p else Arg.own (bare p)
  let e := Ev.update target 1 [arg] []
  ((evStep c st e).2 ++ laterArgumentRejections c st e).map (·.rule)

#eval expectEq "by-value offset after taking an independent owner or its source"
  (["j", "s"].map fun x => laterRules (B x) (at_ "s" [.field 0])) [[], ["OWN-17"]]

private def slot (i : Sym) := StepR.index "Slots<Box<u64>>" i

/- A possibly equal slot in a by-value operand still has to pass EFF-5.
   Only a reference argument requires chapter 7 to resolve that uncertainty. -/
#eval expectEq "a by-value offset in the same or an unproved slot"
  (([0, 1] : List Sym).map fun i => laterRules (at_ "v" [slot 0]) (at_ "v" [slot i, .field 0]))
  [["OWN-17"], []]

#eval expectEq "a reference offset in an unproved or proved different slot"
  (([[], [.ne 0 1]] : List (List (Query T))).map fun facts =>
    laterRules (at_ "v" [slot 0]) (at_ "v" [slot 1, .field 0]) true facts)
  [["OWN-17"], []]

/- The holder of the array survives an element take. Check the scalar read
   through that holder, including a join with an independent alternative.
   A reference to the element itself instead becomes invalid. -/
private def projected (target src : RPlace T) (borrow joined : Bool) : List String :=
  let b : Body T := {
    locals := [("v", "Slots<Box<u64>>", .own), ("w", "Slots<Box<u64>>", .own),
      ("a", "Slots<u64>", .own), ("r", "Slots<Box<u64>>", .ref),
      ("item", "Box<u64>", .ref), ("h", "Shelves", .own)]
    offsets := #[none, none, some (src, .bare)] }
  let c := ctxAt cells (fun _ q => q == .ltLen 2 (B "a")) b 0
  let st : AState T := { live := ["v", "w", "a", "h"], scope := ["v", "w", "a", "h", "r", "item"] }
  let paths := if joined then [Loc.path (B "w"), .path (B "v")] else [.path (B "v")]
  let st := (st.bindRef "r" paths).bindRef "item" [.path (at_ "v" [slot 0])]
  let p := at_ "a" [.index "Slots<u64>" 2]
  let e := Ev.update target 1 [if borrow then .ref p else .own (bare p)] []
  (laterArgumentRejections c st e).map (·.rule)

#eval expectEq "availability through a surviving ancestor, a join and an invalidated holder"
  ([false, true].map fun borrow =>
    let target := at_ "v" [slot 0]
    let field := via "r" [slot 0, .field 0]
    [projected target field borrow false, projected target field borrow true,
     projected target (via "item" [.field 0]) borrow false,
     projected target (via "r" [.measure Layout.len]) borrow false,
     projected (at_ "h" [.field 0]) (at_ "h" [.field 1, .measure Layout.len]) borrow false,
     projected (at_ "v" [slot 0, .field 0]) field borrow false])
  (List.replicate 2 [["OWN-17"], ["OWN-17"], ["REF-2"], [], [], []])

/- Both references capture the same bounds, on the same or separate owners. -/
private def relativeSource (owner : String) (borrow : Bool) : Bool :=
  let src := via "r" [slot 0, .field 0]
  let b : Body T := { offsets := #[none, none, some (src, .bare)] }
  let c := ctxAt cells (fun _ _ => false) b 0
  let run := fun x => Loc.path (at_ x [.range "Slots<Box<u64>>" 3 4])
  let st := ({} : AState T).bindRef "r" [run "v"] {} true
  let st := st.bindRef "t" [run owner] {} true
  let target := via "t" [slot 0]
  let p := at_ "a" [.index "Slots<u64>" 2]
  updateSourcesLive c st target [if borrow then .ref p else .own (bare p)]

#eval expectEq "the same relative slot is absent in either argument mode"
  ([false, true].map fun borrow => ["w", "v"].map fun x => relativeSource x borrow)
  [[true, false], [true, false]]

/- A read of s.0 can be two selectors deep, or at either end of a range.
   Each case has its own bounds, independent of the choice of target. -/
private def nestedRules (target : String) : List (List String) :=
  let b : Body T := {
    locals := [("s", "Box<u64>", .own), ("j", "Box<u64>", .own), ("a", "Slots<u64>", .own)]
    offsets := #[some (at_ "s" [.field 0], .bare), some (at_ "a" [.index "Slots<u64>" 0], .bare)] }
  let bounds : List (Query T) := [.le 0 2, .le 2 0, .leLen 0 (B "a"), .leLen 2 (B "a"), .ltLen 1 (B "a")]
  let c := ctxAt cells (fun _ q => bounds.contains q) b 0
  let st : AState T := { live := ["s", "j", "a"], scope := ["s", "j", "a"] }
  let index := at_ "a" [.index "Slots<u64>" 1]
  let range := fun lo hi => Arg.ref (at_ "a" [.range "Slots<u64>" lo hi])
  [Arg.own (bare index), .ref index, range 0 2, range 2 0].map fun arg =>
    (laterArgumentRejections c st (.update (B target) 1 [arg] [])).map (·.rule)

#eval expectEq "a nested offset and both endpoints after an update take"
  (["j", "s"].map nestedRules) [List.replicate 4 [], List.replicate 4 ["OWN-17"]]

/- A captured run length has a static attribution but needs only the
   holder on the machine. Its original range is never evaluated again. -/
private def lengthWidths : Nat × Nat × Nat :=
  let src := via "run" [.measure Layout.len]
  let b : Body T := {
    locals := [("run", "Run<u64>", .ref), ("a", "Slots<u64>", .own)]
    offsets := #[some (src, .bare)] }
  let c := ctxAt cells (fun _ _ => false) b 0
  let st := ({} : AState T).bindRef "run" [.path (at_ "pages" [.range "Paged<u64>" 1 2])] {} true
  let p := at_ "a" [.index "Slots<u64>" 0]
  ((resolveAccesses oneRead c st p).length, (resolveAccesses (keyWidths (fun _ => 0)) c st p).length,
    (updateSources c p).length)

#eval expectEq "a captured run length supplies no second storage read" lengthWidths (2, 1, 0)

/- The inner map selector reads the key parameter through its holder.
   Check the walk and effect attribution separately from payload typing. -/
private def keyWalk (widths : ReadWidths) : List (Option Nat) × Nat × Bool × Bool :=
  let entry := at_ "table" [.key 0, .payload 1 0]
  let b : Body T := {
    params := [("k", "Range<u8>", .ref)]
    locals := [("table", "Map<u8>", .own), ("a", "Slots<u64>", .own)]
    syms := [(0, "k")]
    offsets := #[none, some (entry, .bare)] }
  let c := ctxAt cells (fun _ _ => false) b 0
  let st := ({} : AState T).bindRef "k" [.path ⟨.refParam "k", []⟩]
  let reads := resolveAccesses widths c st (at_ "a" [.index "Slots<u64>" 1])
  let key := reads.filterMap fun a => match a.subject with
    | some (.key k) => some k.byte
    | _ => none
  (key, reads.length, reads.all (accessUnderRow c []), reads.all (accessUnderRow c [rowReads "k"]))

#eval expectEq "the inner key needs a declared read and expands in byte order"
  [keyWalk oneRead, keyWalk (keyWidths fun _ => Sparse.index [97, 255])]
  [([none, some 0], 3, false, true), ([none, some 0, some 1], 4, false, true)]

/-- The move ends r. An ordinary assignment still needs to locate its
target, whereas the update located it before evaluating this argument. -/
private def destination (owner : String) (update : Bool) : List String × Nat :=
  let b : Body T := {
    locals := [("s", "Box<u64>", .own), ("j", "Box<u64>", .own),
      ("v", "Slots<Box<u64>>", .own), ("r", "u64", .ref)]
    offsets := #[some (via "r", .bare)] }
  let c := ctxAt cells (fun _ q => q == .ltLen 0 (B "v")) b 0
  let st : AState T := { live := ["s", "j", "v"], scope := ["s", "j", "v", "r"] }
  let st := st.bindRef "r" [.path (at_ "s" [.field 0])]
  let target := at_ "v" [slot 0]
  let arg := mv (B owner)
  let e := if update then Ev.update target 1 [.own arg] [] else .assign target (.leaf arg)
  let errors := (evStep c st e).2 ++ laterArgumentRejections c st e
  let reads := (evAccesses oneRead c st 0 e).filter fun a => a.locs == [bindingLoc "r"]
  (errors.map (·.rule), reads.length)

#eval expectEq "an update saves the selection and an assignment locates it after the move"
  [destination "j" false, destination "s" false, destination "j" true, destination "s" true]
  [([], 1), (["REF-2"], 1), ([], 1), ([], 1)]

private def admitted (target : String) : Bool :=
  let src := at_ "s" [.field 0]
  let b : Body T := {
    locals := [("s", "Box<u64>", .own), ("j", "Box<u64>", .own), ("a", "Slots<u64>", .own)]
    offsets := #[some (src, .bare)] }
  let c := ctxAt cells (fun _ q => q == .ltLen 0 (B "a")) b 0
  let st : AState T := { live := ["s", "j", "a"], scope := ["s", "j", "a"] }
  let arg := Arg.ref (at_ "a" [.index "Slots<u64>" 0])
  let e := Ev.update (B target) 1 [arg] []
  targetConsumed c (B target) && (evStep c st e).2.isEmpty &&
    (laterArgumentRejections c st e).isEmpty && argumentsApart c st e && operandsNamed c st e

#eval expectEq "a direct borrow cannot read a field of an earlier take"
  (["j", "s"].map admitted) [true, false]

/-- Ask about the actual field used as an offset. An answer needs a
covering write and read as well as separate selections at entry. -/
private def parameterSources (covered separate : Bool) : Bool × Bool :=
  let act : ActId := ([], 0)
  let store : Store := {
    roots := [(.binding act "x", .owned (boxed (u 0))), (.binding act "y", .owned (boxed (u 1))),
      (.binding act (entryName "p"), .ref (Place.binding act "x")),
      (.binding act (entryName "q"), .ref (Place.binding act (if separate then "y" else "x")))]
    acts := [act] }
  let b : Body T := {
    params := [("p", "Box<u64>", .ref), ("q", "Box<u64>", .ref)]
    locals := [("a", "Slots<u64>", .own)]
    row := if covered then [rowWrites "p", rowReads "q"] else [rowWrites "p"]
    offsets := #[some (via "q" [.field 0], .bare)] }
  let p : RPlace T := ⟨.refParam "p", []⟩
  let q : RPlace T := ⟨.refParam "q", []⟩
  let st := (({} : AState T).bindRef "p" [.path p]).bindRef "q" [.path q]
  let val := valOf [] act
  let answer := fun (x y : RPlace T) =>
    apartGround cells (fun _ => false) b val store act x y &&
      (Query.apart x y).answerHolds cells val store act
  let c := ctxAt cells (fun _ question => match question with
    | .apart x y => answer x y
    | _ => false) b 0
  (answer p (q.extend [.field 0]),
    updateSourcesLive c st (via "p") [.ref (at_ "a" [.index "Slots<u64>" 0])])

#eval expectEq "parameter separation needs both the covering row and separate targets"
  [parameterSources false true, parameterSources true false, parameterSources true true]
  [(false, false), (false, false), (true, true)]

open ViewsFixture

/- Compare EFF-5 independently of the later-argument judgment. The copied
   element is in a different array from the target. Only its offset can
   conflict, and omitting that offset must break the view agreement. -/
private def comparison (same distinct : Bool) : Bool × Bool × Bool × Bool :=
  let src := at_ "v" [slot (if same then 100 else 101), .field 0]
  let b : Body T := {
    locals := [("v", "Slots<Box<u64>>", .own), ("a", "Slots<u64>", .own)]
    offsets := (Array.replicate 103 none).push (some (src, .bare)) }
  let c := ctxAt cells (fun _ q => distinct && q == .ne 100 101) b 0
  let st : AState T := { live := ["v", "a"], scope := ["v", "a"] }
  let o : OverlapAt T := ⟨cells, c.proves, resolveIn cells b [], []⟩
  let arg := Arg.own (bare (at_ "a" [.index "Slots<u64>" 103]))
  let e := Ev.update (at_ "v" [slot 100]) 1 [arg] []
  let path := own "a" [.index "zero"]
  let read := own "v" [.index (if same then "i" else "j"), .field "0"]
  let copy := CallArg.byValue false (some path) [read] "n"
  let site : CallSite := { callee := "keep", args := [moveArg (own "v" [.index "i"]), copy] }
  let callee := bnd [valP "old" "Box<u64>", valP "seen" "u64"] [] ["Box<u64>"]
  (o.sameOffsets b st arg copy, o.sameOffsets b st arg (copyArg path),
    accessesApart callee o site, argumentsApart c st e)

#eval expectEq "a by-value selector participates in the call at its argument"
  [comparison true false, comparison false false, comparison false true]
  [(true, false, false, false), (true, false, false, false), (true, false, true, true)]

/-- The index is read when the borrow is formed. A write by the
callee happens afterwards. A by-value selector joins the comparison. -/
private def beforeWrite (borrow : Bool) : Bool × Bool :=
  let b : Body T := {
    locals := [("s", "Box<u64>", .own), ("a", "Slots<u64>", .own)]
    offsets := (Array.replicate 103 none).push (some (at_ "s" [.field 0], .bare)) }
  let o : OverlapAt T := ⟨cells, fun _ => false, resolveIn cells b [], []⟩
  let p := at_ "a" [.index "Slots<u64>" 103]
  let path := own "a" [.index "zero"]
  let arg := if borrow then Arg.ref p else Arg.own (bare p)
  let actual := if borrow then CallArg.ref [path]
    else .byValue false (some path) [own "s" [.field "0"]] "n"
  let site : CallSite := { callee := "use", args := [actual, .ref [own "s"]] }
  let first := if borrow then refP "seen" "u64" else valP "seen" "u64"
  let callee := bnd [first, refP "out" "Box<u64>"] [Probe.Calls.ent .writes "out" []]
  (o.sameArg {} arg actual && o.sameOffsets b {} arg actual, accessesApart callee o site)

#eval expectEq "only by-value offsets join the comparison against a later callee write"
  [beforeWrite true, beforeWrite false] [(true, true), (true, false)]

/-- Omitting the inner binding or key would hide a conflict with
the second argument. Compare the incomplete and complete call views
separately from the EFF-5 verdict on each one. -/
private def nestedComparison (key : Bool) : Bool × Bool × Bool × Bool × Bool :=
  let src := if key then at_ "table" [.key 100, .payload 1 0]
    else at_ "b" [.index "Slots<u64>" 100]
  let b : Body T := {
    locals := [("a", "Slots<u64>", .own), ("b", "Slots<u64>", .own),
      ("table", "Map<u8>", .own), ("i", "u64", .own), ("j", "u64", .own),
      ("k", "Range<u8>", .ref), ("bytes", "Slots<u8>", .own), ("other", "Slots<u8>", .own)]
    syms := [(100, if key then "k" else "i")]
    offsets := (Array.replicate 103 none).push (some (src, .bare)) }
  let st := ({} : AState T).bindRef "k" [.path (at_ "bytes" [.range "Slots<u8>" 103 104])]
  let inner := if key then own "table" [.index "key", .payload "1" "0"] else own "b" [.index "i"]
  -- The fixture resolver normally treats every named index as an integer.
  let locate := fun p => if key && p == inner then some (Loc.path src) else resolveIn cells b [] p
  let o : OverlapAt T := ⟨cells, fun _ => false, locate, []⟩
  let arg := Arg.own (bare (at_ "a" [.index "Slots<u64>" 103]))
  let input := if key then own "bytes" [.range "zero" "one"] else own "i"
  let actual := fun offsets => CallArg.byValue false (some (own "a" [.index "zero"])) offsets "n"
  let missing := actual [inner]
  let complete := actual [inner, input]
  let callee := if key then bnd [valP "n" "u64", valP "owner" "Slots<u8>"] []
    else bnd [valP "n" "u64", refP "cursor" "u64"] [Probe.Calls.ent .writes "cursor" []]
  let compareAt := fun first second =>
    let arg2 := if key then moveArg (own second) else CallArg.ref [own second]
    accessesApart callee o { callee := "g", args := [first, arg2] }
  let conflict := if key then "bytes" else "i"
  (o.sameOffsets b st arg missing, o.sameOffsets b st arg complete,
    compareAt missing conflict, compareAt complete conflict, compareAt complete (if key then "other" else "j"))

#eval expectEq "each value argument names its nested binding and key bytes"
  ([false, true].map nestedComparison)
  (List.replicate 2 (false, true, true, false, true))

end UpdateOffset
