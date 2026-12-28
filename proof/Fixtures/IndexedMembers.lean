import Fixtures.AccumulatedPlaces

/-! # Lengths and reads outside an indexed accumulation [OWN-7, PAR-2, PAR-4] -/

namespace IndexedMembers

open Kernel DerivedSites AccumulatedPlaces

/-- The loop of `reduce` follows the construction of its target array. -/
def reduction (id root steps : String) : IO Accepted := do
  let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/par2-{id}.wf"
  let src := readSource (.node "program" (judgedItems (bytes.toList.map (·.toNat))))
  unless (src.fn? "reduce").isSome do throw <| IO.userError s!"{id}: missing reduce"
  return { name := id, source := src, fn := "reduce", first := [1], cells := [(below root 0 steps, "+wrap u64")] }

/-- Only the first element is observed. Adding one to the guarded index
keeps each update off that element, even in another iteration. -/
def observing (offset : Nat) : Source :=
  histogramWith ["    if k < 3_u64 {", s!"      let j = k + {offset}_u64;",
    "      set h[j] = h[j] +wrap 1_u64;", "      set a[i] = h[0_u64];", "    }"]

/-- The observed value supplies the operand. With offset one, the four
updates must leave [5, 5, 5, 10], even when run on private copies. -/
def addingFirst (offset : Nat) : Source :=
  mainOf (subscripts ++ ["  set h[0_u64] = 5_u64;"] ++
    guarded ["    if k < 3_u64 {", s!"      let j = k + {offset}_u64;",
      "      set h[j] = h[j] +wrap h[0_u64];", "    }"])

/-- Each iteration can assign its own low slot. Extending the assignment
to index two makes it overlap a possible accumulation by another member. -/
def ordinaryWrite (limit : Nat) : Source :=
  histogram ["    if 1_u64 < k {", "      set h[k] = h[k] +wrap 1_u64;", "    }",
    s!"    if i < {limit}_u64 " ++ "{", "      set h[i] = i;", "    }"]

/-- A second target can put the independently observed key back in
the family. The first update alone cannot reach it. -/
def twoTargets (second : Nat) : Source :=
  histogramWith ["    if k < 3_u64 {", "      let j = k + 1_u64;",
    "      set h[j] = h[j] +wrap 1_u64;", "    }",
    s!"    set h[{second}_u64] = h[{second}_u64] +wrap 1_u64;", "    set a[i] = h[0_u64];"]

/-- The guard proves a nonliteral lower bound. The operand is in the
same record field at a different index. With zero allowed the very same
iteration can both use and accumulate that field. -/
def separatedField (positive : Bool) : Source :=
  let guardLine := if positive then "    if 0_u64 < k {" else "    if 0_u64 <= k {"
  tallies [guardLine, "      set h[k].count = h[k].count +wrap h[0_u64].count;", "    }"]

/-- The earlier count and the reassigned binding are different values. -/
def changedCount : Source :=
  programOf (["fn reduce(n: u64) -> result: unit pure {",
    "  let h = box_array_filled::<u64>(count: n, value: 5_u64);",
    "  set n = 1_u64;"] ++ times 2 ["    if 0_u64 < n {",
      "      set h.inner[0_u64] = h.inner[0_u64] +wrap 1_u64;", "    }"] ++ ["  return unit;", "}"])

/-- The second field is writable and its name gives it no special meaning. -/
def namedLength : Source :=
  mainWith ["struct Counter {", "  initial: u64;", "  len: u64;", "}"]
    ("  let c = Counter(initial: 1_u64, len: 2_u64);" ::
      times 4 ["    set c.len = c.len +wrap c.initial;"])

/-- Each of the three suffixes has the same spelling but a different base. -/
def lengthKinds : Bool := Id.run do
  let src := mainWith ["struct Counter {", "  initial: u64;", "  len: u64;", "}"]
    [array "a" 4, "  let r = &a[1_u64..3_u64];", "  let c = Counter(initial: 1_u64, len: 9_u64);",
     "  let n = a.len;", "  let m = r^.len;", "  let k = c.len;"]
  let some f := src.fn? "main" | return false
  let suffix := fun (i : Nat) => (stmtAt f.body [i]).bind fun s =>
    s.stmt.own.findSome? fun t => if t.prod == "place" then (namedLast? t).map Prod.snd else none
  let some a := suffix 3 | return false
  let some r := suffix 4 | return false
  let some c := suffix 5 | return false
  match DerivedSites.params.measure src a, DerivedSites.params.measure src r, DerivedSites.params.measure src c with
  | some (.word [i]), some .elements, none => return i == Layout.len && DerivedSites.params.step src c == some 1
  | _, _, _ => return false

#guard lengthKinds

/-- Isolate the intervening write from the reading of Box and its length. -/
def intervening (bucket : Nat) (repeatWrite : Bool := true) : Source :=
  let increment := "    set h[1_u64] = h[1_u64] +wrap 1_u64;"
  mainOf (array "h" 4 :: times 4 ([s!"    let bucket = {bucket}_u64;",
    "    let amount = 1_u64;", increment, "    let updated = h[bucket] +wrap amount;"] ++
    (if repeatWrite then [increment] else []) ++ ["    set h[bucket] = updated;"]))

/-- Only the count passed to the constructor can prove the index in bounds. -/
def byCount (guardedIndex : Bool) : Source :=
  let update := "    set cells.inner[0_u64] = cells.inner[0_u64] +wrap 1_u64;"
  let body := if guardedIndex then ["    if 0_u64 < n {", update, "    }"] else [update]
  programOf (["fn reduce(n: u64) -> result: unit pure {",
    "  let cells = box_array_filled::<u64>(count: n, value: 0_u64);"] ++
    times 2 body ++ ["  return unit;", "}"])

/-- Change exactly one occurrence in an existing case to make its control. -/
def control (id before after : String) : IO Source := do
  let source ← IO.FS.readFile s!"../tests/conformance/cases/par2-{id}.wf"
  let [a, b] := source.splitOn before | throw <| IO.userError s!"{id}: expected one occurrence of {before}"
  return readSource (.node "program" (judgedItems ((a ++ after ++ b).toUTF8.toList.map (·.toNat))))

/-- The private family must include all three possible buckets and must
leave the operand in the original array. The two initializations are a
separate site. Removing the loop must fail even when they overlap. -/
def operandRuns : List String :=
  let a : Accepted := { name := "operand outside the accumulated range", source := addingFirst 1,
                        first := [6], watch := bins [5, 5, 5, 10] }
  let check : MemberProbe.LoopCheck := {
    fn := a.fn
    pos := a.first
    count := 4
    cells := fun act cs => a.listed act cs && cs.all fun c => c.elements.any fun e =>
      !e.takes 0 && e.takes 1 && e.takes 2 && e.takes 3 }
  let p : MemberProbe.Program := { name := a.name, source := a.source, watch := [a.watch], loopCheck := some check }
  let rest := p.code.sites.filter fun s => !(s.fn == a.fn && s.first == a.first && s.form == .loop)
  let control := MemberProbe.wrong { p with sites := some rest }
  MemberProbe.wrong { p with sites := some (loopCode a.source a.fn a.first).sites } ++
    (if !rest.isEmpty && control.any (·.endsWith "wrong loop members") then []
     else ["removing the loop must fail the launch check"])

/-- Until #2190 supplies the remainder bound, only the read and write of
counts[e] may fail. The separate read of counts[3] must remain resolved. -/
def missingRemainderBound (a : Accepted) : Bool := Id.run do
  let prm := DerivedSites.params
  let s : SourceSite := { fn := a.fn, first := a.first, form := .loop }
  let some f := a.source.fn? a.fn | return false
  let some [(member, false)] := s.members prm a.source | return false
  let m := SoloMember.iteration a.first
  let code := soloCode prm a.source f [m]
  let failures := (subscriptRejections code (siteDerivationFor a.source code)).filter fun x => m.holds f.name x.point
  let bounds := failures.filterMap fun x => match x.fault with
    | .obligation _ => some x.point.pos
    | _ => none
  return member.accesses.all (·.place.isSome) &&
    (s.cells prm a.source).map (fun c => (told c, c.how.key)) == a.cells &&
    (m.unproved prm a.source f code).length == 2 &&
    bounds.length == 2 && bounds.contains [1, 0, 1] && bounds.contains [1, 0, 4] &&
    !sitePermitted prm a.source s

#eval show IO Unit from do
  let boxed ← reduction "pos-indexed-add-wrap" "cells" ".0[0]"
  let guardedBox ← reduction "pos-indexed-measures" "cells" ".0[*]"
  let copied ← reduction "neg-indexed-copied-cell-root-read" "counts" "[*]"
  let guardedCopy := (← IO.FS.readFile s!"../tests/conformance/cases/par2-{copied.name}.wf")
    |>.replace "    let old = counts[e];" "    if e < 2_u64 { let old = counts[e];"
    |>.replace "    set counts[e] = next;" "    set counts[e] = next; }"
  let guardedSource := readSource (.node "program" (judgedItems (guardedCopy.toUTF8.toList.map (·.toNat))))
  let temporary ← reduction "neg-indexed-temporary-root-write" "cells" ".0[*]"
  let same ← control temporary.name "let bucket = 0_u64;" "let bucket = 1_u64;"
  let helper ← reduction "pos-indexed-helper-call" "filters" ".0[*]"
  let call := "mark(flags: &filters, span: 2_u64, bits: 3_u8);"
  let caller ← control helper.name call ("if 0_u64 < filters.inner.len { " ++ call ++ " }")
  let cases : List Accepted := [
    { name := "ordinary writes below the targets", source := ordinaryWrite 2 },
    { name := "temporary without an intervening write", source := intervening 0 false, first := [1] },
    { name := "temporary across a disjoint write", source := intervening 0, first := [1] },
    { name := "writable field named len", source := namedLength, first := [1],
      cells := [(below "c" 0 ".1", "+wrap u64")] },
    { name := "field operand below the guarded index", source := separatedField true, first := [6],
      cells := [(below "h" 1 "[*].0", "+wrap u64")] },
    { name := "both targets miss zero", source := twoTargets 3, first := [6] },
    temporary, { helper with cells := [(below "filters" 0 ".0[*]", "ior u8")] },
    { name := "bound from constructor count", source := byCount true, fn := "reduce", first := [1],
      cells := [(below "cells" 0 ".0[0]", "+wrap u64")] },
    { name := "operand outside the accumulated range", source := addingFirst 1, first := [6] },
    boxed, guardedBox, { copied with name := "explicit bound on remainder", source := guardedSource },
    { name := "fixed array length", source := histogram ["    if k < h.len {", "  " ++ AccumulatedPlaces.addOne, "    }"] },
    { name := "read before the accumulated range", source := observing 1, first := [6] }]
  let clashes : List Refused := [
    { name := "ordinary write reaches a target", source := ordinaryWrite 3 },
    { name := "field operand at a possible target", source := separatedField false, first := [6] },
    { name := "second target reaches zero", source := twoTargets 0, first := [6] },
    { name := "temporary across a write of its element", source := intervening 1, first := [1] },
    { name := "boxed temporary across a write of its element", source := same, fn := "reduce", first := [1] },
    { name := "caller reads inside the declared write", source := caller, fn := "reduce", first := [1] },
    { name := "operand in the accumulated range", source := addingFirst 0, first := [6] },
    { name := "read in the accumulated range", source := observing 0, first := [6] }]
  let unguarded := byCount false
  let loop : SourceSite := { fn := "reduce", first := [1], form := .loop }
  let boundRefused := (unguarded.fn? "reduce").any fun f =>
    let code := soloCode DerivedSites.params unguarded f [.iteration [1]]
    (subscriptRejections code (siteDerivationFor unguarded code)).any fun x =>
      x.point.pos == [1, 0, 0] && match x.fault with
        | .obligation _ => true
        | _ => false
  let missingBound := boundRefused && match loop.members DerivedSites.params unguarded with
    | some [(m, false)] => m.accesses.all (·.place.isSome) && !sitePermitted DerivedSites.params unguarded loop
    | _ => false
  let changed : SourceSite := { fn := "reduce", first := [2], form := .loop }
  let countDetached := match changed.members DerivedSites.params changedCount with
    | some [(m, false)] => m.accesses.all (·.place.isSome) && !sitePermitted DerivedSites.params changedCount changed
    | _ => false
  let failures := cases.filterMap fun a => (Accepted.problem a).map fun problem =>
    match a.source.fn? a.fn with
    | none => problem
    | some f =>
      let m := SoloMember.iteration a.first
      let c := MemberCtx.of DerivedSites.params a.source f [] m
      let missing := (c.accesses.filter fun x => x.place.isNone).length
      let owes := m.unproved DerivedSites.params a.source f (soloCode DerivedSites.params a.source f [m])
      s!"{problem}, unresolved {missing}, obligations {owes}"
  let problems := failures ++ clashes.filterMap Refused.problem ++
    (if missingRemainderBound copied then [] else ["expected only the two counts[e] bounds to remain unproved"]) ++
    (if countDetached then [] else ["a new count cannot justify an old array bound"]) ++
    (if missingBound then [] else ["the unguarded index needs a bound on the constructor count"])
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

#eval show IO Unit from do
  unless operandRuns.isEmpty do throw <| IO.userError ("\n".intercalate operandRuns)

end IndexedMembers
