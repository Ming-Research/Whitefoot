import Fixtures.StateJudgments
import Whitefoot.DescribeProof.SelectedVersions

/-!
# Joins and invariants met between two statements [STATE-4, STATE-5, REL-3]

One step of a function may pass several joins, loop headers and invariant
statements. Each invariant reads the state of the joins before it. The expected
verdicts are those of the rules, and `whitefootc --check` gives the same for
every program here. `problems` runs `main`, whose calls take each way through
`work`, and compares every arrival with the state there.
-/

namespace JoinReadsTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

/-- What differs from the refusals expected, and each transfer not formed. -/
private def judged (what text : String) (expected : Refusals) : List String :=
  match treeOf text with
  | none => [s!"{what}: no tree"]
  | some tree =>
    let got := refusalsOf (declaredParams tree none) (readSource tree) (symOf tree) srcDerives
    unfinished what text ++ if got == expected then [] else [s!"{what}: {reprStr got}"]

/-- A false neighbour of an accepted program. The text must change. -/
private def altered (what text old new : String) (expected : Refusals := { invariant := 1 }) : List String :=
  let changed := text.replace old new
  if changed == text then [s!"{what}: nothing replaced"] else judged what changed expected

private def report (bad : List String) : IO Unit := do
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- Three nested joins end at one statement, with invariants after each. -/
private def levels : String := "fn work(a: u64, b: u64, c: u64) -> r: u64 pure {
  let x = 0_u64;
  if a == 1_u64 {
    if b == 1_u64 {
      if c == 1_u64 {
        set x = 1_u64;
      } else {
        set x = 2_u64;
      }
      invariant inner: x <= 2_u64;
    } else {
      set x = 3_u64;
    }
    invariant middle: 1_u64 <= x;
    invariant top: x <= 3_u64;
  }
  invariant outer: x <= 3_u64;
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 1_u64, c: 1_u64);
  let r1 = work(a: 1_u64, b: 1_u64, c: 0_u64);
  let r2 = work(a: 1_u64, b: 0_u64, c: 0_u64);
  let r3 = work(a: 0_u64, b: 0_u64, c: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "levels" levels {} ++
  problems "levels" levels ++
  altered "levels middle" levels
    "    invariant top: x <= 3_u64;"
    "    invariant top: x <= 2_u64;")

/-- A local of each block is read just before it leaves scope. -/
private def scopes : String := "fn work(a: u64, b: u64, c: u64) -> r: u64 pure {
  let x = 4_u64;
  if a == 1_u64 {
    let p = 1_u64;
    if b == 1_u64 {
      let q = 2_u64;
      if c == 1_u64 {
        let s = 3_u64;
        set q = s;
      }
      invariant near: 2_u64 <= q;
      invariant again: q <= 3_u64;
    }
    invariant mid: p == 1_u64;
  }
  invariant far: x == 4_u64;
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 1_u64, c: 1_u64);
  let r1 = work(a: 1_u64, b: 1_u64, c: 0_u64);
  let r2 = work(a: 1_u64, b: 0_u64, c: 0_u64);
  let r3 = work(a: 0_u64, b: 0_u64, c: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "scopes" scopes {} ++
  problems "scopes" scopes ++
  altered "scopes near" scopes
    "      invariant near: 2_u64 <= q;"
    "      invariant near: 3_u64 <= q;")

/-- The back edges pass an inner join and two invariants, or continue directly. -/
private def rounds : String := "fn work(a: u64, b: u64) -> r: u64 pure {
  let x = 0_u64;
  for (
    i in 0_u64..4_u64,
    invariant kept: x <= 2_u64
  ) {
    invariant first: x <= 2_u64;
    if i == a {
      set x = 1_u64;
      continue;
    }
    if i == b {
      if x == 0_u64 {
        set x = 1_u64;
      } else {
        set x = 2_u64;
      }
      invariant inner: 1_u64 <= x;
    }
    invariant last: x <= 2_u64;
  }
  invariant after: x <= 2_u64;
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 0_u64, b: 2_u64);
  let r1 = work(a: 3_u64, b: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "rounds" rounds {} ++
  problems "rounds" rounds ++
  altered "rounds last" rounds
    "    invariant last: x <= 2_u64;"
    "    invariant last: 1_u64 <= x;")

/-- A loop left in three ways, then invariants before a test and before the outer round. -/
private def leaving : String := "fn work(a: u64, b: u64) -> r: u64 pure {
  let x = 0_u64;
  let n = 0_u64;
  for (
    i in 0_u64..2_u64,
    invariant start: x <= 1_u64
  ) {
    for (
      j in 0_u64..3_u64,
      invariant low: x <= 1_u64
    ) {
      if j == a {
        set x = 1_u64;
        break;
      }
      if j == b {
        break;
      }
    }
    invariant left: x <= 1_u64;
    if i == b {
      set n = x;
    } else {
      set n = 1_u64;
    }
    invariant round: n <= 1_u64;
    set x = 0_u64;
  }
  return n;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 5_u64);
  let r1 = work(a: 5_u64, b: 1_u64);
  let r2 = work(a: 5_u64, b: 5_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "leaving" leaving {} ++
  altered "leaving early" leaving
    "    invariant left: x <= 1_u64;"
    "    invariant left: x == 0_u64;")

/-- The ways out of an inner loop meet at an invariant and then go round the outer loop. -/
private def nestedExits : String := "fn work(a: u64, b: u64) -> r: u64 pure {
  let x = 0_u64;
  for (
    i in 0_u64..2_u64,
    invariant start: x <= 2_u64
  ) {
    if i == a {
      for (
        j in 0_u64..2_u64,
        invariant low: x <= 2_u64
      ) {
        if j == b {
          set x = 2_u64;
          break;
        }
      }
      invariant left: x <= 2_u64;
    }
  }
  invariant after: x <= 2_u64;
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 0_u64, b: 1_u64);
  let r1 = work(a: 1_u64, b: 5_u64);
  let r2 = work(a: 5_u64, b: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "nested exits" nestedExits {} ++
  problems "nested exits" nestedExits)

/-- The edges that meet begin where calls return. -/
private def calls : String := "fn cap(v: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
} {
  if v <= 5_u64 {
    return v;
  }
  return 5_u64;
}

fn work(a: u64, b: u64) -> r: u64 pure {
  let x = 9_u64;
  if a == 1_u64 {
    if b == 1_u64 {
      set x = cap(v: a);
    } else {
      set x = cap(v: 8_u64);
    }
    invariant inner: x <= 5_u64;
  } else {
    set x = cap(v: b);
  }
  invariant outer: x <= 5_u64;
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 1_u64);
  let r1 = work(a: 1_u64, b: 0_u64);
  let r2 = work(a: 0_u64, b: 7_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "calls" calls {} ++
  problems "calls" calls ++
  altered "calls inner" calls
    "    invariant inner: x <= 5_u64;"
    "    invariant inner: x <= 4_u64;")

/-- A match in an arm of a match, an arm with no statement on each level. -/
private def arms : String := "enum Way {
  Near(gap: u64);
  Far(span: u64);
  Lost();
}

fn way(a: u64) -> made: Way pure {
  if a == 0_u64 {
    return Way::Lost();
  }
  if a == 1_u64 {
    return Way::Near(gap: 4_u64);
  }
  return Way::Far(span: a);
}

fn work(a: u64, b: u64) -> r: u64 pure {
  let w = way(a: a);
  let u = way(a: b);
  let x = 0_u64;
  match w {
    Near(gap: g) => {
      match u {
        Near(gap: h) => {
          set x = 1_u64;
        }
        Far(span: h) => {
          set x = 2_u64;
        }
        Lost() => {
        }
      }
      invariant inner: x <= 2_u64;
      invariant near: w is Near;
    }
    Far(span: h) => {
      set x = 3_u64;
    }
    Lost() => {
    }
  }
  invariant outer: x <= 3_u64;
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 1_u64);
  let r1 = work(a: 1_u64, b: 2_u64);
  let r2 = work(a: 1_u64, b: 0_u64);
  let r3 = work(a: 2_u64, b: 0_u64);
  let r4 = work(a: 0_u64, b: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "arms" arms {} ++
  problems "arms" arms ++
  altered "arms outer" arms
    "  invariant outer: x <= 3_u64;"
    "  invariant outer: w is Near;")

/-- A whole copy and a copy of one field give the field one value. -/
private def sameField : String := "struct Pair {
  left: u64;
  right: u64;
}

fn work(a: u64, b: u64) -> r: u64 pure {
  let s = Pair(left: a, right: b);
  let t = Pair(left: b, right: b);
  if a == 1_u64 {
    set t = s;
  } else {
    set t.left = s.left;
  }
  invariant low: t.left <= s.left;
  invariant high: s.left <= t.left;
  invariant other: t.right == b;
  let e = t.left;
  return e;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 2_u64);
  let r1 = work(a: 2_u64, b: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "same field" sameField {} ++
  problems "same field" sameField ++
  altered "same field right" sameField
    "  invariant other: t.right == b;"
    "  invariant other: t.right == a;")

/-- The invariant reads through a reference that the inner join chose, before a write through it. -/
private def rebound : String := "struct Pair {
  left: u64;
  right: u64;
}

fn work(a: u64, b: u64) -> r: u64 pure {
  let s = Pair(left: 1_u64, right: 2_u64);
  let q = &s.left;
  if a == 1_u64 {
    if b == 1_u64 {
      set q = &s.right;
    }
    invariant inner: q^ <= 2_u64;
    set q^ = 5_u64;
  }
  invariant outer: q^ <= 5_u64;
  if a == 0_u64 {
    invariant kept: s.right == 2_u64;
  }
  let e = q^;
  return e;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64, b: 1_u64);
  let r1 = work(a: 1_u64, b: 0_u64);
  let r2 = work(a: 0_u64, b: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "rebound" rebound {} ++
  problems "rebound" rebound ++
  altered "rebound inner" rebound
    "    invariant inner: q^ <= 2_u64;"
    "    invariant inner: q^ == 1_u64;")

/-- A truth value given on three ways, two of which meet before an outer invariant. -/
private def boolThree : String := "fn work(i: Bool, b: Bool, c: Bool) -> r: Bool pure {
  let x = i;
  if b {
    if c {
      set x = c;
      set x = i;
    } else {
      set x = i;
    }
    if i {
      invariant copied: x is True;
    }
  }
  if i {
    invariant kept: x is True;
  } else {
    invariant other: x is False;
  }
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "bool three" boolThree {} ++
  altered "bool three differ" boolThree
    "    } else {\n      set x = i;"
    "    } else {\n      set x = b;")

/-- The name p is reassigned, but saved continues to select its original
referent at a local invariant and on both visits through the loop body. -/
private def savedAlias := "fn probe(p: &u64) -> result: u64 reads(p) {
  let saved = &p^;
  let one = 1_u64;
  set p = &one;
  invariant kept: saved^ == saved^;
  for (
    i in 0_u64..2_u64,
    invariant again: saved^ == saved^
  ) {
    let seen = saved^;
  }
  return saved^;
}

fn main() -> status: std::process::ExitStatus pure {
  let five = 5_u64;
  let answer = probe(p: &five);
  return std::process::exit_status(code: 0_u8);
}
"

/-- Check the guards of ClauseSelections and SelectsRoot on the state
before the clause is read, including the intermediate header state. -/
private def aliasRead {σ : StateSetting} (s : State σ) (names : List String) (uses : List ReadUse) :
    List String := Id.run do
  let m := (s.valuesFor names (fun _ => none) (some uses)).2
  unless uses.any (fun u => u.root == "saved" && u.selection == some false &&
      (u.mapped m).isSome && (m.length u.root).isNone) do
    return ["no mapped selection of saved without a length"]
  let some holder := s.names.lookup "saved" | return ["no saved binding"]
  let some ver := s.rootVer holder | return ["no saved version"]
  let [t] := s.targetsOf s.nodes.length ver | return ["saved has no unique target"]
  unless t.path.isEmpty && t.root == referentName "p" do return ["saved lost its original target"]
  let some d := s.formal? t.root | return ["no formal"]
  unless d.parameter == "p" && d.mode.isNone && d.writes.isEmpty do return ["wrong formal or writes"]
  unless (s.rootVer t.root).isSome && s.rootVer "p" != some (entryVerName "p") do
    return ["missing referent or unchanged parameter"]
  return []

private def aliasChecks (text : String) : List String := Id.run do
  let some tree := treeOf text | return ["no alias tree"]
  let some f := (readSource tree).fns.find? (·.name == "probe") | return ["no probe"]
  unless rebindsRoot f (fnPositions f) "p" do return ["no reassignment"]
  let c := symOf tree
  let states := Kernel.statesOf c srcDerives
  let mut found := []
  let mut bad := []
  for q in SymCode.order c do
    if q.fn != f.name then continue
    match SymCode.into c q with
    | .invariant p acts inv _ =>
      let some st := states.lookup p | return ["no invariant predecessor"]
      let a := st.applyAll acts
      let some r := a.names.lookup "saved" | return ["no alias at invariant"]
      unless (referentAt f q.pos r).isNone && (referentAt f q.pos "p").isNone do
        return ["source follows a rebound parameter"]
      found := "local" :: found
      bad := bad ++ (aliasRead a (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses).map ("local " ++ ·)
    | .header p acts h =>
      let some st := states.lookup p | return ["no header predecessor"]
      if (SymCode.nextInputs c q).isEmpty then return ["no back edge"]
      let a := headerValues _ srcDerives (st.applyAll acts) h
      found := "header" :: found
      bad := bad ++ (aliasRead a (h.stated.flatMap Stated.names).eraseDups
        (h.stated.flatMap Stated.readUses)).map ("header " ++ ·)
    | _ => pure ()
  unless found.contains "local" && found.contains "header" do return ["missing clause"]
  let visits := (machines { source := readSource tree, params := DeclaredPlaces.params }).filter fun m =>
    m.strands.any fun strand => strand.frames.head?.any fun frame =>
      frame.point.fn == f.name && frame.point.pos == [4, 0, 0]
  unless visits.length == 2 do return [s!"loop body visited {visits.length} times"]
  return bad

#eval report (judged "saved alias" savedAlias {} ++ problems "saved alias" savedAlias ++
  aliasChecks savedAlias ++ if endHolds savedAlias "answer" [1] 5 then [] else ["saved did not return five"])

/-- The reassigned parameter ends with the block of its new referent. The
invariant still reads the original referent through saved. -/
private def endedParameter := "fn probe(p: &u64, a: u64) -> result: u64 reads(p) {
  let saved = &p^;
  if a == 1_u64 {
    let one = 1_u64;
    set p = &one;
  }
  invariant kept: saved^ == saved^;
  return saved^;
}

fn main() -> status: std::process::ExitStatus pure {
  let five = 5_u64;
  let answer = probe(p: &five, a: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"

/-- At the statement after the invariant the parameter names no valid
referent, and saved does. -/
private def endedChecks (text : String) : List String := Id.run do
  let some tree := treeOf text | return ["no tree"]
  let c := symOf tree
  let states := Kernel.statesOf c srcDerives
  let mut found := false
  let mut bad := []
  for q in SymCode.order c do
    if q.fn != "probe" then continue
    match SymCode.into c q with
    | .invariant p acts inv _ =>
      let some st := states.lookup p | return ["no invariant predecessor"]
      found := true
      bad := bad ++ aliasRead (st.applyAll acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
    | _ => pure ()
  unless found do return ["no invariant"]
  let after := (machines { source := readSource tree, params := DeclaredPlaces.params }).filterMap fun m =>
    m.strands.findSome? fun strand => strand.frames.head?.bind fun frame =>
      if frame.point.fn == "probe" && frame.point.pos == [3] then
        some (refValid m.trace (.binding frame.act "p"), refValid m.trace (.binding frame.act (binderName "saved" [0])))
      else none
  unless after.head? == some (false, true) do return [s!"validity after the block: {repr after}"]
  return bad

#eval report (judged "ended parameter" endedParameter {} ++ problems "ended parameter" endedParameter ++
  endedChecks endedParameter ++
  if endHolds endedParameter "answer" [1] 5 then [] else ["saved did not return five after p ended"])

/-! ## The type of a version a selection reuses

`SelectionTyped` and `HeaderSelection` ask of each selected parameter that its
contents are followed (`Tracked`), or that its version has the entry contents.
The checks below evaluate both at the arrivals of the runs above. -/

/-- A parameter that the row does not write is followed only while it is valid
and not rebound, as `FormalTracking.live` says. -/
example {row : List RowEntry} {alive : String → Prop} {r : String} {d : FormalReads}
    (dead : ¬ alive r) (unwritten : ¬ ReferentVersions.WrittenByRow row d) : ¬ ReferentVersions.Tracked row alive r d :=
  fun tracked => tracked.elim dead unwritten

/-- At each arrival of `probe` at a statement, whether the binding of `p` is
still valid, and the valuation that covers the arrival. -/
private def visitsAt (tree : Tree) (pos : SPos) : List (Bool × SValuation) :=
  let src := readSource tree
  let code : SourceCode := { source := src, params := DeclaredPlaces.params }
  let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
    { src, sym := symOf tree, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
  match machines code with
  | [] => []
  | m :: rest =>
    (rest.foldl (init := (factsStart F m, ([] : List (Bool × SValuation)))) fun (k, found) next =>
      let arrivals := stepArrivals k.prev next
      let after := factsFrom F k.records (withReturns code F.sym k arrivals) k.problems arrivals next
      (after, found ++ arrivals.filterMap fun sa => do
        guard (sa.frame.point.fn == "probe" && sa.frame.point.pos == pos && sa.frame.point.phase == 0)
        let wit ← after.wits.lookup sa.frame.act
        let a := arrivalRead (sourceStateSettingOf (typeDeclsOf tree)) F.hist F.referent (some after.records)
          sa.strand sa.frame next
        return (refValid next.trace (.binding sa.frame.act "p"),
          witnessValuation src a sa.frame.act sa.frame.point wit))).2

/-- The parameter root whose version the selection `saved^` reuses. -/
private def savedRoot {σ : StateSetting} (s : State σ) : Option String := do
  let holder ← s.names.lookup "saved"
  let ver ← s.rootVer holder
  let [t] := s.targetsOf s.nodes.length ver | none
  return t.root

/-- `EntryVersion`, where the version has contents. -/
private def entryVersion {σ : StateSetting} (s : State σ) (v : SValuation) (r : String) : Bool :=
  (s.rootVer r).any fun ver =>
    let now := contentValue (evalAll σ v s) ver
    now.isSome && decide (now = contentValue (evalAll σ v s) (entryVerName r))

/-- Of each arrival: whether `Tracked` holds of the selected parameter, and
whether the version has its entry contents, which a header that overlays the
version refuses. `after` is the statement the clause stands before. -/
private def alternatives (text : String) (after : SPos) (header : Bool) : Option (List (Bool × Bool)) := do
  let tree ← treeOf text
  let f ← (readSource tree).fns.find? (·.name == "probe")
  let c := symOf tree
  let states := Kernel.statesOf c srcDerives
  let (s, r, overlaid) ← (SymCode.order c).findSome? fun q => do
    guard (q.fn == "probe")
    match SymCode.into c q, header with
    | .invariant p acts _ _, false =>
      let s := (← states.lookup p).applyAll acts
      return (s, ← savedRoot s, false)
    | .header p acts h, true =>
      let s := (← states.lookup p).applyAll acts
      let r ← savedRoot (headerValues _ srcDerives s h)
      return (s, r, h.overlayRoots.contains r)
    | _, _ => none
  let d ← s.formal? r
  guard (d.parameter == "p" && d.mode.isNone)
  return (visitsAt tree after).map fun (valid, v) =>
    ((valid && !rebindsRoot f (fnPositions f) "p") || !d.writes.isEmpty, !overlaid && entryVersion s v r)

-- The invariant after the parameter ended: no evidence of `Tracked` exists, and
-- the entry contents give the type.
#guard alternatives endedParameter [3] false == some [(false, true)]
-- The header on entering the loop and on the edge back, and the invariant before it.
#guard alternatives savedAlias [4, 0, 0] true == some [(false, true), (false, true)]
#guard alternatives savedAlias [4] false == some [(false, true)]

/-- The loop writes through the saved reference, so its header gives the
parameter's referent a version of its own. -/
private def overlaidAlias := "fn probe(p: &u64) -> result: u64 reads(p), writes(p) {
  let saved = &p^;
  let one = 1_u64;
  set p = &one;
  for (
    i in 0_u64..2_u64,
    invariant again: saved^ == saved^
  ) {
    set saved^ = 7_u64;
  }
  return saved^;
}

fn main() -> status: std::process::ExitStatus pure {
  let five = 5_u64;
  let answer = probe(p: &five);
  return std::process::exit_status(code: 0_u8);
}
"

/-- At the header of `overlaidAlias`, whether the header's own version has the
entry contents on each visit. -/
private def overlaidVersions : Option (List Bool) := do
  let tree ← treeOf overlaidAlias
  let c := symOf tree
  let states := Kernel.statesOf c srcDerives
  let (s, r) ← (SymCode.order c).findSome? fun q => do
    guard (q.fn == "probe")
    let .header p acts h := SymCode.into c q | none
    let s := headerValues _ srcDerives ((← states.lookup p).applyAll acts) h
    return (s, ← savedRoot s)
  return (visitsAt tree [3, 0, 0]).map fun (_, v) => entryVersion s v r

#eval report (judged "overlaid alias" overlaidAlias {} ++ problems "overlaid alias" overlaidAlias ++
  if endHolds overlaidAlias "answer" [1] 7 then [] else ["the loop did not write through saved"])

-- The contents alternative is refused, and on the second visit the header's
-- version indeed no longer has the entry contents. The row's write entry is the
-- evidence that remains.
#guard alternatives overlaidAlias [3, 0, 0] true == some [(true, false), (true, false)]
#guard overlaidVersions == some [true, false]

end JoinReadsTesting
