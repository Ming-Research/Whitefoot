import Fixtures.SavedPlaces
import Fixtures.SelectedRuns

/-!
# Runs taken of runs, and parameters that share storage, in accepted programs (#2195)

`Act.formedIn` refuses a run formed at a root's path from another run whose target depends
on a join or a loop's choice, and `ActTaken` asks that the version of a parameter's referent
have the elements and the tags of the store above a place formed. An accepted program must
meet both. The programs here are ones REF-1, REF-4 and EFF-5 accept: a range step's
base may be any place that refers to a run, whichever way led to the reference, and two
reference parameters may be given one object where the places their rows and contracts name
are apart.

Of each program it is decided that

- every edge is formed and followed, and every state judgment passes;
- its run ends with status 0, each state on the way covers the store, and each act of each
  edge of the run is taken;
- each reference that a loop's header saved is at a place the header names, and there is one
  exactly where the program has a loop;
- the program does what it is there for: it takes a run of a run (`divides`), or forms a
  reference below a parameter whose version is not what the store has (`behind`).
-/

namespace SubRunsTesting

open Kernel Fixture DeclaredPlaces SavedPlaces RunSlots SelectedReferences

/-- Whether an edge takes a run of a run, at a root's path or through the parent's value. -/
def divides (text : String) : Bool :=
  (treeOf text).any fun tree => ((symOf tree).transfers srcDerives).any fun (_, _, acts) => acts.any fun
    | .formRange _ _ _ _ _ (.interval _ _ _ (some _)) _ | .slice .. => true
    | _ => false

/-- Whether the run forms a reference at a place of a parameter's referent while the version
of the referent is not what the store has. -/
def behind (text : String) : Except String Bool := do
  let edges ← (← followRun DeclaredPlaces.params text).edges
  return edges.any fun e => (e.passed.zip e.acts).any fun ((_, now, a, v), act) =>
    let differs := fun (root : String) => (now.formal? root).isSome &&
      !decide ((now.rootVer root).bind (contentValue (evalAll _ v now)) = ownedOf (rootContent now a root))
    match act with
    | .form _ root .. | .formRange _ _ root .. => differs root
    | _ => false

/-- A subrun through `part` or `tail` expands to a path through `b.side.Held.cells`.
The match proves the tag of the original scrutinee. After the write through
`tail` and again after the join, the payload judgment asks for the tag on a
new version of `b` when binding `x` and `last` respectively. -/
def payloadRun := include_str "../../tests/programs/payload_subruns.wf"

/-- The same edits as the compiler's subrun test. Check formation separately
so that a missing path cannot count as an unproved invariant. -/
private def control (name text : String) (expected : Nat) : List String :=
  match treeOf text with
  | none => [s!"{name}: no tree"]
  | some tree =>
    let got := StateJudgmentsProbe.refusalsOf (declaredParams tree none) (readSource tree) (symOf tree) srcDerives
    unfinished name text ++ (if got == { invariant := expected } then [] else [s!"{name}: {repr got}"])

private def controls : List String :=
  let last := "      set last^[0_u64].right = 4_u64;"
  let tag := fun (name update : String) (n : Nat) =>
    control name (payloadRun.replace last (last ++ "\n      let flag = make_pair(first: 1_u64);" ++
      update ++ "\n      invariant held_tag: b.side is Held;")) n
  control "tail" (payloadRun.replace "        set rest^[0_u64].right = 5_u64;\n" "") 0 ++
  control "rest" (payloadRun.replace "        set tail^[0_u64].left = 9_u64;\n" "") 0 ++
  tag "kept" "" 0 ++ tag "bare" "\n      set b.side = Side::Bare();" 1 ++
  tag "first" "\n      if 0_u64 < flag.left {\n        set b.side = Side::Bare();\n      }" 1 ++
  tag "second" "\n      if 0_u64 < flag.left {\n      } else {\n        set b.side = Side::Bare();\n      }" 1

#eval expect controls

private def heldSites : List SPt :=
  [⟨"main", [5, 1, 2, 0, 2], 0, ""⟩, ⟨"main", [5, 1, 4], 0, ""⟩]

open ObligationProblem

/-- As in derivesStated, translate the current tag test without premises.
A refusal due to an absent or malformed problem would not test derivation. -/
private def heldProblem {σ : StateSetting} (view : State σ) (base : Term) :
    Option (Env σ × Stated × Der.Goal × List Der.Lit) := do
  let ask := Stated.rel (.isV base false "Held")
  let us := ask.readUses
  let (t, m) := view.valuesFor (us.map (·.root)) (entryVersion view) (some us)
  let some g := Stated.checkedValues σ m ask [] | none
  let E := envOf t (mappedTyped view t m us) (mappedMade m us) t.facts [] false g
  let .ok (goal, more) := goalTr E false g | none
  guard E.sound
  return (E, g, goal, more)

private def underived (problem : Der.Problem) : Bool :=
  decide problem.WellFormed && !Der.provedBy problem

/-- Make a fresh selection, even when a previously bound reference exists.
An unreadable prefix is a failure in both positive and negative controls. -/
private def selectsHeld {σ : StateSetting} (st : State σ) (root : String) (want : Bool) : Bool :=
  let p : ActPath := ⟨.root root, [.field "side", .payload "Held" "cells"]⟩
  match st.bindPlace { p with path := [.field "side"] } with
  | none => false
  | some (view, base, _) =>
    view.WellFormed && match judgePayloads derives st [] p with
      | [] => want
      | [.obligation (.entails [] (.rel (.isV t false "Held")))] =>
        !want && base.beq t && (heldProblem view base).any fun (E, g, goal, more) =>
          let problem := E.problem E.st.facts [] g goal more
          underived problem
      | _ => false

/-- Write Bare to the enum itself. Either order of the two live versions must
leave Held unproved, even though the unchanged arm proves it. -/
private def replaced {σ : StateSetting} (st : State σ) (root : String) : Bool := Id.run do
  let some ty := ((st.rootVer root).bind st.tyOf).bind (fun t => pathTy σ t [.field "side"]) | return false
  let bare := st.unused "bare"
  let replaceActs : List (Act σ) := [.construct bare 0 [] ty, .write root [.field "side"] (.value bare) (st.unused "replace")]
  let unknownActs : List (Act σ) := [.write root [.field "side"] .effect (st.unused "unknown side")]
  unless st.actsFormed replaceActs && st.actsFormed unknownActs do return false
  let changed := st.applyAll replaceActs
  let unknown := st.applyAll unknownActs
  let j := "replacement control"
  return selectsHeld st root true && selectsHeld changed root false &&
    selectsHeld unknown root false &&
    [[st, changed], [changed, st], [st, unknown], [unknown, st]].all fun inputs =>
      let merged := Kernel.join σ j st inputs
      joinFormed j st inputs && joinFactsAgree inputs && inputs.all (·.knownRooted) && inputs.all (·.sameRoots merged) &&
        (joinRemaining σ inputs).length == 2 && selectsHeld merged root false

/-- The right-field write goes through a slice of the run saved for x.
Check the capture that supplied its choice, independently of translation. -/
private def savedParent {σ : StateSetting} (st : State σ) (src : RangeSource) (key : String) : Bool :=
  (st.targetsOf st.nodes.length src.ref).any fun t =>
    t.root == src.root && t.choice == some key && t.capture.parent?.any fun parent =>
      (st.targetsOf st.nodes.length parent).any fun p =>
        p.root == src.root && p.choice == some key && p.capture.isSaved

/-- Use the generated definitions of the two writes. A singleton resolves
directly to the new version. A saved choice leaves two alternatives, in
write and skip order. Neither write leaves its field at the old origin. -/
private def frameCheck {σ : StateSetting} (st : State σ) (ver : String) (saved : Bool) : Bool := Id.run do
  let some n := st.node? ver | return false
  let .ver (.cond [] choice yes no) := n.kind | return false
  let some m := st.node? yes | return false
  let .ver (.slots old src [.index _, .field field] _) := m.kind | return false
  unless old == no && yes != no do return false
  if saved then
    unless field == "right" && choice.any (savedParent st src) do return false
  else
    unless field == "left" && choice.isNone do return false
  let seed : Env σ := {
    st, typed := [], vers := [.node ver],
    labels := [.field "side", .tag, .payload "Held" "cells", .field field] }
  let E := settleEach slotFrame seed.reached (settleEach verTr seed.reached seed)
  let .ok self := E.ver (.node ver) | return false
  let .ok written := E.ver (.node yes) | return false
  let .ok prior := E.ver (.node no) | return false
  let .ok selector := E.key (.select ver) | return false
  let .ok [(v, .joined a inputs)] := verTr E n | return false
  let expected := if saved then [some written, some prior] else [some written]
  unless v == self && a == selector && inputs == expected do return false
  let .ok [(out, .kept fromVer shapes none)] := slotFrame E n | return false
  let mismatch := { n with kind := .ver (.cond [] choice yes yes) }
  unless out == self && fromVer == prior && (orNone (slotFrame E mismatch)).isEmpty do return false
  let tag : List Der.Step := [.sel 0, .sel 1]
  let part : List Der.Step := [.sel 0, .sel 2, .sub (Der.Affine.ofConst 0), .sel 3]
  let ds := E.originDefs
  let tags := leftAs ds tag
  let fields := leftAs ds part
  let sources := if saved then [(self, part), (written, part), (prior, part)] else [(self, part)]
  return !shapes.any (·.covers (tag.map Der.Step.shape)) && shapes.any (·.covers (part.map Der.Step.shape)) &&
    seenAs tags self == seenAs tags prior && seenAs tags self != self &&
    !(leftPairs ds (plainDefs E.defs) self tag).isEmpty &&
    seenAs fields self == (if saved then self else written) &&
    seenAs fields written == written && written != prior &&
    seenAs fields self != seenAs fields prior &&
    decide (leftSources ds self part = sources) &&
    decide (leftOrigin ds ds.length written part ≠ leftOrigin ds ds.length prior part) &&
    decide (leftOrigin ds ds.length self part ≠ leftOrigin ds ds.length prior part)

/-- Reopen the same settled obligation without the locations supplied to
the origin calculation. Ordinary version definitions do not inspect locs.
Keep the keys, labels, facts, reads and chosen target names fixed. -/
private def needsLocations {σ : StateSetting} (st : State σ) (root : String) : Bool := Id.run do
  let some (view, base, _) := st.bindPlace ⟨.root root, [.field "side"]⟩ | return false
  let some (E, g, goal, more) := heldProblem view base | return false
  let t := E.st
  let nodes := t.nodes.map fun n => match n.kind with
    | .ver (.slots old src path wk) => { n with kind := .ver (.slots old { src with locs := [] } path wk) }
    | _ => n
  let cut := { E with st := { t with nodes } }
  let before := cut.problem t.facts [] g goal more
  return proves (E.problem t.facts [] g goal more) &&
    underived before

/-- Check the header version before the body write. At the second site,
recover the actual input states before the join and inspect each live end. -/
private def traceHeld {σ : StateSetting} (code : SrcCode σ) (site : SPt) (st : State σ)
    (root : String) : Bool := Id.run do
  let some ver := st.rootVer root | return false
  let some n := st.node? ver | return false
  unless selectsHeld st root true && needsLocations st root do return false
  match n.kind with
  | .ver (.cond _ _ _ old) =>
    let some prior := st.node? old | return false
    let .ver (.header entering ..) := prior.kind | return false
    let states := statesOf code derives
    let atVersion := fun version => states.any fun (_, s) =>
      s.rootVer root == some version && (s.node? ver).isNone && selectsHeld s root true
    return site.pos == [5, 1, 2, 0, 2] && frameCheck st ver false &&
      atVersion entering && atVersion old &&
      replaced st root
  | .ver (.joined j versions) =>
    let some (.join key _ inputs) := code.table.lookup site | return false
    let states := statesOf code derives
    let some ends_ := inputs.mapM (fun (p, acts) => (states.lookup p).map (·.applyAll acts)) | return false
    let live := joinRemaining σ ends_
    return site.pos == [5, 1, 4] && key == j && live.length == 2 &&
      (live.all fun (i, s) => (s.rootVer root) == versions[i]? && selectsHeld s root true) &&
      (live.any fun (_, s) => (s.rootVer root).any (fun v => frameCheck s v true))
  | _ => return false

private def heldChecks : List String :=
  match treeOf payloadRun with
  | none => ["no payload tree"]
  | some tree =>
    let code := symOf tree
    let checks := (code.transfers srcDerives).flatMap fun (site, state, acts) =>
      if !heldSites.contains site then [] else
      match state with
      | none => [(site, false)]
      | some st => acts.zipIdx.filterMap fun (a, i) => do
        let p ← a.place?
        let .root root := p.base | none
        let .field "side" :: .payload "Held" "cells" :: _ := p.path | none
        let before := st.applyAll (p.settled 1 (acts.take i))
        return (site, traceHeld code site before root)
    if checks.map Prod.fst == heldSites && checks.all Prod.snd then []
    else [s!"Held version checks: {repr checks}"]

#eval expect heldChecks

/-- Inspect the machine independently of the symbolic version graph.
Both iterations change a left field. The conditional write changes the
second right field before the final subrun is formed. -/
private def payloadStores : Except String Bool := do
  let run ← followRun DeclaredPlaces.params payloadRun
  let rows := run.carries.filterMap fun k => do
    let f ← StatementInstances.atPoint k.prev
    guard (heldSites.contains (SPt.of f.point))
    let .owned b ← k.prev.store.root? (.binding f.act (binderName "b" [3])) | none
    let side ← b.at? [1]
    let cell := fun i field => side.at? [0, Layout.slots, i, field]
    return (f.point.pos, side.tag?, cell 0 0, cell 1 0, cell 1 1)
  let x : SPos := [5, 1, 2, 0, 2]
  let u := fun n => some (Owned.int 64 false n)
  return decide (rows = [(x, some 1, u 9, u 5, u 3), (x, some 1, u 9, u 9, u 3),
    ([5, 1, 4], some 1, u 9, u 9, u 5)])

#eval expect (match payloadStores with
  | .error e => [e]
  | .ok seen => if seen then [] else ["unexpected payload stores at x and last"])

/-- What an accepted program does not meet. -/
def unmet (what text : String) : List String :=
  let loops := (text.splitOn "for (").length > 1
  DeclaredPlaces.problems what text ++ unfinished what text ++ refused (what, text, 0, 0) ++
    ((SelectedRuns.wrong text).map (s!"{what}: " ++ ·)) ++
    match placesAlong text with
    | .error e => [s!"{what}: {e}"]
    | .ok ps =>
      (if ps.isEmpty == loops then [s!"{what}: {ps.length} places of saved references"] else []) ++
        (ps.filter fun p => !p.placed || !p.covered).map fun p => s!"{what}: {repr p}"

def markPair := "fn mark(part: &[Pair]) -> made: u64 writes(part) contract {\n  requires 1_u64 <= part^.len;\n} {\n" ++
  "  set part^[0_u64].left = 9_u64;\n  return 3_u64;\n}\n\n"

/-! ## Runs of runs [REF-1, REF-4]

The parent is a payload's run, or is bound once while a loop or a branch binds another
reference, or is itself bound again, copied, or taken of a reference that is. -/

def divided : List (String × String) := [
  ("a run of a payload's run", payloadRun),
  ("a run bound once beside one two loops bind again",
     program "" (lines ([four] ++ ["let part = &v[0_u64..4_u64];", "let x = &v[0_u64..1_u64];"] ++ twice "i"
     (["let s = &part^[i..3_u64];", "set s^[0_u64] = 9_u64;", "set x = &s^[0_u64..1_u64];"]) ++ twice "j"
     (["let t = &part^[j..4_u64];", "set x = &t^[1_u64..2_u64];"]) ++ ["let u = &part^[1_u64..2_u64];",
     "set u^[0_u64] = 3_u64;"] ++ reads))),
  ("a run bound in one loop and divided in an inner one that ends early",
     program "" (lines ([four] ++ ["let r = &v[0_u64..1_u64];"] ++ twice "i" (["let part = &v[i..4_u64];"] ++ twice
     "j" (["if j == 1_u64 {", "  break;", "}", "let s = &part^[j..2_u64];", "set s^[0_u64] = j;",
     "set r = &s^[0_u64..1_u64];"]) ++ ["let t = &part^[0_u64..1_u64];", "set t^[0_u64] = 7_u64;"]) ++ reads))),
  ("two bindings of one name, one bound again",
     program "" (lines ([four] ++ ["let k = 1_u64;", "if k == 1_u64 {", "  let part = &v[0_u64..2_u64];",
     "  let s = &part^[0_u64..1_u64];", "  set s^[0_u64] = 9_u64;", "} else {", "  let part = &v[0_u64..2_u64];",
     "  set part = &v[1_u64..3_u64];", "  let s = &part^[0_u64..1_u64];", "  set s^[0_u64] = 8_u64;", "}"] ++ reads))),
  ("a copy of a range parameter",
     working "" "part: &[u64]" "writes(part) contract {\n  requires 3_u64 <= part^.len;\n}" (["let q = part;",
     "let x = &q^[0_u64..1_u64];"] ++ twice "i" (["let s = &q^[i..3_u64];", "let t = &s^[0_u64..1_u64];",
     "set t^[0_u64] = 9_u64;", "set x = t;"]) ++ ["let u = &part^[1_u64..3_u64];", "let w = &u^[0_u64..1_u64];",
     "set w^[0_u64] = 5_u64;"]) ([four] ++ ["work(part: &v[1_u64..4_u64]);"] ++ reads)),
  ("a range parameter bound again on one way",
     working "" "part: &[u64]" "writes(part) contract {\n  requires 3_u64 <= part^.len;\n}"
     (["if 3_u64 < part^.len {", "  set part = &part^[1_u64..3_u64];", "}", "if 0_u64 < part^.len {",
     "  let s = &part^[0_u64..1_u64];", "  set s^[0_u64] = 9_u64;", "}"]) ([four] ++
     ["work(part: &v[0_u64..4_u64]);"] ++ reads)),
  ("runs of an array a loop changes",
     program "" (lines ([four] ++ ["let w = array_filled::<u64, 4>(value: 2_u64);", "let a = &v;",
     "let x = &v[0_u64..2_u64];"] ++ twice "i" (["let part = &a^[i..4_u64];", "let s = &part^[0_u64..2_u64];",
     "set s^[1_u64] = 9_u64;", "set x = &s^[0_u64..1_u64];", "set a = &w;"]) ++ ["let u = &a^[0_u64..3_u64];",
     "let t = &u^[1_u64..3_u64];", "set t^[0_u64] = 4_u64;"] ++ reads))),
  ("a copy taken before its source is bound again",
     program "" (lines ([four] ++ ["let q = &v[0_u64..3_u64];", "let part = q;", "set q = &v[3_u64..4_u64];",
     "let s = &part^[1_u64..3_u64];", "set s^[0_u64] = 9_u64;", "let t = &q^[0_u64..1_u64];",
     "set t^[0_u64] = 8_u64;"] ++ reads))),
  ("runs of the rows of a grid",
     program "" (lines ([four] ++ ["let grid = array_filled::<Array<u64, 4>, 2>(value: v);",
     "let x = &grid[0_u64][0_u64..1_u64];"] ++ twice "i" (["let row = &grid[i];", "let part = &row^[0_u64..3_u64];",
     "let s = &part^[i..2_u64];", "set s^[0_u64] = 9_u64;", "set x = &s^[0_u64..1_u64];"]) ++ reads))),
  ("a run divided in one arm and after the match",
     program crateDecl (lines (crate "5_u64" ++ ["let q = &b;", "let part = &b.first[0_u64..3_u64];",
     "let x = &part^[0_u64..1_u64];"] ++ inPayload "q^.side" (["let s = &part^[0_u64..2_u64];",
     "set x = &p^[1_u64..2_u64];", "set s^[1_u64].left = 9_u64;"]) ++ ["let t = &part^[1_u64..3_u64];",
     "let u = &t^[0_u64..1_u64];", "set u^[0_u64].left = 4_u64;", "if 0_u64 < x^.len {",
     "  let z = &x^[0_u64..1_u64];", "  set z^[0_u64].right = 5_u64;", "}"] ++ crateReads)))]

/-! ## Two parameters at one object [EFF-5]

The body writes through `x` and then forms references below `r`, whose version keeps the
contents before the write. The caller passes one object for both, and the rows name places
that are apart. -/

def shared : List (String × String) := [
  ("one record replaced whole",
     working crateDecl "x: &Crate, r: &Crate" "writes(x)" (["let d = Pair(left: 7_u64, right: 8_u64);",
     "let m = array_filled::<Pair, 3>(value: d);", "let n = fill(count: 0_u64);",
     "let made = Crate(first: m, side: n);", "set x^ = made;", "let s = &r^.first[0_u64..3_u64];",
     "let t = &s^[1_u64..3_u64];", "let y = &t^[0_u64].left;"] ++ twice "i" (["let z = &s^[i];",
     "set y = &z^.right;"])) (crate "5_u64" ++ ["work(x: &b, r: &b);"] ++ crateReads)),
  ("the enum beside the run replaced",
     working crateDecl "x: &Crate, r: &Crate" "writes(x.side), writes(r.first)" (["let s = &r^.first[0_u64..3_u64];",
     "let y = &s^[0_u64];", "set x^.side = fill(count: 4_u64);", "set y^.left = 9_u64;"] ++ twice "i"
     (["set x^.side = fill(count: i);", "let t = &s^[i..3_u64];", "set t^[0_u64].right = i;", "set y = &t^[0_u64];"])
     ++ ["set y^.left = 6_u64;"]) (crate "5_u64" ++ ["work(x: &b, r: &b);"] ++ crateReads)),
  ("a call writes the run after the enum is replaced",
     working (crateDecl ++ markPair) "x: &Side, r: &Crate" "writes(x), writes(r.first)"
     (["let s = &r^.first[0_u64..3_u64];", "let y = &s^[0_u64].left;", "set x^ = fill(count: 0_u64);"] ++ twice "i"
     (["let t = &s^[i..3_u64];", "let k = mark(part: t);", "set x^ = fill(count: k);", "set y = &t^[0_u64].left;",
     "set y^ = k;"])) (crate "5_u64" ++ ["work(x: &b.side, r: &b);"] ++ crateReads)),
  ("one element replaced",
     working pairDecl "x: &Pair, r: &Array<Pair, 4>" "writes(x)" (["let d = Pair(left: 9_u64, right: 9_u64);",
     "set x^ = d;", "let s = &r^[0_u64..4_u64];", "let t = &s^[1_u64..3_u64];", "let y = &t^[0_u64].left;"] ++ twice
     "i" (["let z = &s^[i];", "set y = &z^.right;"])) (pairs ++ ["work(x: &v[1_u64], r: &v);"] ++ pairReads))]

#eval expect (divided.flatMap fun (what, text) =>
  unmet what text ++ if divides text then [] else [s!"{what}: no run is taken of a run"])

#eval expect (shared.flatMap fun (what, text) => unmet what text ++ match behind text with
  | .error e => [s!"{what}: {e}"]
  | .ok found => if found then [] else [s!"{what}: no version is behind the store"])

end SubRunsTesting
