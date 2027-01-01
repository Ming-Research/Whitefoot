import Fixtures.SuppliedCallStates
import Fixtures.CallValues
import Fixtures.LedAlike
import Fixtures.SelectedReferences
import Whitefoot.StateTypesProof
import Whitefoot.StateProof.CallWrites.Fold

/-!
# What the version of a parameter's referent holds along real runs (#2199)

An act that goes below a reference parameter's referent finds its place by the
version of the referent, so the version is to have a content of its type there
and the parameter is to be valid (`ReferentHeld`, `Whitefoot/RowActsStatements.lean`),
whether or not the function's contract names the referent. Programs are run
whole here, and before and after each act of each edge the function under test
takes, both are decided of the parameters. For a call to another function,
the acts after it start with the trace and result of the callee's return.
The caller's store takes only the writes of the call (`CallReturned`).

`OwnWrites` is decided beside them: at each place the function's row writes of a
parameter the version is what the store holds. `versionsFollow` lets the two
differ at and below whatever another parameter with a written row refers to, so
it says nothing of a parameter that lies in there (`inside`).

The rows checked along the run write whole parameters and fields. The
linked window program below checks the machine's call and its return.
`ReferentVersionsTesting.lean` checks window versions in the symbolic state.
-/

namespace ReferentVersions

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

section Check

variable {σ : StateSetting} [DecidableEq σ.Ty]

/-- Whether the version of a parameter's referent has a content of its type:
`ReferentHeld` without the parameter's validity. The elements of a range are
each of the element type. -/
def contentB (st : State σ) (v : SValuation) (r : String) : Bool :=
  match st.rootVer r with
  | none => false
  | some ver => match st.tyOf ver, contentValue (evalAll σ v st) ver with
    | some ty, some V =>
      if (st.projectionOf r).isSome then
        (σ.element ty).any fun el => (List.range V.partCount).all fun i => (V.at? [i]).all (σ.typed · el)
      else σ.typed V ty
    | _, _ => false

/-- Whether the version is the store at each place the row writes of the
parameter, the path of an entry ended before its first position. Of a range the
whole is compared. -/
def ownWritesB (st : State σ) (v : SValuation) (a : ArrivalAt σ) (r : String) : Bool :=
  match st.formal? r, st.rootVer r with
  | some d, some ver =>
    match (a.capture d).bind (captureContents a.store), contentValue (evalAll σ v st) ver, st.tyOf ver with
    | some w, some V, some ty => d.writes.all fun row =>
        let path := row.path.takeWhile fun | .field _ | .payload .. => true | _ => false
        if d.mode.isSome then w == V else
          let part : Owned → Option Owned := fun x => do
            let (q, t) ← walkPath σ (fun _ => none) x ty path
            let y ← x.at? q
            if let .measure m := row.selection then
              if path.length == row.path.length then return ← y.at? (← σ.measurePath t y m)
            return y
          part w == part V
    | _, _, _ => false
  | _, _ => true

/-- Record a comparison only where a direct walk continues below a
selected range element. Keep success distinct from no such walk. -/
def selectedSlot (st : State σ) (v : SValuation) (a : ArrivalAt σ) (act : Act σ) : Option Bool := do
  let some ⟨.root r, .index i :: rest⟩ := act.place? | none
  guard (!rest.isEmpty)
  let d ← st.formal? r
  guard (d.mode.isSome && formalValid st a r)
  let .range _ es _ ← a.capture d | none
  let memo := evalAll σ v st
  let z ← contentIndex memo (st.canon i)
  guard (0 ≤ z)
  let _ ← es[z.toNat]?
  let ver ← st.rootVer r
  let w ← contentValue memo ver
  return (w.at? [z.toNat]).isSome

section
open LedAlike.Projected

#guard (remaining []).filterMap (selectedSlot projected (valuation vacant) atRead) == []
#guard (remaining [.field "lo"]).filterMap (selectedSlot projected (valuation vacant) atRead) == [false]
#guard (remaining [.field "lo"]).filterMap (selectedSlot projected (valuation filled) atRead) == [true]

end

/-- What is seen of the parameters after some acts of an edge. -/
structure Seen where
  /-- The referents an act to come goes below, by at least one step. -/
  below : List String
  /-- Those an act to come names, at any path. -/
  named : List String
  /-- Those of `named` whose parameter is not valid. -/
  ended : List String
  /-- Those whose version has no content of its type. -/
  unheld : List String
  /-- For each single place originally passed, whether its current store
  content has the expected type, or none if the place is empty. -/
  stored : List (String × Option Bool)
  /-- Those whose parameter holds a valid reference, whichever it holds now. -/
  holding : List String := []
  /-- Where an act to come goes through a reference, the referents it goes to,
  each with whether its parameter holds a valid reference and whether its version
  has content of its type. -/
  aimed : List (String × Bool × Bool) := []
  /-- Current versions equal to the entry snapshot at this cut. -/
  snapshots : List String
  /-- Whether each selected range element needed for a further step is present. -/
  selected : List Bool
  /-- Those whose version is not the store where the row writes. -/
  unlike : List String
  /-- The same comparison with the machine before the return writes
  its result. An update's target can still be vacant there. -/
  beforeWriteback : List String := []
  /-- The call's resolved writes, the formals whose complete contents
  differ before it, and agreement on the parts seen after it. -/
  returnedWrites : Option (List (String × Path) × List String × Bool) := none
  /-- The physical path and the corresponding path in the original range. -/
  projectedWrites : List (String × Path × Option Path) := []
  /-- The holders read by the remaining acts to reach a place through a reference. -/
  through : List String
  /-- At a read of a holder just before forming a reference to a whole
  referent, the holder and the referent. -/
  borrowing : Option (String × String)
  /-- At that formation, the referent. -/
  forming : Option String
  deriving BEq, Repr

/-- Whether an act goes from the root `r`, by at least one step where `below`. -/
def goesFrom (r : String) (below : Bool) (act : Act σ) : Bool :=
  match act.place? with
  | some ⟨.root x, path⟩ => x == r && !(below && path.isEmpty)
  | _ => false

def seenOf (st : State σ) (v : SValuation) (a : ArrivalAt σ) (later : List (Act σ)) : Seen :=
  let formals := st.known.map (·.1)
  let named := formals.filter fun r => later.any (goesFrom r false)
  { below := formals.filter fun r => later.any (goesFrom r true)
    named
    ended := named.filter fun r => !formalValid st a r
    selected := later.filterMap (selectedSlot st v a)
    unheld := formals.filter fun r => !contentB st v r
    stored := formals.filterMap fun r => do
      let d ← st.formal? r
      let some (.ref p _) := a.capture d | none
      let ty ← st.tyOf (← st.rootVer r)
      return (r, (ownedAt a.store p).map (σ.typed · ty))
    holding := formals.filter fun r => formalValid st a r
    snapshots := formals.filter fun r => (st.rootVer r).any fun ver =>
      let memo := evalAll σ v st
      (contentValue memo (entryVerName r)).any fun old => contentValue memo ver == some old
    aimed := (later.flatMap fun act => match act.place? with
      | some ⟨.through ref, _⟩ =>
        ((st.targetsOf st.nodes.length ref).filter fun t =>
            t.selected v (evalAll σ v st) && formals.contains t.root).map fun t =>
          (t.root, formalValid st a t.root, contentB st v t.root)
      | _ => []).eraseDups
    unlike := formals.filter fun r => !ownWritesB st v a r
    through := later.zipIdx.filterMap fun (act, i) => match act with
      | .read name holder [] =>
        if (later.drop (i + 1)).any (fun next => match next.place? with
            | some ⟨.through ref, _⟩ => ref == name
            | _ => false) then some holder else none
      | _ => none
    borrowing := match later with
      | .read _ holder [] :: .form _ r [] _ _ :: _ => some (holder, r)
      | _ => none
    forming := match later with
      | .form _ r [] _ _ :: _ => some r
      | _ => none }

end Check

/-- The state, arrival and valuation after the last act, and what was seen
at every cut, including the one before the first act. -/
def cuts {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ)
    (edge : String) (later : SValuation) (st : State σ)
    (a : ArrivalAt σ) (v : SValuation) (acts : List (Act σ)) :
    Except String (List Seen × State σ × ArrivalAt σ × SValuation) := do
  let mut now := st
  let mut b := a
  let mut w := v
  let mut passed := [seenOf st v a acts]
  for (act, i) in acts.zipIdx do
    let some (next, u) := takeActsWith history later now [act] b w
      | throw s!"{edge}: act {i + 1} of {acts.length} is not taken"
    now := now.perform act
    b := next
    w := u
    passed := seenOf now w b (acts.drop (i + 1)) :: passed
  return (passed.reverse, now, b, w)

/-- The callee's last row, before the caller starts its continuation. -/
def returnedAt (r : Followed) (between : List FactsCarry) : Option (Machine SourcePt × Owned) := do
  let (k, f) ← between.reverse.findSome? fun k => (atPoint k.prev).map (k, ·)
  let strand ← k.prev.strand? []
  let code : SourceCode := { source := r.src, params := r.prm }
  let .ok store events (.ret vs) := execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
  return (k.prev.afterRow [] store events, packResults vs)

/-- Along the run of a program, what is seen before and after each act of each
edge the function `fn` takes, by the edge. The arrival after a call, a join or a
loop's header is the machine's. -/
def seen (fn text : String) : Except String (List (String × List Seen)) := do
  let prm := DeclaredPlaces.params
  let r ← followRun prm text
  let some def_ := r.src.fn? fn | .error s!"no function {fn}"
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
    let some f := atPoint k.prev | return []
    if f.point.fn != fn then return []
    let at_ := s!"{f.point.pos} {f.point.phase}"
    let st ← r.stateOf f
    let a := r.read k f
    let v := r.value k f
    let here := [(at_, [seenOf st v a []])]
    let rest := r.carries.drop (i + 1)
    let some (k', g, j) := rest.zipIdx.findSome? (fun (k', j) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g, j) else none) | return here
    let edges := (symEdgesOf r.prm r.params r.src def_ f.point).filter fun (e : SymEdge (tracedOf r.d)) => e.dst == g.point
    if edges.isEmpty then throw s!"{at_}: no edge to {g.point.pos} {g.point.phase}"
    let along ← edges.mapM fun (e : SymEdge (tracedOf r.d)) => do
      let edge := s!"{at_} to {g.point.pos} {g.point.phase}"
      let later := r.value k' g
      let (passed, before, b, w) ← cuts (recorded (d := r.d)) edge later st a v e.acts
      let some c := e.call | return (edge, passed)
      let some (last, result) := returnedAt r (rest.take j) | throw s!"{edge}: no return from {c.info.callee}"
      let writes := callPlaces (tracedOf r.d) before c.info w b.store
      let some taken := (writes.map (·.2)).foldlM (fun s p => s.put p (last.store.get? p)) b.store
        | throw s!"{edge}: cannot apply the writes of {c.info.callee}"
      let atReturn := { b with store := taken, history := last.trace }
      let next := callContinuation (tracedOf r.d) before c.info
      let values := placed ((renewed before w later).supply [(c.info.result, some (.owned result))]) atReturn
      let (after, _) ← cuts (recorded (d := r.d)) (edge ++ " after return") later next atReturn values c.after
      let first :: more := after | throw s!"{edge}: missing return"
      let raw := seenOf next values { atReturn with store := last.store } c.after
      let memo := evalAll (tracedOf r.d) w before
      let differ := before.roots.filterMap fun (root, ver) => do
        let d ← before.formal? root
        let h ← b.capture d
        guard (contentValue memo ver != captureContents b.store h)
        return root
      let checked := shownAlike (tracedOf r.d) before w b atReturn writes
      let paths := writes.map fun (root, p) => (root, p.path)
      let projected := (callWrites (tracedOf r.d) c.info before.canon).flatMap fun entry =>
        (StateProof.CallWrites.chosenTargets before w entry).flatMap fun t =>
          if (before.projectionOf t.root).isNone then [] else
            ((rowPlaces (tracedOf r.d) before w b.store entry.1 t entry.2).getD []).map fun z =>
              (t.root, z.path, StateProof.CallWrites.pathOf before w t.root entry.1 z)
      let returned := { first with
        projectedWrites := projected
        beforeWriteback := raw.unlike
        returnedWrites := some (paths, differ, checked) }
      return (edge, passed ++ (returned :: more))
    return here ++ along
  return found.flatten

/-- Whether nothing fails of what is seen, and an act names a referent. -/
def held (ss : List (String × List Seen)) : Bool :=
  ss.any (·.2.any fun s => !s.named.isEmpty) &&
    ss.all (·.2.all fun s => s.ended.isEmpty && s.unheld.isEmpty && s.selected.all id && s.unlike.isEmpty)

/-- What fails of a program: of its symbolic code and its run, which the state
judgments accept, and of what is seen in `fn`. -/
def report (what fn text : String) (ok : List (String × List Seen) → Bool := held) : List String :=
  problems what text ++ unfinished what text ++
    match seen fn text with
    | .error e => [s!"{what}: {e}"]
    | .ok ss => if ok ss then [] else [s!"{what}: {repr ss}"]

/-! ## The programs -/

def pair := ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let t = Pair(left: 3_u64, right: 4_u64);"]

/-- A program with `fn f` of these parameters, row and body, which `main` calls
with `args` and then reads the result. -/
def calling (decls params row : String) (body : List String) (setup : List String) (args : String) : String :=
  program (decls ++ s!"fn f({params}) -> made: u64 {row} \{\n" ++ "".intercalate (body.map ("  " ++ · ++ "\n")) ++ "}\n\n")
    (setup ++ [s!"  let e = f({args});", "  let g = e;"])

/-- The contract names nothing of `p`. -/
def unnamed := calling pairDecl "p: &Pair" "pure" ["let a = &p^.left;", "return 1_u64;"] pair "p: &s"

/-- A write through `q`, which refers into what `p` refers to; the contract
names nothing of `p`. -/
def besideWrite := calling pairDecl "p: &Pair, q: &u64" "writes(q)"
  ["set q^ = 9_u64;", "let a = &p^.right;", "return 1_u64;"] pair "p: &s, q: &s.left"

/-- `p` refers to a part of what `q` refers to, and the row writes a part of each. -/
def inside := calling pairDecl "p: &u64, q: &Pair" "writes(p), writes(q.right)"
  ["set p^ = 9_u64;", "set q^.right = 8_u64;", "let e = p^;", "return e;"] pair "p: &s.left, q: &s"

/-- The same in a loop. -/
def insideLoop := calling pairDecl "p: &u64, q: &Pair" "writes(p), writes(q.right)"
  ["for (i in 0_u64..2_u64) {", "  set p^ = i;", "  set q^.right = i;", "}", "let e = p^;", "return e;"] pair
  "p: &s.left, q: &s"

/-- One arm writes, then the join. -/
def oneArm (n : Nat) := calling pairDecl "p: &Pair, k: u64" "reads(p.right), writes(p.left)"
  ["if k == 1_u64 {", "  set p^.left = 5_u64;", "}", "let a = p^.left;", "let b = p^.right;", "return b;"] pair
  s!"p: &s, k: {n}_u64"

/-- A loop that writes a field and leaves another. -/
def looped := calling pairDecl "p: &Pair" "reads(p.right), writes(p.left)"
  ["for (i in 0_u64..2_u64) {", "  set p^.left = i;", "  let b = p^.right;", "}", "let a = p^.left;", "return a;"] pair "p: &s"

/-- A loop that writes a payload of an enum, whose tag and payload one type ties. -/
def payloadLoop := calling choiceDecl "p: &Choice" "writes(p)"
  ["for (i in 0_u64..2_u64) {", "  match p^ {", "    Missing() => {", "      let z = 1_u64;", "    }",
   "    Taken(amount: a, spare: b) => {", "      set p^.Taken.amount = i;", "    }", "  }", "}", "return 1_u64;"]
  ["  let s = choose(count: 6_u64);"] "p: &s"

/-- A loop that gives the enum another tag. -/
def tagLoop := calling choiceDecl "p: &Choice" "writes(p)"
  ["for (i in 0_u64..2_u64) {", "  set p^ = Missing();", "}",
   "match p^ {", "  Missing() => {", "    let z = 1_u64;", "  }", "  Taken(amount: a, spare: b) => {", "    let z = b;",
   "  }", "}", "return 1_u64;"]
  ["  let s = choose(count: 6_u64);"] "p: &s"

private def bumpDecl := "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n"

/-- The first write changes the store under q without updating q's
version. The nested call writes the other field, leaving the tag visible. -/
private def besideCall := calling
  (pairDecl ++ "struct Outer {\n  inner: Pair;\n  tag: u64;\n}\n\n" ++ bumpDecl)
  "p: &u64, q: &Outer" "reads(q.tag), writes(p), writes(q.inner.right)"
  ["set p^ = 7_u64;", "let c = bump(slot: &q^.inner.right);", "let a = q^.tag;", "return q^.inner.right;"]
  (pair ++ ["  let o = Outer(inner: s, tag: 3_u64);"]) "p: &o.inner.left, q: &o"

/-- Element 1 of the captured range is slot 2 of the caller's array. -/
private def projectedCall := calling bumpDecl "x: &[u64], i: u64"
  "writes(x) contract {\n  requires i < x^.len;\n}"
  ["let a = &x^[i];", "let c = bump(slot: a);", "let e = x^[i];", "return e;"]
  ["  let v = array_filled::<u64, 3>(value: 1_u64);"] "x: &v[1_u64..3_u64], i: 1_u64"

#eval show IO Unit from do
  let bad := report "nested call beside a write" "f" besideCall fun ss =>
    held ss && (ss.flatMap fun e => e.2.filterMap (·.returnedWrites)) == [([("q^", [0, 1])], ["q^"], true)]
  let projected := report "nested call through a range" "f" projectedCall fun ss =>
    held ss && (ss.flatMap fun e => e.2.filterMap (·.returnedWrites)) == [([("x^", [Layout.slots, 2])], [], true)] &&
      (ss.flatMap fun e => e.2.flatMap (·.projectedWrites)) == [("x^", [Layout.slots, 2], some [1])]
  unless (bad ++ projected).isEmpty do throw (IO.userError ("nested call:\n" ++ "\n".intercalate (bad ++ projected)))

/-- The referent's part passed to a call, and used after it. -/
def passed := calling (pairDecl ++ bumpDecl) "p: &Pair" "reads(p.right), writes(p.left)"
  ["let c = bump(slot: &p^.left);", "let a = p^.left;", "let b = &p^.right;", "return a;"] pair "p: &s"

/-- The callee changes the tag with the payload. -/
def passedEnum := calling (choiceDecl ++ "fn clear(slot: &Choice) -> made: u64 writes(slot) {\n" ++
    "  set slot^ = Missing();\n  return 4_u64;\n}\n\n") "p: &Choice" "writes(p)"
  ["let c = clear(slot: p);", "match p^ {", "  Missing() => {", "    let z = 1_u64;", "  }",
   "  Taken(amount: a, spare: b) => {", "    let z = b;", "  }", "}", "return c;"]
  ["  let s = choose(count: 6_u64);"] "p: &s"

private def runs := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let w = array_filled::<u64, 3>(value: 2_u64);"]

/-- A range parameter that is written and one the contract names the length of alone. -/
def ranged := calling "" "x: &[u64], r: &[u64], i: u64"
  "writes(x) contract {\n  requires i < r^.len;\n  requires i < x^.len;\n}"
  ["set x^[i] = 9_u64;", "let e = x^[i];", "let c = &r^[i];", "return e;"] runs
  "x: &v[0_u64..3_u64], r: &w[1_u64..3_u64], i: 1_u64"

/-- An update below a captured slot followed by a walk through the same
slot. The contract mentions only the length. -/
def projectedField := calling pairDecl "x: &[Pair], i: u64"
  "writes(x) contract {\n  requires i < x^.len;\n}"
  ["set x^[i].left = 9_u64;", "let c = &x^[i].right;", "return x^[i].left;"]
  (pair ++ ["  let v = array_filled::<Pair, 3>(value: s);"]) "x: &v[0_u64..3_u64], i: 1_u64"

/-- `p` is given another reference. -/
def reassigned := calling pairDecl "p: &Pair, q: &Pair" "reads(p), reads(q)"
  ["let a = p^.left;", "set p = q;", "let b = p^.left;", "let c = q^.right;", "return b;"] pair "p: &s, q: &t"

/-- A part taken and put back by an in-place update. -/
def updated := calling (purseDecl ++ "fn renew(old: Token) -> made: Token pure {\n  return move old;\n}\n\n")
  "p: &Purse" "reads(p.count), writes(p.token)"
  ["set p^.token = renew(old: move p^.token);", "let a = p^.count;", "let b = &p^.token;", "return a;"]
  ["  let s = make_purse(first: 6_u64);"] "p: &s"

/-! ### Copies of a parameter -/

/-- A copy that is read, written and formed from. -/
def copied (form : String) := calling pairDecl "p: &Pair" "reads(p.right), writes(p.left)"
  [s!"let a = {form};", "let b = a^.right;", "set a^.left = 3_u64;", "let c = &a^.right;", "return b;"] pair "p: &s"

/-- The same through a copy of the copy, and through one of a part. -/
def copiedTwice := calling pairDecl "p: &Pair" "reads(p.right), writes(p.left)"
  ["let a = &p^;", "let d = &a^;", "let b = d^.right;", "set d^.left = 3_u64;", "let c = &d^.right;", "return b;"] pair "p: &s"

/-- At both cuts of `&a^` the acts need the validity of `p`, even though
neither cut has a remaining act below `p^` by a nonempty path. -/
def wholeBorrow (ss : List (String × List Seen)) : Bool :=
  let valid := fun (s : Seen) => s.named.contains "p^" && !s.below.contains "p^" && !s.ended.contains "p^"
  held ss && ss.any fun (_, cuts) => (cuts.zip cuts.tail).any fun (first, second) =>
    first.borrowing == some (binderName "a" [0], "p^") && second.forming == some "p^" && valid first && valid second

def copiedPart := calling pairDecl "p: &Pair" "writes(p.left)"
  ["let a = &p^.left;", "set a^ = 3_u64;", "let b = a^;", "return b;"] pair "p: &s"

/-- One element of a range parameter. -/
def copiedElement := calling "" "x: &[u64], i: u64" "writes(x) contract {\n  requires i < x^.len;\n}"
  ["let a = &x^[i];", "set a^ = 9_u64;", "let b = a^;", "return b;"] runs "x: &v[0_u64..3_u64], i: 1_u64"

/-- `p` is given another reference after it was copied, and the copy is used. -/
def copiedThenAssigned := calling pairDecl "p: &Pair, q: &Pair" "reads(p), reads(q)"
  ["let a = &p^;", "set p = q;", "let b = a^.right;", "let c = &a^.left;", "return b;"] pair "p: &s, q: &t"

#eval show IO Unit from do
  let bad := report "unnamed" "f" unnamed ++ report "beside a write" "f" besideWrite ++ report "inside" "f" inside ++
    report "inside, in a loop" "f" insideLoop ++ report "one arm, taken" "f" (oneArm 1) ++
    report "one arm, not taken" "f" (oneArm 2) ++ report "loop" "f" looped ++ report "payload loop" "f" payloadLoop ++
    report "tag loop" "f" tagLoop ++ report "passed" "f" passed ++ report "passed enum" "f" passedEnum ++
    report "projected field" "f" projectedField (fun ss =>
      held ss && ss.any (·.2.any fun s => !s.selected.isEmpty)) ++
    report "ranges" "f" ranged ++ report "reassigned" "f" reassigned ++
    report "updated" "f" updated (fun ss =>
      held ss && (ss.flatMap fun edge => edge.2.flatMap (·.beforeWriteback)) == ["p^"]) ++
    report "copied" "f" (copied "&p^") ++ report "copied by name" "f" (copied "p") ++
    report "copied twice" "f" copiedTwice wholeBorrow ++
    report "copied part" "f" copiedPart ++ report "copied element" "f" copiedElement (fun ss =>
      held ss && ss.any (·.2.any fun s => s.aimed.any (·.1 == "x^") && !s.snapshots.contains "x^"))
  unless bad.isEmpty do throw (IO.userError ("parameters' referents:\n" ++ "\n".intercalate bad))

/-! ## A copy of a parameter that is assigned another reference

The code follows a copy to the parameter's referent only where neither is ever
assigned again (`referentWithin`). Here `p` is, so no act of the function names a
root `p^`: the uses of `a` go through the reference `a` holds, which is asked to be
valid itself. -/

#eval show IO Unit from do
  let bad := report "copied, then assigned" "f" copiedThenAssigned fun ss =>
    ss.any (·.2.any fun s => s.aimed.any (·.1 == "p^") && s.snapshots.contains "p^") &&
      (ss.flatMap fun edge => edge.2.flatMap (·.through)).count (binderName "a" [0]) == 2 &&
      ss.all (·.2.all fun s => s.named.isEmpty && s.unheld.isEmpty && s.selected.all id && s.unlike.isEmpty)
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## A parameter that ended and is not used again

`q` refers to the payload of the value `p` refers to, and the row names nothing of
`q`, so the call is admitted and the write of `p^` ends `q`. The loop writes through
`r`, which now refers only to `y`. Its header keeps the typed version of `q^`
even though its original place is empty or holds a different type. No act names `q^`
after it ended. -/

/-- `after` is the value that replaces the payload `q` refers to. The payload of
`Small` is where that of `Taken` was, and is of another type. -/
def endedParameter (after : String) (between : List String := []) : String :=
  program (choiceDecl.replace "  Taken(" "  Small(part: u8);\n  Taken(" ++ "fn f(p: &Choice, q: &u64) -> made: u64 writes(p) {\n" ++ "".intercalate
      (["set p^ = " ++ after ++ ";", "let x = 1_u64;", "let y = 2_u64;"] ++ between ++ ["let r = &x;", "set r = &y;",
        "for (i in 0_u64..2_u64) {", "  set r^ = i;", "}", "return 1_u64;"].map ("  " ++ · ++ "\n")) ++ "}\n\n")
    ["  let s = choose(count: 6_u64);", "  match s {", "    Missing() => {", "      let z = 1_u64;", "    }",
     "    Small(part: c) => {", "      let z = 1_u64;", "    }",
     "    Taken(amount: a, spare: b) => {", "      let e = f(p: &s, q: &s.Taken.amount);", "    }", "  }"]

#eval show IO Unit from do
  let seenAs := fun (stored : Option Bool) (assigned : Bool) (ss : List (String × List Seen)) =>
    ss.any (·.2.any fun s => !s.holding.contains "q^" && s.stored.contains ("q^", stored)) &&
    ss.all (·.2.all fun s => s.ended.isEmpty && s.unheld.isEmpty && s.unlike.all (· == "q^")) &&
    ss.getLast?.any fun last => last.2.any fun s =>
      s.holding.contains "q^" == assigned && s.stored.contains ("q^", stored)
  let bad := [("Missing()", none), ("Small(part: 3_u8)", some false)].flatMap fun (after, stored) =>
    report s!"ended parameter, then assigned, {after}" "f" (endedParameter after ["set q = &x;"])
        (seenAs stored true) ++
    report s!"ended parameter, {after}" "f" (endedParameter after) (seenAs stored false)
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- `p` is given a reference that then ends, and the copy still refers to what `p`
was passed. The version of `p^` is what the copy reads. -/
def copiedThenEnded := calling (pairDecl ++ "struct Outer {\n  inner: Pair;\n  tag: u64;\n}\n\n") "p: &Pair" "reads(p.right)"
  ["let a = &p^;", "let z = Pair(left: 5_u64, right: 6_u64);", "let o = Outer(inner: z, tag: 1_u64);",
   "set p = &o.inner;", "set o = Outer(inner: z, tag: 2_u64);", "let b = a^.right;", "return b;"] pair "p: &s"

/-- Write through the old copy after the new holder ends. The final read
also checks the version after a nested call has returned. -/
private def writeOldCopy (write : String) := calling
  (pairDecl ++ "struct Outer {\n  inner: Pair;\n  tag: u64;\n}\n\n" ++ bumpDecl)
  "p: &Pair" "writes(p.left)"
  ["let a = &p^;", "let z = Pair(left: 5_u64, right: 6_u64);", "let o = Outer(inner: z, tag: 1_u64);",
   "set p = &o.inner;", "set o = Outer(inner: z, tag: 2_u64);", write, "return a^.left;"] pair "p: &s"

/-- The same, where the copy reads a measure. -/
def copiedMeasure := calling ("struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n" ++
    "struct Outer {\n  inner: Row;\n  tag: u64;\n}\n\n") "p: &Row" "reads(p.cells)"
  ["let a = &p^;", "let c = array_filled::<u64, 3>(value: 5_u64);", "let z = Row(used: 1_u64, cells: c);",
   "let o = Outer(inner: z, tag: 1_u64);", "set p = &o.inner;", "set o = Outer(inner: z, tag: 2_u64);",
   "let b = a^.cells.len;", "return b;"]
  ["  let c = array_filled::<u64, 3>(value: 1_u64);", "  let s = Row(used: 2_u64, cells: c);"] "p: &s"

#eval show IO Unit from do
  let aims := fun (ss : List (String × List Seen)) => ss.any (·.2.any fun s => s.aimed == [("p^", false, true)])
  let through := fun (ss : List (String × List Seen)) => ss.any (·.2.any fun s =>
    s.aimed == [("p^", false, true)] && s.snapshots.contains "p^")
  let afterWrite := fun (ss : List (String × List Seen)) =>
    aims ss && ss.all (·.2.all fun s => s.unlike.isEmpty)
  let bad := report "write old copy" "f" (writeOldCopy "set a^.left = 9_u64;") afterWrite ++
    report "pass old copy" "f" (writeOldCopy "let c = bump(slot: &a^.left);") (fun ss =>
      afterWrite ss && (ss.flatMap fun e => e.2.filterMap (·.returnedWrites)) == [([("p^", [0])], [], true)]) ++
    report "copied, then ended" "f" copiedThenEnded through ++
    report "copied, then ended, a measure" "f" copiedMeasure through
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## What the source machine admits as an in-place operation

Forcing a library call into the in-place operation branch stops at its
reference operand. Link the same function with the supplied definition
to check the call that actually takes a reference. -/

private def taking : String :=
  "fn f(p: &Slots<u64, 4>) -> made: u64 writes(p.last), writes(p.len) contract {\n" ++
  "  requires p^.len > 0_u64;\n} {\n  let x = take_back(window: p);\n  return x;\n}\n"

private def takingRow : Option String := do
  let .derived tree _ := judgeRecord .source (bytesOf taking) | none
  let src := readSource tree
  let f ← src.fn? "f"
  let stmt ← stmtAt f.body [0]
  let call ← stmt.stmt.own.find? (·.prod == "call")
  let prm : RowParams := { Fixture.params with callee := fun _ _ => .operation "take_back" }
  let act : ActId := ([], 1)
  let q := Place.binding ([], 0) "w"
  let scope := scopeAt f [0]
  let p ← scope.lookup "p"
  let store : Store := { acts := [act, ([], 0)], roots := [
    (.binding act p, .ref q), (q.root, .owned (StateCounter.CallValues.slots [7] 4))] }
  let row := withExpr (Q := SourcePt) prm src act scope 60 (.node "expr" [call]) fun _ => .outside "returned"
  let .stuck why := execRow {} row store [] | none
  return why

#guard takingRow == some "an operation on a reference"

/-- The call in `f` occurs first in the text. Check both the value it
returns and the length the caller reads through the original binding.
`checkEnd` checks the argument passed to the host as well as the exit. -/
private def takingProgram := taking ++ "\n" ++ FirstCaseCorners.textOf [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let w = slots_new::<u64, 4>();",
  "  place_back(window: &w, value: 7_u64);",
  "  let y = f(p: &w);",
  "  if y == 7_u64 {",
  "    if w.len == 0_u64 {",
  "      return std::process::exit_status(code: 7_u8);",
  "    }",
  "  }",
  "  return std::process::exit_status(code: 1_u8);",
  "}"]

private def takingStates : SuppliedCallStates.Prog :=
  let elem : Kernel.Ty := .int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  { what := "take_back through a reference parameter"
    text := takingProgram
    picks := [("take_back", [win, elem], []), ("slots_new", [elem], [.lit 4]), ("place_back", [win, elem], [])]
    tys := [("w", .owned win), ("p", .ref (.one win)), ("x", .owned elem), ("y", .owned elem)]
    parts := [("f", [("p", { path := [], selection := .window "last" }),
                     ("p", { path := [], selection := .measure "len" })])]
    typed := fun prm => { prm with
      measure := fun _ s => if s.tokens.any (·.text == "len") then some (.word [Layout.len]) else none }
    env := SuppliedCallStates.ends 0 7 }

#eval FirstCaseCorners.expectNone takingStates.what <|
  CallForms.checkEnd takingStates.text takingStates.picks 7 (typed := takingStates.typed)

/-- Control for the distinction between knowing the length and knowing
the entire argument. Change both the source row and its reading. -/
private def takingWhole : SuppliedCallStates.Prog :=
  { takingStates with
    what := "take_back with a whole write"
    text := takingProgram.replace "writes(p.last), writes(p.len)" "writes(p)"
    parts := []
    through := [("f", ["p"])] }

/- Inspect the first map made by derivesHeld separately from the
postcondition map. The latter uses the callee's parameter names. -/
private def removalReads (p : SuppliedCallStates.Prog) : List String := Id.run do
  let some l := p.linked | return []
  let c := p.sym l
  return c.owedCalls.filterMap fun (pt, before, info) => do
    guard (pt.fn == "f" && info.callee == "take_back#0")
    let st := (← Kernel.stateAt c p.derives pt).applyAll before
    let r ← st.known.head?
    let (view, args) := callArgView st info
    let owed : List (List String × List String × Bool) := (info.owed args).map fun o =>
      let us := o.readUses
      let (_, m) := view.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion view) (some us)
      (us.map ReadUse.root, m.inputs.map ReadInput.root, p.derives view o)
    let (_, reads) := callReadMap p.setting st info
    return s!"{r.1} len={st.measureKnown r.1 [] "len"} whole={st.versionRead r.1 []} owed={repr owed} post={repr (reads.inputs.map fun i => (i.root, i.atEntry))}"

#eval show IO Unit from do
  for p in [takingStates, takingWhole] do
    IO.println s!"{p.what}: {removalReads p}, failures={p.failures}"

#eval SuppliedCallStates.report "linked window return" [takingWhole]

local instance (p : SuppliedCallStates.Prog) : DecidableEq p.setting.Ty :=
  inferInstanceAs (DecidableEq MT)

/-- Both declarations must select the original one-element window.
Check the argument valuation before inspecting the supplied return. -/
private def removalTarget {σ : StateSetting} (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a b : ArrivalAt σ) (root : String) : Bool := Id.run do
  let some d := st.formal? root | return false
  let some (.ref base _) := a.capture d | return false
  let some ref := info.refs.lookup "window" | return false
  let memo := evalAll σ v st
  let selected := (tableCall st info "take_back").targets.filter fun t => (t.place v memo).isSome
  let [t] := selected | return false
  let len := base.below [Layout.len]
  let last := base.below [Layout.slots, 0]
  let writes := callPlaces σ st info v a.store
  return d.parameter == "p" && t.src.root == root && t.src.ref == st.canon ref &&
    t.place v memo == some (base, []) && writes.contains (root, len) && writes.contains (root, last) &&
    ownedAt a.store len == some (.int 64 false 1) && ownedAt b.store len == some (.int 64 false 0) &&
    ownedAt a.store last == some (.int 64 false 7) && (ownedAt b.store last).isNone

private def linkedCuts (p : SuppliedCallStates.Prog) (fn op : String) (expected : Nat := 1)
    (sourceCall : Bool := false) (readBack : Bool := false) : Except String Unit := do
  let some l := p.linked | throw "missing link"
  let some decl := l.src.fn? fn | throw s!"missing {fn}"
  let c := p.sym l
  let ks := p.carried_ l c (p.run l)
  let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev
    (a, witnessValuation l.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point }))
  let history := recordedWith (σ := p.setting) ValidityDigest.step
  let mut changed := 0
  let mut headers := 0
  let mut pending : List (ActId × String) := []
  for (k, i) in ks.zipIdx do
    let some f := atPoint k.prev | continue
    if f.point.fn != fn then continue
    let some st := Kernel.stateAt c p.derives (SPt.of f.point) | throw "missing state"
    let (a, v) := read k f
    let check := fun (ss : List Seen) => ss.all fun s =>
      s.ended.isEmpty && s.unheld.isEmpty && s.unlike.isEmpty && s.selected.all id
    unless check [seenOf st v a []] do throw s!"disagreement at {f.point.pos}"
    let rest := ks.drop (i + 1)
    let some (later, g, j) := rest.zipIdx.findSome? (fun (next, j) =>
      (atPoint next.prev).bind fun g => if g.act == f.act then some (next, g, j) else none) | continue
    let (arrival, u) := read later g
    let [edge] := (symEdgesOf l.prm (p.stateParams l) l.src decl f.point).filter
        (fun e => e.dst == g.point) | throw s!"expected one edge at {f.point.pos}"
    let (ss, before, b, w) ← cuts history fn u st a v edge.acts
    unless check ss do throw s!"before call at {f.point.pos}"
    pending := pending.filter fun (id, r) =>
      id != f.act || !edge.acts.any (fun act => match act with
        | .measureAt _ root [] "len" => root == r
        | _ => false)
    -- A header is passed on an edge, between two machine points.
    for passed in edge.passed do
      let .header pos := passed | continue
      let h : SPt := { fn, pos, tag := "header" }
      let .header .. := SymCode.into c h | throw s!"missing header at {pos}"
      let some hs := Kernel.stateAt c p.derives h | throw s!"missing header state at {pos}"
      let (atHeader, values, _) ← ArrivalMoments.walk id history c p.derives (arrival.store, arrival.history)
        u arrival.took (SPt.of f.point) a v (edge.passed.length + 2) h
      unless check [seenOf hs values atHeader []] do throw s!"disagreement at header {pos}"
      headers := headers + 1
    let some call := edge.call | continue
    let some (last, callee) := (rest.take j).reverse.findSome? (fun t => (atPoint t.prev).map (t.prev, ·))
      | throw "missing call frame"
    let some (.ok store events (.ret vs)) := SuppliedCallStates.rowOf l last [] callee
      | throw "missing return"
    let writes := callPlaces p.setting before call.info w b.store
    let some written := (writes.map (·.2)).foldlM (fun s q => s.put q (store.get? q)) b.store
      | throw "cannot apply written parts"
    let returned := { b with store := written, history := ValidityDigest.ofTrace (last.afterRow [] store events).trace }
    let next := callContinuation p.setting before call.info
    let values := placed ((renewed before w u).supply [(call.info.result, some (.owned (packResults vs)))]) returned
    let (after, _) ← cuts history fn u next returned values call.after
    unless check after do throw s!"after {call.info.callee}: {repr after}"
    let matchesTarget := match p.setting.rowOp call.info.callee with
      | some name => !sourceCall && name == op
      | none => sourceCall && call.info.callee == op
    if matchesTarget then
      let some (root, _) := writes.find? (fun (r, _) =>
        (before.formal? r).isSome && !ownWritesB before w returned r)
        | throw s!"{op} did not distinguish the old version"
      unless contentB next values root && ownWritesB next values returned root do
        throw s!"{op} left an absent, mistyped or stale version of {root}"
      if op == "take_back" then
        unless removalTarget before call.info w b returned root do
          throw "take_back selected the wrong window, length or slot"
      if readBack then
        -- Both calls in growing change length. Neither can use the
        -- unchanged-path alternative for the length word.
        let some d := before.formal? root | throw "missing window formal"
        let some h := b.capture d | throw "missing window capture"
        let some old := before.rootVer root | throw "missing window version"
        let some x := contentValue (evalAll p.setting w before) old | throw "missing old window"
        let some y := captureContents returned.store h | throw "missing returned window"
        unless (x.at? [Layout.len]).isSome && (y.at? [Layout.len]).isSome &&
            x.at? [Layout.len] != y.at? [Layout.len] do throw "expected a different length"
        pending := (f.act, root) :: pending
      changed := changed + 1
  unless pending.isEmpty do throw s!"missing length read after {op}"
  unless changed == expected do throw s!"{changed} changes by {op}, expected {expected}"
  if expected > 1 && headers ≤ expected then throw s!"only {headers} header visits"

#eval show IO Unit from do
  FirstCaseCorners.expectNone takingWhole.what <|
    CallForms.checkEnd takingWhole.text takingWhole.picks 7 (typed := takingWhole.typed)
  for p in [takingStates, takingWhole] do
    if let .error why := linkedCuts p "f" "take_back" then throw (IO.userError s!"{p.what}: {why}")

/-- The first removal shifts 7 to the front. The second must return it.
The length test is repeated after each trip around the loop. -/
private def draining : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  let stack := SuppliedCallStates.ownTy "Stack"
  let put : CallForms.Pick := ("place_back", [win, elem], [])
  { what := "remove through a window beside its owner's count"
    text := FirstCaseCorners.textOf [
      "struct Stack {", "  slots: Slots<u64, 4>;", "  count: u64;", "}", "",
      "fn drain(p: &Slots<u64, 4>, q: &Stack) -> made: u64 writes(p), writes(q.count) {",
      "  loop {",
      "    if p^.len == 0_u64 {", "      break;", "    }",
      "    let x = remove_at(window: p, index: 0_u64);",
      "    set q^.count = x;",
      "  }",
      "  return p^.len;", "}", "",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let w = slots_new::<u64, 4>();",
      "  place_back(window: &w, value: 3_u64);",
      "  place_back(window: &w, value: 7_u64);",
      "  let s = Stack(slots: move w, count: 0_u64);",
      "  let n = drain(p: &s.slots, q: &s);",
      "  if n == 0_u64 {", "    if s.count == 7_u64 {",
      "      return std::process::exit_status(code: 7_u8);", "    }", "  }",
      "  return std::process::exit_status(code: 1_u8);", "}"]
    picks := [("remove_at", [win, elem], []), ("slots_new", [elem], [.lit 4]), put, put]
    own := [("Stack", SuppliedCallStates.record [("slots", win), ("count", elem)])]
    tys := [("w", .owned win), ("s", .owned stack), ("p", .ref (.one win)), ("q", .ref (.one stack)),
            ("x", .owned elem), ("n", .owned elem)]
    through := [("drain", ["p"])]
    parts := [("drain", [("q", { path := [.field "count"] })])]
    typed := takingStates.typed
    env := SuppliedCallStates.ends 0 7 }

#eval SuppliedCallStates.report "window loop" [draining]

#eval show IO Unit from do
  let bad := CallForms.check (draining.linked.map (·.code)) draining.env 7
    [("std::process::exit_status", [CallForms.codeV 7])]
  FirstCaseCorners.expectNone draining.what bad
  if let .error why := linkedCuts draining "drain" "remove_at" 2 then throw (IO.userError why)

/-- Compare both sides of a source call that itself calls a supplied
instance. Both callers observe the new length through their own parameter. -/
private def growing : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  { what := "place through a source call"
    text := FirstCaseCorners.textOf [
      "fn push(p: &Slots<u64, 4>) -> made: u64 writes(p) contract {",
      "  requires p^.len < p^.cap;", "} {",
      "  place_back(window: p, value: 7_u64);",
      "  let x = p^.len;", "  return x;", "}", "",
      "fn grow(p: &Slots<u64, 4>) -> made: u64 writes(p) contract {",
      "  requires p^.len < p^.cap;", "} {",
      "  let n = push(p: p);",
      "  let y = p^.len;",
      "  if n == y {", "    return y;", "  }", "  return 0_u64;", "}", "",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let w = slots_new::<u64, 4>();",
      "  let z = grow(p: &w);",
      "  if z == 1_u64 {", "    if w.len == 1_u64 {",
      "      return std::process::exit_status(code: 7_u8);", "    }", "  }",
      "  return std::process::exit_status(code: 1_u8);", "}"]
    picks := [("place_back", [win, elem], []), ("slots_new", [elem], [.lit 4])]
    tys := [("w", .owned win), ("p", .ref (.one win)), ("x", .owned elem),
            ("n", .owned elem), ("y", .owned elem), ("z", .owned elem)]
    through := [("push", ["p"]), ("grow", ["p"])]
    typed := takingStates.typed
    env := SuppliedCallStates.ends 0 7 }

#eval SuppliedCallStates.report "window growth" [growing]

#eval show IO Unit from do
  FirstCaseCorners.expectNone growing.what <|
    CallForms.check (growing.linked.map (·.code)) growing.env 7
      [("std::process::exit_status", [CallForms.codeV 7])]
  for (fn, target) in [("push", "place_back"), ("grow", "push")] do
    if let .error why := linkedCuts growing fn target 1 (target == "push") true then throw (IO.userError s!"{fn}: {why}")

/-! ## Instances that fail

Each is an arrival of `oneArm 1` where one thing is taken away. -/

/-- One thing taken away from an arrival. -/
inductive Missing
  | nothing
  /-- The version's content. -/
  | content
  /-- Its content is of another type. -/
  | type
  /-- The parameter's binding has gone out of scope. -/
  | parameter
  /-- The store has another value where the row writes. -/
  | store
  deriving DecidableEq

/-- What is seen of `p` where the function starts, `missing` taken away: whether the
parameter is valid, its version has a content of its type, and the version is the
store where the row writes. -/
def atStart (text : String) (missing : Missing) : Option (Bool × Bool × Bool) :=
  match followRun DeclaredPlaces.params text with
  | .error _ => none
  | .ok r => r.carries.findSome? fun k => do
      let f ← atPoint k.prev
      guard (f.point.fn == "f")
      let st ← (r.stateOf f).toOption
      let (root, _) ← st.roots.find? fun x => (st.formal? x.1).isSome
      let d ← st.formal? root
      let a := r.read k f
      let v := r.value k f
      let v := match missing with
        | .content => { v with base := fun _ => none }
        | .type => { v with base := fun _ => some .unit }
        | _ => v
      let a ← match missing with
        | .parameter => do
          let p ← a.place d.parameter
          pure { a with history := a.history.push ⟨[], .scopeEnd [p.root], [], false⟩ }
        | .store => do
          let .ref p _ ← a.capture d | none
          let s ← a.store.put (p.below [0]) (some (.owned (.int 64 false 7)))
          pure { a with store := s }
        | _ => some a
      return (formalValid st a root, contentB st v root, ownWritesB st v a root)

#guard atStart (oneArm 1) .nothing == some (true, true, true)
#guard atStart (oneArm 1) .content == some (true, false, false)
#guard atStart (oneArm 1) .type == some (true, false, false)
#guard atStart (oneArm 1) .parameter == some (false, true, true)
#guard atStart (oneArm 1) .store == some (true, true, false)

end ReferentVersions
