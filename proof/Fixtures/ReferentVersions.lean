import Whitefoot.StateProof.CheckedOperands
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
private def takingProgram := include_str "Forwarded/take.wf"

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

#eval SuppliedCallStates.report "linked window return" [takingStates, takingWhole]

open Kernel.ObligationProblem in
private def readKeys {σ : StateSetting} (E : Env σ) : List String :=
  E.keys.filterMap fun
    | .read v path =>
      let labels := path.map fun
        | .sel i => reprStr E.labels[i]?
        | .sub _ => "index"
      some (reprStr E.vers[v]? ++ " " ++ String.intercalate "/" labels)
    | .ex x => some ("exists " ++ x)
    | _ => none

open Kernel.ObligationProblem in
private def lengthProblem {σ : StateSetting} (st : State σ) (root : String)
    (goal : Stated) (prepare : Bool := false) (direct : Bool := false) : Option (Bool × Nat × Nat) := do
  let us := goal.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let g ← goal.checkedValues σ m []
  let typed := mappedTyped st t m us
  let (t, bs) := if direct then (t, [])
    else if prepare then ContractMeasures.prepare t m (entryVersion st) us
    else pointMeasures st t m us
  guard t.WellFormed
  let g := ContractMeasures.stated bs g
  let made := mappedMade m us ++ ContractMeasures.suppliedNames t bs
  let p ← problemOf t typed [] true g [] made
  let E := envOf t typed made t.facts [] true g
  let ver ← st.rootVer root
  let (v, path) ← (E.nameVer (.node ver)).toOption
  let a ← (E.endAt {} v path (.measure "len")).toOption
  let .rel lit := p.goal | none
  let eqs := p.facts.filter fun f => match f.2 with
    | .eq _ => true
    | _ => false
  return (lit.atoms.contains a, eqs.length, (Der.complete p .negated).1.atomCount)

/-- A forwarded first read must use the length already named by the
requirement. Compare the actual problem with the direct read in that view. -/
private def takeProblems (p : SuppliedCallStates.Prog) (prepare : Bool := false) : Option ((Bool × Nat × Nat) × (Bool × Nat × Nat)) := do
  let l ← p.linked
  let c := p.sym l
  let (pt, before, info) ← c.owedCalls.find? fun (pt, _, info) => pt.fn == "f" && info.callee == "take_back#0"
  let st := (← Kernel.stateAt c p.derives pt).applyAll before
  let (root, d) ← st.known.head?
  let (view, args) := callArgView st info
  let [.holds _ _ direct _] := info.owed [.name d.parameter] | none
  let [.holds _ _ forwarded _] := info.owed args | none
  return (← lengthProblem view root direct (direct := true), ← lengthProblem view root forwarded prepare)

#eval show IO Unit from do
  for p in [takingWhole, takingStates] do
    let some (direct, forwarded) := takeProblems p | throw (IO.userError s!"{p.what}: no length problem")
    IO.println s!"{p.what}: direct {repr direct}, forwarded {repr forwarded}"
    unless direct.1 && direct == forwarded do throw (IO.userError s!"{p.what}: length problem changed")

-- Compare the prepared point independently of the production derivation.
#eval show IO Unit from do
  for p in [takingWhole, takingStates] do
    let some (direct, checked) := takeProblems p true | throw (IO.userError s!"{p.what}: missing prepared point")
    unless direct.1 && direct == checked do
      throw (IO.userError s!"{p.what}: prepared point {repr checked} differs from direct {repr direct}")

open Kernel.ObligationProblem in
private def returnProblem (p : SuppliedCallStates.Prog) (checked : Bool) (integrated := false) :
    Option ((Bool × Nat × Nat) × Bool × List String) := do
  let l ← p.linked
  let c := p.sym l
  let (pt, acts, info) ← c.owedCalls.find? fun (pt, _, info) => pt.fn == "f" && info.callee == "take_back#0"
  let before := (← Kernel.stateAt c p.derives pt).applyAll acts
  let (st, m) := callReadMap p.setting before info
  let [(param, ref)] := info.refs | none
  let (s, old) ← st.checkedBase before.rootVer ref (← m.entryDeref param) [] "len"
  let (t, cur) ← s.checkedBase s.rootVer ref (← m.deref param) [] "len"
  let some ⟨_, .val (.checkedMeasure _ first _), _⟩ := t.node? old | none
  let some ⟨_, .val (.checkedMeasure _ last _), _⟩ := t.node? cur | none
  let [(body, none)] := info.returnClauses | none
  let selected := { m with
    deref := fun _ => some (if checked then cur else last)
    entryDeref := fun _ => some (if checked then old else first) }
  let id := info.site ++ " postcondition 0"
  let (u, post) ← if integrated then do
      let continuation := callContinuation p.setting before info
      let fact ← continuation.facts.find? (·.id == id)
      let bases := fact.stated.reads.filterMap fun
        | .measure (.name y) "len" => some y
        | _ => none
      guard (bases.contains old && bases.contains cur)
      pure (continuation.readMeasures, fact.stated)
    else do
      let post ← body.checkedValues p.setting selected []
      pure ((t.addMapped id body selected .call).readMeasures, post)
  let problem ← problemOf u [] [] true post
  let E := envOf u [] [] u.facts [] true post
  let eqs := problem.facts.filter fun f => match f.2 with
    | .eq _ => true
    | _ => false
  let existing ← t.measureValue? first "len"
  guard (t.measureValue? last "len").isNone
  let existingVer ← (E.ver (.node existing)).toOption
  let existingAtom ← (E.key (.read existingVer [])).toOption
  let repeated ← E.reached.anyM fun n => do
    let .val (.measure x "len") := n.kind | return false
    if x != old then return false
    let v ← (E.ver (.node n.name)).toOption
    let a ← (E.key (.read v [])).toOption
    let w ← (E.ver (.node x)).toOption
    let b ← (E.endAt {} w [] (.measure "len")).toOption
    return a != existingAtom && eqs.any fun f => f.2.atoms.contains a && f.2.atoms.contains b
  let exitScalar ← u.measureValue? last "len"
  guard (existing != exitScalar && u.measureValue? first "len" == some existing)
  let again := u.readMeasures
  guard (again.nodes.length == u.nodes.length && again.measureValue? first "len" == some existing &&
    again.measureValue? last "len" == some exitScalar)
  let .rel goal := problem.goal | none
  let mut lengths : List Der.Atom := []
  let mut eligible := true
  for (x, scalar) in [(first, existing), (last, exitScalar)] do
    let some ⟨_, .val (.read version []), _⟩ := u.node? x | none
    eligible := eligible && u.measureAt? version [] "len" == some scalar
    let (v, path) ← (E.nameVer (.node x)).toOption
    let a ← (E.endAt {} v path (.measure "len")).toOption
    eligible := eligible && goal.atoms.contains a && !lengths.contains a
    lengths := a :: lengths
  eligible := eligible && eqs.any fun f => lengths.all fun a => f.2.atoms.contains a
  return ((repeated, eqs.length, (Der.complete problem .negated).1.atomCount), eligible, readKeys E)

#eval show IO Unit from do
  let some (direct, okD, ds) := returnProblem takingStates false | throw (IO.userError "missing direct return problem")
  let some (checked, okC, cs) := returnProblem takingStates true | throw (IO.userError "missing checked return problem")
  unless okD && okC && !checked.1 && checked == direct do
    let onlyDirect := ds.filter fun k => !cs.contains k
    let onlyChecked := cs.filter fun k => !ds.contains k
    throw (IO.userError s!"duplicate entry scalar, equalities, atoms: direct {repr direct}, checked {repr checked}
eligible {okD} {okC}
direct only {repr onlyDirect}
checked only {repr onlyChecked}")

private def mappedTake (p : SuppliedCallStates.Prog) : Option Bool := do
  let l ← p.linked
  let c := p.sym l
  let (pt, acts, info) ← c.owedCalls.find? fun (pt, _, info) => pt.fn == "f" && info.callee == "take_back#0"
  let before := (← Kernel.stateAt c p.derives pt).applyAll acts
  let (st, m) := callReadMap p.setting before info
  let [(body, none)] := info.returnClauses | none
  let .rel post ← body.checkedValues p.setting m [] | none
  let (t, bindings) := ContractMeasures.prepare st m before.rootVer body.readUses
  let (again, repeated) := ContractMeasures.prepare t m before.rootVer body.readUses
  let .rel direct ← body.checkedValues p.setting { m with
    deref := fun _ => (bindings.find? fun b => match b.base with
      | .name x => m.inputs.any fun i => !i.atEntry && i.name == x
      | _ => false).map (·.checked)
    entryDeref := fun _ => (bindings.find? fun b => match b.base with
      | .name x => m.inputs.any fun i => i.atEntry && i.name == x
      | _ => false).map (·.checked) } [] | none
  let rewritten := ContractMeasures.relation bindings post
  let delivered := ContractMeasures.posts t before st info m bindings
  let stored ← delivered.facts.find? (·.id == info.site ++ " postcondition 0")
  let .rel actual := stored.stated | none
  guard (delivered.WellFormed && delivered.nodes.length == t.nodes.length && actual.same rewritten)
  return t.WellFormed && bindings.length == 2 && t.nodes.length == again.nodes.length &&
    rewritten.same direct && rewritten.same (ContractMeasures.relation repeated post)

#eval show IO Unit from do
  unless mappedTake takingStates == some true do
    throw (IO.userError "repeated mapped take did not keep its two checked measures")

-- A deliberately mismatched batch still has both moments, but the named
-- observations now supply the opposite legs. Neither may be reused.
#eval show IO Unit from do
  let p := takingStates
  let some l := p.linked | throw (IO.userError "missing linked take")
  let c := p.sym l
  let some (pt, acts, info) := c.owedCalls.find? fun (pt, _, info) =>
      pt.fn == "f" && info.callee == "take_back#0" | throw (IO.userError "missing take call")
  let some start := Kernel.stateAt c p.derives pt | throw (IO.userError "missing call state")
  let before := start.applyAll acts
  let (st, m) := callReadMap p.setting before info
  let [(body, none)] := info.returnClauses | throw (IO.userError "missing return clause")
  let swapped := { m with inputs := m.inputs.map fun i => { i with atEntry := !i.atEntry } }
  let (t, bs) := ContractMeasures.prepare st swapped before.rootVer body.readUses
  unless m.inputs.length == 2 && bs.isEmpty && t.nodes.length == st.nodes.length do
    throw (IO.userError "a different input at the same moment authorized a checked measure")

-- Inspect the stored clause from the production continuation independently
-- of the hand-selected map in the two controls.
#eval show IO Unit from do
  let some (direct, okD, _) := returnProblem takingStates false | throw (IO.userError "missing direct control")
  let some (actual, okA, _) := returnProblem takingStates true true
    | throw (IO.userError "stored return lacks checked entry and exit reads or their direct scalars")
  unless okD && okA && !actual.1 && actual == direct do
    throw (IO.userError s!"stored return differs from direct control {repr actual} vs {repr direct}")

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

/-- The prelude states exit length plus one equals entry length. Inspect
both operands of the stored clause, including under a valuation that
preserves the decrement but changes only the two private observations. -/
private def takeLengths {σ : StateSetting} (st : State σ) (site : String)
    (v : SValuation) : List (Option Int) := Id.run do
  let some fact := st.facts.find? (·.id == site ++ " postcondition 0") | return []
  let memo := evalAll σ v st
  let names := fact.stated.reads.filterMap fun t => match t with
    | .measure (.name y) "len" => some y
    | _ => none
  return names.map fun y => do
    let ty ← st.tyOf y
    let w ← contentValue memo y
    σ.measure ty "len" w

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
      if op == "take_back" then
        let lengths := takeLengths next call.info.site
        let actual := lengths values
        unless actual == [some 0, some 1] do
          throw s!"stored exit and entry lengths from the call: {repr actual}"
        let m := (callReadMap p.setting before call.info).2
        if !m.inputs.isEmpty then
          let shifted := values.supply (m.inputs.map fun i =>
            let es := if i.atEntry then [8, 7] else [8]
            (i.name, some (.owned (StateCounter.CallValues.slots es 4))))
          let absent := values.supply (m.inputs.map fun i => (i.name, none))
          for input in m.inputs do
            let some ref := call.info.refs.lookup input.root | throw "missing reference"
            let versions := if input.atEntry then before.rootVer else next.rootVer
            let some (s, y) := next.checkedBase versions ref input.name [] "len"
              | throw s!"unresolved length of {input.name}"
            let read := fun v => contentValue (evalAll p.setting v s) y
            let some held := read values | throw s!"empty check for {input.name}"
            let some ty := s.tyOf y | throw "missing checked type"
            unless p.setting.measure ty "len" held == some (if input.atEntry then 1 else 0) &&
                (read shifted).isNone && (read absent).isNone do
              throw s!"wrong version for {input.name}"
          unless lengths absent == [none, none] do throw "missing inputs supplied a length"
          unless lengths shifted == [none, none] do
            throw s!"independent observations changed the stored lengths to {repr (lengths shifted)}"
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

/-- Both callers forward the window. Neither row names its entire content. -/
private def growingParts : SuppliedCallStates.Prog :=
  let parts : List (String × RowRegion) :=
    [("p", { path := [], selection := .measure "len" }),
     ("p", { path := [], selection := .window "next" })]
  { growing with
    what := "place through two partial rows"
    text := growing.text.replace "writes(p)" "writes(p.len), writes(p.next)"
    through := []
    parts := [("push", parts), ("grow", parts)] }

#eval SuppliedCallStates.report "window growth" [growing, growingParts]

#eval show IO Unit from do
  FirstCaseCorners.expectNone growing.what <|
    CallForms.check (growing.linked.map (·.code)) growing.env 7
      [("std::process::exit_status", [CallForms.codeV 7])]
  for (fn, target) in [("push", "place_back"), ("grow", "push")] do
    if let .error why := linkedCuts growing fn target 1 (target == "push") true then throw (IO.userError s!"{fn}: {why}")

private def forwarded (append : Bool) : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  let r := if append then "window" else "r"
  let parts : List (String × RowRegion) :=
    [(r, { path := [], selection := .measure "len" }),
     (r, { path := [], selection := .window "next" })]
  { what := if append then "append beside assignment" else "borrow beside another write"
    text := if append then include_str "Forwarded/append.wf" else include_str "Forwarded/element.wf"
    picks := [("place_back", [win, elem], []), ("slots_new", [elem], [.lit 4]), ("place_back", [win, elem], [])]
    tys := if append then
      [("old", .owned elem), (r, .ref (.one win)), ("v", .owned win), ("x", .owned elem)]
      else [(r, .ref (.one win)), ("w", .owned win), ("v", .owned elem), ("x", .ref (.one elem)), ("e", .ref (.one elem))]
    parts := if append then [("push_and_bump", parts)] else [("work", ("x", { path := [] }) :: parts)]
    typed := takingStates.typed
    env := SuppliedCallStates.ends 0 (if append then 4 else 3) }

#eval SuppliedCallStates.report "forwarded measures" [forwarded true, forwarded false]

#eval show IO Unit from do
  for append in [true, false] do
    let p := forwarded append
    let req := if append then "  requires window^.len < window^.cap;\n" else "  requires 0_u64 < r^.len;\n"
    let q := { p with text := p.text.replace req "" }
    let some l := q.linked | throw (IO.userError q.what)
    let c := q.sym l
    let calls := callRejections c q.derives
    let subs := subscriptRejections c q.derives
    IO.println s!"{q.what} without requirement: {q.refused}"
    unless (if append then !calls.isEmpty else !subs.isEmpty) do
      throw (IO.userError s!"{q.what}: missing refusal")

/-! ## Every form a clause reads a forwarded measure in

The call of `take_back` in `f` gives the read of the window through the
parameter and the forwarded one. Each form below is asked of the forwarded
length from the same form over the direct length and the other way round, so
only the length that the two share relates them. The direct goal is asked beside
it, and none is derived without the premise. An element is read through one of
the two in premise and goal alike, as only measures are shared. -/

private def lengthOf (s : Stated) : Option Term := s.reads.findSome? fun
  | .measure b "len" => some b
  | _ => none

/-- Each form with its premise and its goal, over the window whose length and the
window whose elements they read. -/
private def lengthForms (b e : Term) : List (String × Stated × Stated) :=
  let len := Term.measure b "len"
  let n (k : Int) := Term.lit 64 false k
  let i := Term.name "i"
  let least := Term.row "imin" [] (.cons len (.cons (n 3) .nil))
  let over (hi : Term) (guards : List Rel) (r : Rel) : Stated := .range ⟨"", [⟨"i", n 0, hi⟩], guards, [r]⟩
  let small : Rel := .cmp .lt (.index e i) (n 5)
  let alike (what : String) (s : Stated) := (what, s, s)
  [alike "a domain atom" (.rel (.defined "-defined" len (n 1))),
   alike "a domain query" (.rel (.bare (.row "cvt.defined" ["u64", "u8"] (.cons len .nil)))),
   alike "a row" (.rel (.cmp .lt least (n 2))),
   alike "a row of a row" (.rel (.cmp .lt (.row "imax" [] (.cons least (.cons len .nil))) (n 2))),
   ("the end of a range", .rel (.cmp .lt len (n 3)), over len [] (.cmp .lt i (n 3))),
   alike "the elements of a range" (over len [] small),
   alike "a guard of a range" (over (n 4) [.cmp .lt i len] small)]

/-- What is not as it should be of the forwarded and of the direct reads. -/
private def formProblems (p : SuppliedCallStates.Prog) : Option (List String) := do
  let l ← p.linked
  let c := p.sym l
  let (pt, before, info) ← c.owedCalls.find? fun (pt, _, info) => pt.fn == "f" && info.callee == "take_back#0"
  let st := (← Kernel.stateAt c p.derives pt).applyAll before
  let (_, d) ← st.known.head?
  let (view, args) := callArgView st info
  let [.holds _ _ direct _] := info.owed [.name d.parameter] | none
  let [.holds _ _ forwarded _] := info.owed args | none
  let own ← lengthOf direct
  let passed ← lengthOf forwarded
  guard (!own.beq passed)
  let ask := ObligationProblem.derivesHeld view
  let forms := lengthForms own own |>.zip (lengthForms own passed) |>.zip (lengthForms passed passed)
  return forms.flatMap fun (((what, p1, g1), (_, p2, g2)), (_, p3, g3)) =>
    (if ask [p1] g1 then [] else [s!"{what}: the direct read is not derived"]) ++
    (if ask [p2] g3 then [] else [s!"{what}: the forwarded read is not derived"]) ++
    (if ask [p3] g2 then [] else [s!"{what}: the direct read is not derived from the forwarded one"]) ++
    (if ask [] g1 || ask [] g3 then [s!"{what}: derived from nothing"] else [])

#eval show IO Unit from do
  let bad := [takingStates, takingWhole].flatMap fun p => match formProblems p with
    | some bad => bad.map (s!"{p.what}: " ++ ·)
    | none => [s!"{p.what}: no forwarded length"]
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- Whether the basis alone decides what a call requires of the direct and of the
forwarded read, which a certificate for it would be redundant by [DER-3]. -/
private def basisOfTake (p : SuppliedCallStates.Prog) : Option (Bool × Bool) := do
  let l ← p.linked
  let c := p.sym l
  let (pt, before, info) ← c.owedCalls.find? fun (pt, _, info) => pt.fn == "f" && info.callee == "take_back#0"
  let st := (← Kernel.stateAt c p.derives pt).applyAll before
  let (_, d) ← st.known.head?
  let (view, args) := callArgView st info
  let [.holds _ _ direct _] := info.owed [.name d.parameter] | none
  let [.holds _ _ forwarded _] := info.owed args | none
  return (Kernel.basisDecides view direct, Kernel.basisDecides view forwarded)

#guard basisOfTake takingStates == some (true, true)
#guard basisOfTake takingWhole == some (true, true)
#guard basisOfTake { takingStates with text := takingProgram.replace "p^.len > 0_u64" "p^.len >= 0_u64" } ==
  some (false, false)

/-! ## What a measure observation establishes -/

open ChapterSettingCases (storage full window slotsT)

-- Local layout control only. No source parameter is claimed to have
-- this type and mode together. A captured list contains just its elements.
private def capturedLayout (ty : ChapterSettingCases.σ.Ty) (walks : Bool) : Bool := Id.run do
  let p := Place.binding ([], 0) "container"
  let q : Place := ⟨p.root, [0]⟩
  let s : Store := { acts := [([], 0)], roots := [(p.root, .owned (.agg false 0 (Parts.ofList [some window])))] }
  let h := Held.range p.run [q] []
  let some V := captureContents s h | return false
  let path : SPath := [.index "i"]
  let memo : List (String × Option Held) :=
    [("i", some (.owned (.int 64 false 0))), ("v", some (.owned V))]
  let some u := ownedAt s q | return false
  let actual := readContent ChapterSettingCases.σ memo (fun _ => some ty) "v" path
  return captureTyped ChapterSettingCases.σ ty (some .run) s p h &&
    selectedPlace ChapterSettingCases.σ s (contentIndex memo) ty h path == some q &&
    ChapterSettingCases.σ.measure (.owned slotsT) "len" u == some 2 &&
    (if walks then actual == some (.owned u) else actual.isNone)

#guard capturedLayout (.owned (.run false slotsT)) true
#guard capturedLayout (.owned (.run true slotsT)) true
#guard (ChapterSettingCases.σ.listedLayout (.owned (.run false slotsT))).isSome
#guard (ChapterSettingCases.σ.listedLayout (.owned (.run true slotsT))).isSome
#guard (ChapterSettingCases.σ.listedLayout (.owned (Ty.prelude "Slots" [slotsT]))).isNone
#guard capturedLayout (.owned (Ty.prelude "Slots" [slotsT])) false

/-- Compare a version with the store through a length-only row and through
a whole read. The extra occupied slot is outside the filled prefix. -/
private def observedWindow (w : Owned) (whole : Bool) : Bool :=
  let d : FormalReads :=
    { parameter := "p", capture := "&p", mode := none, params := ["p"], byValue := [], result := "out"
      reads := [{ path := [], selection := if whole then .whole else .measure "len" }]
      writes := [], requirements := [], postconditions := [] }
  let st : State ChapterSettingCases.σ :=
    { nodes := [⟨"now", .ver .base, .owned slotsT⟩, ⟨entryVerName "p^", .ver .base, .owned slotsT⟩]
      roots := [("p^", "now")], known := [("p^", d)] }
  let p := Place.binding ([], 0) "w"
  let s : Store := { acts := [([], 0)], roots := [(p.root, .owned window)] }
  let memo : List (String × Option Held) :=
    [("now", some (.owned w)), (entryVerName "p^", some (.owned window)),
      ("&p", some (.ref p [])), (entryVerName "p", some (.ref p []))]
  st.measureKnown "p^" [] "len" && !st.versionRead "p^" [] || whole
    |> fun known => known && formalAgreement st d memo s s "p^" "now" p

private def extraSlot := storage 2 4 0 (full [5, 6, 7] ++ [none])

#guard observedWindow window true
#guard observedWindow extraSlot false && !observedWindow extraSlot true && !ChapterSettingCases.typed slotsT extraSlot
#guard !observedWindow (storage 1 4 0 (full [5] ++ [none, none, none])) false

/-- At a join only the selected version has content. The two branches
give different lengths. The second version also differs from the actual
window in a part a length read cannot observe. -/
private def joinedWindows (both : Bool) : State ChapterSettingCases.σ :=
  let desc := fun (x : String) (known : Bool) =>
    let d : FormalReads :=
      { parameter := x, capture := "&" ++ x, mode := none, params := ["a", "b"], byValue := [], result := "out"
        reads := if known then [{ path := [], selection := .measure "len" }] else []
        writes := [], requirements := [], postconditions := [] }
    (x, d)
  let ref := fun (x : String) =>
    SVal.ref [{ cond := [], root := x, ver := x ++ "0", path := [] }]
  { nodes := [⟨"observation", .val .own, .owned slotsT⟩,
              ⟨"arg", .val (.read "joined" []), .ref (.one slotsT)⟩,
              ⟨"joined", .ver (.joined "j" ["left", "right"]), .ref (.one slotsT)⟩,
              ⟨"left", .ver (.value "&a"), .ref (.one slotsT)⟩,
              ⟨"right", .ver (.value "&b"), .ref (.one slotsT)⟩,
              ⟨"&a", .val (ref "a"), .ref (.one slotsT)⟩, ⟨"&b", .val (ref "b"), .ref (.one slotsT)⟩,
              ⟨"a0", .ver .base, .owned slotsT⟩, ⟨"b0", .ver .base, .owned slotsT⟩]
    roots := [("a", "a0"), ("b", "b0")], known := [desc "a" true, desc "b" both]
    joins := [([], "j", [0, 1])] }

-- A local mapping control. Both versions allow the read. Changing
-- only the second layout must never turn the first arm into a singleton.
private def projectedWindows (layout : Ty) : State ChapterSettingCases.σ :=
  let st := joinedWindows true
  let d : FormalReads :=
    { parameter := "b", capture := "capture", mode := some .run, params := ["a", "b"]
      byValue := [], result := "out", reads := [{ path := [], selection := .whole }]
      writes := [], requirements := [], postconditions := [] }
  let target : RefTarget :=
    { cond := [], root := "b", ver := "b0", path := [.index "i"], projection := some "capture" }
  let nodes := st.nodes.map fun n =>
    if n.name == "&b" then { n with kind := .val (.ref [target]) }
    else if n.name == "b0" then { n with ty := .owned layout }
    else n
  { st with
    nodes := nodes ++ [⟨"i", .val .own, .owned Ty.u64⟩]
    known := ("b", d) :: st.known.filter (fun pair => pair.1 != "b") }

private def joinedLayout (layout : Ty) (reuse : Bool) : Bool := Id.run do
  let st := projectedWindows layout
  let some (_, _, reads) := st.refReads "arg" [] (some "len") | return false
  return reads.length == 2 && (st.measureSource st.rootVer "arg" [] "len").isSome == reuse &&
    (st.checkedBase st.rootVer "arg" "observation" [] "len").isSome == reuse

#guard joinedLayout (.run false slotsT) true
#guard joinedLayout (.run true slotsT) true
#guard joinedLayout (Ty.prelude "Slots" [slotsT]) false

-- Entries offsets follow the capture, including when the type has no
-- listed layout. The slot reached here has type Option<Slots<u8>>.
private def entriesLayout : Bool := Id.run do
  let st := projectedWindows (Ty.prelude "Entries" [slotsT])
  let target : RefTarget :=
    { cond := [], root := "b", ver := "b0", path := [.index "i"], projection := some "capture" }
  let some read := st.refReadAt (.owned (Ty.option slotsT)) "arg" [] "&b" target | return false
  return read.source.isSome && st.measureLayout read &&
    (st.tyOf read.version).any (fun ty => (ChapterSettingCases.σ.listedLayout ty).isNone)

#guard entriesLayout

-- A saved input and the current root can have different layout evidence
-- in this local state. Check the version actually used for each request.
private def savedLayout (current saved : Ty) (reuse : Bool) : Bool := Id.run do
  let st := projectedWindows current
  let st := st.addNode "saved" (.ver .base) (.owned saved)
  let entry := fun r => if r == "b" then some "saved" else st.rootVer r
  let some (_, _, ordinary) := st.refReads "arg" [] (some "len") | return false
  if ordinary.length != 2 || !(ordinary.any fun r => r.version == "b0") then return false
  if (st.measureSource st.rootVer "arg" [] "len").isSome == reuse then return false
  if (st.checkedBase entry "arg" "observation" [] "len").isSome != reuse then return false
  match st.measureSource entry "arg" [] "len" with
  | none => return !reuse
  | some (_, .refRead reads _) =>
    return reuse && reads.length == 2 && reads.any (fun r => r.version == "saved") &&
      reads.any (fun r => r.version == "a0")
  | _ => return false

#guard savedLayout (.run false slotsT) (Ty.prelude "Slots" [slotsT]) false
#guard savedLayout (Ty.prelude "Slots" [slotsT]) (.run true slotsT) true

private def checkJoined : Bool := Id.run do
  let st := joinedWindows true
  let missing := joinedWindows false
  if (missing.checkedBase missing.rootVer "arg" "observation" [] "len").isSome ||
      (st.checkedBase st.rootVer "arg" "observation" [] "cap").isSome ||
      (st.refReads "arg" []).isSome then return false
  let some (t, x) := st.checkedBase st.rootVer "arg" "observation" [] "len" | return false
  let some (t', y) := t.checkedBase t.rootVer "arg" "observation" [] "len" | return false
  if x != y || t.nodes.length != t'.nodes.length then return false
  let short := storage 1 4 0 (full [5] ++ [none, none, none])
  return [false, true].all fun right =>
    let v : SValuation :=
      { took := fun j => if j == "j" then some (if right then 1 else 0) else none
        place := fun r => some (.binding ([], 0) r)
        base := fun n => if n == (if right then "b0" else "a0") then some (if right then extraSlot else short) else none
        own := fun _ => none }
    let read := fun w =>
      contentValue (evalAll ChapterSettingCases.σ (v.supply [("observation", some (.owned w))]) t) x
    decide (read (if right then window else short) = some (if right then window else short)) &&
      (read (if right then short else window)).isNone

#guard checkJoined

/- A conditional record does not constrain a choice made outside its
condition. Check the contract selection and the version selection together,
for that choice and for the input the record lists. -/
#eval show IO Unit from do
  let base := joinedWindows true
  let entries : List (SNode ChapterSettingCases.σ) := ["a", "b"].flatMap fun x =>
    [⟨entryVerName ("param" ++ x), .ver (.value ("&" ++ x)), .ref (.one slotsT)⟩,
     ⟨entryVerName x, .ver .base, .owned slotsT⟩]
  let st := { base with nodes := entries ++ base.nodes
                        known := base.known.map fun (r, d) => (r, { d with parameter := "param" ++ r })
                        joins := [([⟨"outer", 0⟩], "j", [0])] }
  let place := fun x => Place.binding ([], 0) x
  let store : Store := { acts := [([], 0)], roots := ["a", "b"].map fun x => ((place x).root, .owned window) }
  for (outer, input, root) in [(1, 1, "b"), (1, 0, "a"), (0, 0, "a")] do
    let v : SValuation :=
      { took := fun j => [("outer", outer), ("j", input)].lookup j
        place := fun x => some (place x)
        base := fun _ => some window
        own := fun x => if x == "observation" then some (.owned window) else none }
    let a : ArrivalAt ChapterSettingCases.σ :=
      ⟨store, store, ValidityDigest.ofTrace #[], v.place, v.took⟩
    let issues := (checkCovers ChapterSettingCases.σ st a v (fun _ => "")).problems
    unless st.WellFormed && issues.isEmpty do throw (IO.userError s!"join setup: {st.WellFormed}, {issues}")
    let memo := evalAll ChapterSettingCases.σ v st
    let [target] := (st.targetsOf st.nodes.length "arg").filter (RefTarget.selected v memo)
      | throw (IO.userError "no unique contract target")
    let some h := contentIn memo "arg" | throw (IO.userError "no argument")
    unless target.root == root && targetAt ChapterSettingCases.σ st v store target h (.owned slotsT) do
      throw (IO.userError "unexpected contract target")
    let [selected] := st.selectedReadTargets "arg" v memo
      | throw (IO.userError "inactive record removed the selected input")
    unless selected.root == root && v.holds selected.cond && (st.refReads "arg" [] (some "len")).isSome do
      throw (IO.userError "ordinary length lost its selected version")
    let some (t, y) := st.checkedBase st.rootVer "arg" "observation" [] "len"
      | throw (IO.userError "missing checked length")
    unless decide (contentValue (evalAll ChapterSettingCases.σ v t) y = some window) do
      throw (IO.userError s!"contract selects {root} but the checked length lost its selected version")

/- These are local selection witnesses. Only a protects its length.
The same inner join is reached under distinct guards. -/
private def sharedWindows (parents : Nat) (missing : Option Nat) : State ChapterSettingCases.σ :=
  let base := joinedWindows false
  let entries : List (SNode ChapterSettingCases.σ) := ["a", "b"].flatMap fun x =>
    [⟨entryVerName ("param" ++ x), .ver (.value ("&" ++ x)), .ref (.one slotsT)⟩,
     ⟨entryVerName x, .ver .base, .owned slotsT⟩]
  let nodes : List (SNode ChapterSettingCases.σ) :=
    [⟨"top", .ver (.joined "top" (List.replicate parents "outer" ++ ["left"])), .ref (.one slotsT)⟩,
     ⟨"outer", .ver (.joined "outer" ["joined", "joined", "left"]), .ref (.one slotsT)⟩]
  let guards : List Cond := if parents == 0 then [[]] else
    (List.range parents).map fun i => [⟨"top", i⟩]
  let restrictions := guards.flatMap fun g => [0, 1].map fun i => g ++ [⟨"outer", i⟩]
  let records : List (Cond × String × List Nat) := restrictions.zipIdx.filterMap fun (g, i) =>
    if missing == some i then none else some (g, "j", [0])
  { base with
      nodes := nodes ++ entries ++ base.nodes
      known := base.known.map fun (r, d) => (r, { d with parameter := "param" ++ r })
      joins := ([], "top", List.range (parents + 1)) :: ([], "outer", [0, 1, 2]) :: records }

private def sharedRead (st : State ChapterSettingCases.σ) (root : String)
    (top outer j : Nat) (expected : String) : Bool := Id.run do
  let v : SValuation :=
    { took := fun x => [("top", top), ("outer", outer), ("j", j)].lookup x
      place := fun r => some (.binding ([], 0) r)
      base := fun n => if n == expected ++ "0" then some window else none
      own := fun x => if x == "observation" then some (.owned window) else none }
  unless st.WellFormed && st.joins.all (fun (g, k, ins) =>
      !v.holds g || (v.took k).any ins.contains) do return false
  let memo := evalAll ChapterSettingCases.σ v st
  let [target] := (st.targetsOf st.nodes.length root).filter (RefTarget.selected v memo) | return false
  let [selected] := st.selectedReadTargets root v memo | return false
  unless target.root == expected && selected.root == expected && v.holds selected.cond do return false
  let direct := st.refReads root [] (some "len")
  let source := st.measureSource st.rootVer root [] "len"
  let checked := st.checkedBase st.rootVer root "observation" [] "len"
  if expected == "b" then
    return direct.isNone && source.isNone && checked.isNone &&
      decide (contentValue memo "observation" = some window)
  let some (_, targets) := st.readTargets root | return false
  let some (t, y) := checked | return false
  return direct.isSome && source.isSome && targets.all (fun e => e.2.root == "a") &&
    decide (contentValue (evalAll ChapterSettingCases.σ v t) y = some window)

private def sharedCases (parents : Nat) : Bool :=
  let root := if parents == 0 then "outer" else "top"
  let count := max 1 parents
  let st := sharedWindows parents none
  (List.range count).all (fun i =>
    [0, 1, 2].all fun k => sharedRead st root i k 0 "a") &&
  (parents == 0 || sharedRead st root parents 1 1 "a")

private def withoutRestriction (parents i : Nat) : Bool :=
  let root := if parents == 0 then "outer" else "top"
  sharedRead (sharedWindows parents (some i)) root (i / 2) (i % 2) 1 "b"

#guard sharedCases 0
#guard sharedCases 1
#guard sharedCases 2
#guard (List.range 2).all (withoutRestriction 0)
#guard (List.range 2).all (withoutRestriction 1)
#guard (List.range 4).all (withoutRestriction 2)
-- The same choice of right is excluded while its record is active.
#guard !(sharedRead (sharedWindows 0 none) "outer" 0 0 1 "b")

/-- A record without a condition leaves left as the only input. -/
private def alwaysLeft : State ChapterSettingCases.σ :=
  let st := sharedWindows 0 (some 0)
  { st with joins := ([], "j", [0]) :: st.joins }

#guard [0, 1, 2].all fun i => sharedRead alwaysLeft "outer" 0 i 0 "a"
#guard !(sharedRead alwaysLeft "outer" 0 0 1 "b")
#guard sharedRead (sharedWindows 1 none) "outer" 1 1 1 "b"
#guard sharedRead (sharedWindows 2 none) "outer" 2 1 1 "b"

-- The map knows both names, but only i has a requested observation.
private def indexMap : ReadMap :=
  { name := fun x => some ("mapped " ++ x)
    requests := some [⟨[], "i", .name "i", none⟩] }

#guard ContractMeasures.mappedIndices indexMap [.field "head"]
#guard ContractMeasures.mappedIndices indexMap [.index "mapped i", .index "mapped i"]
#guard !(ContractMeasures.mappedIndices indexMap [.index "mapped i", .index "mapped j"])

#eval show IO Unit from do
  let ty := ChapterSettingCases.pairT
  let st : State ChapterSettingCases.σ :=
    { nodes := [⟨"actual", .val .own, .owned ty⟩,
                ⟨"arg", .val (.ref [{ cond := [], root := "r", ver := "prior", path := [] }]), .ref (.one ty)⟩,
                ⟨"prior", .ver .base, .owned ty⟩]
      roots := [("r", "prior")] }
  unless st.WellFormed do throw (IO.userError "field setup")
  let some (t, _) := st.checkedBase st.rootVer "arg" "actual" [.field "head"] "len"
    | throw (IO.userError "field measure not resolved")
  unless t.WellFormed do throw (IO.userError "field read of the private observation is not well formed")

#print axioms Kernel.StateProof.plain_measure_source
#print axioms Kernel.StateProof.checkedBase_keeps
#print axioms Kernel.StateProof.Growing.checkedMeasure_keeps
#print axioms Kernel.StateProof.Growing.checkedMeasure_agrees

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
