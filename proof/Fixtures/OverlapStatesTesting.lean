import Fixtures.OverlapStates
import Whitefoot.MemberSteps
import Whitefoot.DescribeProof.ObjectPrefix
import Whitefoot.DescribeProof.MemberFrames

/-!
# More programs with overlap sites, executed in order

The programs here put a site where `Fixtures/OverlapStates.lean` puts none:
beside another site, at a join both of whose arms end in one, before a trailing
invariant, and at the end of a loop that writes a part of a reference
parameter's referent. Each runs with statements that keep their calls' results
and with statements that release them. At every arrival:

- the edges of the symbolic code lead there from the activation's arrival
  before it, and the state there covers it [STATE-1] (`Subject.failures`);
- the version of each root follows the store (`versionsFollow`) [STATE-3,
  STATE-5].

The controls are a header that lists another field than the one its loop writes,
and a state that keeps a version from before an assignment.
The last part supplies sites whose members do not follow each other directly
[PAR-1, WAIT-3].
-/

namespace OverlapStatesTesting

open Kernel Fixture OverlapStatesProbe

/-! ## The check of a run -/

/-- The arrivals at which the edges lead to a valuation under which a root's
version does not follow the store. -/
def drifted {σ : StateSetting} [DecidableEq σ.Ty] (S : Subject σ) : List String :=
  S.steps.filterMap fun s =>
    match s.value, S.state (SPt.of s.here.frame.point) with
    | some v, some st =>
      if versionsFollow σ st v (S.read s.here) then none else some s!"a version does not follow the store at {label s.here}"
    | _, _ => none

/-- A subject with these sites in place of the judgment's. -/
def withSites {σ : StateSetting} (S : Subject σ) (sites : List SourceSite) : Subject σ :=
  { S with code := { S.code with sites } }

/-- What fails of a run whose members that are calls are to begin at `entries`, in order. -/
def failuresOf {σ : StateSetting} [DecidableEq σ.Ty] (S : Subject σ) (entries : List (String × SPos)) : List String :=
  -- Nested calls enter with a statement member's frame (siteMember).
  let begun := S.run.visits.filterMap fun v => do
    let p := v.frame.point
    guard (p.phase == 0)
    if p.callAct?.isNone then
      let w ← p.inside
      guard (w.region == p.pos)
      let f ← S.code.base.source.fn? p.fn
      let pi ← posInfo f p.pos
      guard (callStatement S.code.base.params S.code.base.source pi.stmt)
    return (p.fn, p.pos)
  let ms := inOrder S.code
  S.failures ++ S.projectionFailures ++ drifted S ++ rowFailures ms S.code ++ frameFailures ms ++
    if begun == entries then [] else [s!"the members begun are {begun}"]

/-- Check the derived sites including nesting, with results kept and released. -/
def derived (what source : String) (sites : List SourceSite) (entries : List (String × SPos)) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => [s!"{what}: the source has no tree"]
  | some tree =>
    ((if (subject tree).code.sites == sites then [] else [s!"the sites are {reprStr (subject tree).code.sites}"]) ++
      failuresOf (subject tree) entries ++
      (failuresOf (subjectReleasing tree) entries).map ("released: " ++ ·)).map (s!"{what}: " ++ ·)

/-! ## Sites beside other sites, joins and invariants -/

def two : List String := ["  let left = 0_u64;", "  let right = 0_u64;"]

/-- Three calls that each write a binding of their own. -/
def threeText : String := text [] (two ++ ["  let last = 0_u64;", "  store(slot: &left, value: 3_u64);",
  "  store(slot: &right, value: 5_u64);", "  store(slot: &last, value: 7_u64);", "  let sum = left +wrap last;"])

/-- Four calls, the third of which writes what the first does: the last
member of one site leads to the launch of the other. -/
def adjacentText : String := text [] (two ++ ["  store(slot: &left, value: 3_u64);", "  store(slot: &right, value: 5_u64);",
  "  store(slot: &left, value: 4_u64);", "  store(slot: &right, value: 6_u64);", "  let sum = left +wrap right;"])

/-- Both arms of a conditional end in a site, and one begins at their join. -/
def armsText (first : String) : String := text [] ([s!"  let left = {first};", "  let right = 0_u64;",
  "  if left == 0_u64 {", "    store(slot: &left, value: 1_u64);", "    store(slot: &right, value: 2_u64);",
  "  } else {", "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 4_u64);", "  }",
  "  store(slot: &left, value: 5_u64);", "  store(slot: &right, value: 6_u64);", "  let sum = left +wrap right;"])

/-- A site followed by the invariant that ends its block, whose scope the
way from the last member leaves too. -/
def trailingText : String := text [] ["  let one = 0_u64;", "  if one == 0_u64 {", "    let left = 0_u64;",
  "    let right = 0_u64;", "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 5_u64);",
  "    invariant kept: one == 0_u64;", "  }", "  let sum = one +wrap one;"]

/-- A site at the end of an arm at the end of a loop's body. -/
def armInLoopText : String := text [] (two ++ ["  for (i in 0_u64..2_u64) {", "    if i == 1_u64 {",
  "      store(slot: &left, value: i);", "      store(slot: &right, value: 5_u64);", "    }", "  }",
  "  let sum = left +wrap right;"])

/-- An ordinary loop whose body ends in a site that writes the body's own
bindings: the back edge leaves their scope. -/
def backEdgeText : String := text [] ["  let k = 0_u64;", "  loop {", "    if k == 2_u64 {", "      break;", "    }",
  "    set k = k +wrap 1_u64;", "    let left = 0_u64;", "    let right = 0_u64;", "    store(slot: &left, value: k);",
  "    store(slot: &right, value: 5_u64);", "  }"]

def at_ (first : SPos) (count : Nat := 2) : SourceSite := { fn := "main", first, count }
def main (ps : List SPos) : List (String × SPos) := ps.map ("main", ·)

def trailingSites : List SourceSite :=
  let parent := SoloMember.statement [1] [1]
  let a := [1, 0, 0]
  let b := [1, 0, 2]
  let paths : List (List SoloMember) := [[parent, .statement a a], [parent, .statement a [1, 0, 1]],
    [parent, .statement b b], [parent, .statement b [1, 0, 3]]]
  [{ at_ [1] with inner := paths }, { at_ a with outer := [parent] }, { at_ b with outer := [parent] }]

def armSites : List SourceSite :=
  let parent := SoloMember.iteration [2]
  let a := [2, 0, 0, 0, 0]
  let paths : List (List SoloMember) := [[parent, .statement a a], [parent, .statement a [2, 0, 0, 0, 1]]]
  [at_ [0], { fn := "main", first := [2], form := .loop, inner := paths }, { at_ a with outer := [parent] }]

#eval show IO Unit from do
  let bad := derived "three members" threeText [at_ [0] 3, at_ [3] 3] (main [[3], [4], [5]]) ++
    derived "two sites in a row" adjacentText [at_ [0], at_ [2], at_ [4]] (main [[2], [3], [4], [5]]) ++
    derived "a site after sites in both arms, the first taken" (armsText "0_u64")
      [at_ [0], at_ [3], at_ [2, 0, 0], at_ [2, 1, 0]] (main [[2, 0, 0], [2, 0, 1], [3], [4]]) ++
    derived "a site after sites in both arms, the second taken" (armsText "1_u64")
      [at_ [0], at_ [3], at_ [2, 0, 0], at_ [2, 1, 0]] (main [[2, 1, 0], [2, 1, 1], [3], [4]]) ++
    derived "a site before a trailing invariant" trailingText trailingSites
      (main [[1, 0, 2], [1, 0, 3]]) ++
    derived "a site in an arm that ends a loop's body" armInLoopText armSites
      (main [[2, 0, 0, 0, 0], [2, 0, 0, 0, 1]]) ++
    derived "a site before a back edge that leaves a scope" backEdgeText
      [at_ [1, 0, 1] 3, at_ [1, 0, 4]]
      (main [[1, 0, 4], [1, 0, 5], [1, 0, 4], [1, 0, 5]])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## Loops that write a part of a parameter's referent -/

/-- A loop over the parameters `p`, `a` and `b` that runs `extra`, then the
two calls `calls`, whose return the back edge follows. -/
def partText (extra calls : List String) : String :=
  "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nstruct Outer {\n  mark: u64;\n  pair: Pair;\n}\n\n" ++
  "".intercalate (stores.map (· ++ "\n")) ++
  "fn bump(p: &Outer, value: u64) -> result: unit writes(p.pair.left) {\n  set p^.pair.left = value;\n  return unit;\n}\n\n" ++
  "fn turn(p: &Outer, a: &u64, b: &u64) -> result: unit writes(p), writes(a), writes(b) {\n" ++
  "  for (i in 0_u64..2_u64) {\n" ++ "".intercalate ((extra ++ calls).map ("    " ++ · ++ "\n")) ++ "  }\n  return unit;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let inner = Pair(left: 1_u64, right: 7_u64);\n" ++
  "  let p = Outer(mark: 9_u64, pair: inner);\n  let a = 0_u64;\n  let b = 0_u64;\n  turn(p: &p, a: &a, b: &b);\n" ++
  "  let kept = p.pair.right;\n  return std::process::exit_status(code: 0_u8);\n}\n"

def outside : List String := ["store(slot: a, value: i);", "store(slot: b, value: 5_u64);"]

/-- The run of such a loop with its last two statements, from index `first`,
supplied as a site. -/
def part (what : String) (extra calls : List String) (first : Nat) : List String :=
  match DeclaredPlaces.treeOf (partText extra calls) with
  | none => [s!"{what}: the source has no tree"]
  | some tree =>
    let sites : List SourceSite := [{ fn := "turn", first := [0, 0, first], count := 2 }]
    let entries := [("turn", [0, 0, first]), ("turn", [0, 0, first + 1])]
    (failuresOf (withSites (subject tree) sites) (entries ++ entries) ++
      (failuresOf (withSites (subjectReleasing tree) sites) (entries ++ entries)).map ("released: " ++ ·)).map
        (s!"{what}: " ++ ·)

#eval show IO Unit from do
  let bad := part "a field below a field" ["set p^.pair.left = i;"] outside 1 ++
    part "a write on one way through the body" ["if i == 0_u64 {", "  set p^.pair.left = 4_u64;", "}"] outside 1 ++
    part "two fields at two depths" ["set p^.mark = i;", "set p^.pair.right = i;"] outside 2 ++
    part "a field set whole beside a part of it" ["set p^.pair.left = i;", "set p^.pair = Pair(left: 2_u64, right: i);"]
      outside 2 ++
    part "a call given the whole referent that writes a part" ["bump(p: p, value: i);"] outside 1 ++
    part "a loop in the loop" ["for (j in 0_u64..2_u64) {", "  set p^.pair.left = j;", "}"] outside 1 ++
    part "members that write the parts" [] ["store(slot: &p^.pair.left, value: i);", "store(slot: &p^.mark, value: 5_u64);"] 0
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- The run of a loop that sets `pair.left`, with two changes made to its
symbolic code.

- The header lists `pair.right` instead. Its state does not cover the arrival,
  since STATE-1 compares a version with the store at the places the function's
  row names, so `Subject.failures` reports the step.
- The state after the assignment keeps the version its referent had before it,
  and has no row to compare it at. The state covers the arrival then and every
  step passes, so `drifted` alone reports it. -/
def partControl : List String :=
  match DeclaredPlaces.treeOf (partText ["set p^.pair.left = i;"] outside) with
  | none => ["the source has no tree"]
  | some tree =>
    let S := withSites (subject tree) [{ fn := "turn", first := [0, 0, 1], count := 2 }]
    let other := fun (h : HeaderInfo) => { h with writes := h.writes.map fun (r, c) =>
      (r, if c.path == [.field "pair", .field "left"] then { c with path := [.field "pair", .field "right"] } else c) }
    let sym := { S.F.sym with table := S.F.sym.table.map fun (q, i) =>
      (q, match i with | .header e acts h => .header e acts (other h) | i => i) }
    let wrong := { S with F := { S.F with sym }, states := Kernel.statesOf sym srcDerives }
    let after := SPt.of { fn := "turn", pos := [0, 0, 1] }
    let old := (S.state (SPt.of { fn := "turn", pos := [0, 0, 0] })).bind fun st => (S.state after).map fun now =>
      now.roots.foldl (init := now) fun now (r, _) =>
        match now.formal? r, now.rootVer r, st.rootVer r with
        | some _, some new, some ver =>
          if new == ver then now
          else { now.setRoot r ver with
            known := now.known.map fun (x, d) => (x, if x == r then { d with reads := [], writes := [] } else d) }
        | _, _, _ => now
    let stale := { S with states := (old.map (after, ·)).toList ++ S.states }
    (if (drifted S).isEmpty then [] else ["the code as it is drifts"]) ++
      (if wrong.failures.isEmpty then ["a header that lists the other field goes unnoticed"] else []) ++
      (if (drifted stale).isEmpty then ["a version kept from before the assignment goes unnoticed"] else []) ++
      stale.failures.map ("with the version from before the assignment: " ++ ·)

#eval show IO Unit from do
  unless partControl.isEmpty do throw (IO.userError ("\n".intercalate partControl))

/-! ## Supplied sites whose members do not follow each other -/

/-- How the program with the supplied sites ends in order. -/
def endOf (source : String) (sites : List SourceSite) : String :=
  match DeclaredPlaces.treeOf source with
  | none => "the source has no tree"
  | some tree =>
    let code : SiteCode := { base := { source := readSource tree, params := overlapCaseParams }, sites }
    match Kernel.run code {} 2000 with
    | .ended _ _ => "ended"
    | .stopped stops _ => toString (stops.filterMap fun (_, s) => match s with | .stuck why => some why | _ => none)
    | .outOfFuel _ => "out of fuel"

/-- A started call that is joined after the second of three calls. -/
def joinedLast : String := "".intercalate ((stores ++ ["fn give_back(x: u64) -> result: u64 pure waits {", "  return x;", "}", "",
  "fn main() -> status: std::process::ExitStatus pure waits {", "  let left = 0_u64;", "  let right = 0_u64;",
  "  let last = 0_u64;", "  let x = spawn give_back(x: 7_u64);", "  store(slot: &left, value: 1_u64);",
  "  store(slot: &right, value: 2_u64);", "  store(slot: &last, value: x);",
  "  return std::process::exit_status(code: 0_u8);", "}"]).map (· ++ "\n"))

/-- Two calls with an invariant statement between them. -/
def invariantBetween : String := text [] (two ++ ["  let one = 0_u64;", "  store(slot: &left, value: 1_u64);",
  "  invariant kept: one == 0_u64;", "  store(slot: &right, value: 2_u64);"])

def apart : String := "[a member that the next does not directly follow]"

-- The join after the last member is no member's to pass, so the first two
-- calls are a site; the three are none.
#guard endOf joinedLast [] == "ended"
#guard endOf joinedLast [at_ [4]] == "ended"
#guard endOf joinedLast [at_ [4] 3] == apart
#guard endOf invariantBetween [] == "ended"
#guard endOf invariantBetween [at_ [3]] == apart
#guard endOf invariantBetween [at_ [3] 3] == apart

end OverlapStatesTesting

namespace MemberEventProbe

open Kernel Fixture OverlapStatesProbe

theorem different {a : ActId} {w : MemberAt} {xs : List (ActId × MemberAt)}
    {e : Event} {r : Root} {ts : List Place} {b : RefSupport}
    (bind : e.kind = .refBind r ts b)
    (diff : w.asBase a r ≠ w.exchange a r) (copied : Bool) :
    ¬ EventSeen copied ((a, w) :: xs) e := by
  intro h
  exact diff (h.2.1 r (by simp only [bind, EvKind.rootsNamed, List.mem_cons_self]))

theorem privateCopy {a : ActId} {w : MemberAt} {xs : List (ActId × MemberAt)}
    {e : Event} {r : Root} {ts : List Place} {b : RefSupport}
    (bind : e.kind = .refBind r ts b) (moved : r ≠ w.asBase a r) :
    ¬ EventSeen true ((a, w) :: xs) e := by
  intro h
  exact moved (h.1 r ts b bind)

#eval show IO Unit from do
  let source := text [] ["  if 0_u64 == 0_u64 {", "    let a = 1_u64;", "    let r = &a;",
    "    let x = r^;", "    let y = r^;", "  }", "  let z = 5_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "missing tree")
  let S := subject tree
  let ms := inOrder S.code
  let n := binderName "r" [0, 0, 1]
  let seen := ms.filterMap fun m => do
    let [(a, w)] := m.running | none
    let f :: _ ← (m.strand? []).map (·.frames) | none
    guard (f.point.phase == 0 && f.act == a && w.given.contains n)
    let outer := Root.binding (w.owner a n) n
    let inner := Root.binding a n
    let base := Root.binding w.base n
    let (j, _, _) ← lastBind m.trace outer
    let (k, _, _) ← lastBind m.trace inner
    let e ← m.trace[j]?
    let copy ← m.trace[k]?
    let view := m.asStatements S.code
    let (i, _, _) ← lastBind view.trace base
    return (w.region, j < k && !m.launchBinding e && m.launchBinding copy &&
      w.asBase a outer == base && w.exchange a outer == outer && outer != base &&
      w.asBase a inner == base && w.exchange a inner == base && inner != base &&
      i == j && refValid view.trace base && refValid m.trace outer)
  unless whole S.code && noneTaken ms && seen == [([0,0,2], true), ([0,0,3], true)] do
    throw (IO.userError s!"outer binding and inner copies: {repr seen}, sites {repr (S.code.sites.map (·.first))}")

-- Read the trace using the waiting enclosing frames as well as the running
-- one. The store still uses the running member's exchange alone.
def withEnclosing (m : Machine SourcePt) : Machine SourcePt :=
  let frames := m.strands.flatMap fun st => st.frames.filterMap fun f =>
    f.point.inside.map fun w => (f.act, w)
  { m.asSource with trace := m.trace.map (m.readEvent frames) }

#eval show IO Unit from do
  let source := text [] ["  if 0_u64 == 0_u64 {", "    let a = 1_u64;", "    let r = &a;",
    "    if 0_u64 == 0_u64 {", "      let x = r^;", "      let y = r^;", "    }",
    "    let k = 2_u64;", "  }", "  let z = 5_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "missing tree")
  let S := subject tree
  let ms := inOrder S.code
  let n := binderName "r" [0, 0, 1]
  let seen := ms.filterMap fun m => do
    let [(a, w)] := m.running | none
    let f :: _ ← (m.strand? []).map (·.frames) | none
    guard (f.point.phase == 0 && f.act == a && w.region.length == 5 && w.given.contains n)
    let r := Root.binding w.base n
    let view := m.asStatements S.code
    return (w.region, (view.store.root? r).isSome, (lastBind view.trace r).isSome,
      refValid view.trace r, refValid (withEnclosing m).trace r)
  let fixed := { S with view := withEnclosing }
  unless whole S.code && noneTaken ms && seen.length == 2 && fixed.differs.isEmpty do
    throw (IO.userError s!"incomplete: {repr seen}, sites {repr (S.code.sites.map (·.first))}, {repr fixed.differs}")
  unless seen == [([0,0,2,0,0], true, false, false, true), ([0,0,2,0,1], true, false, false, true)] &&
      S.differs.length == 2 && S.differs.all (fun d => d.what == "valid" && d.name == n) do
    throw (IO.userError s!"deep copies: {repr seen}, {repr S.differs}")
  let some moved := DeclaredPlaces.treeOf movedNested | throw (IO.userError "no moved tree")
  let N := subject moved (some [{ fn := "main", first := [3], count := 2 },
    { fn := "main", first := [3, 0, 0], count := 2 }])
  let results := (inOrder N.code).filterMap fun m => do
    let f :: _ ← (m.strand? []).map (·.frames) | none
    let w ← f.point.inside
    guard (f.point.phase == 0 && w.region.length == 3)
    return refValid (withEnclosing m).trace (.binding w.base (binderName "r" [1]))
  unless results == [false, false] do throw (IO.userError s!"moved: {repr results}")

theorem inputHome {w child : MemberAt} {a : ActId} {ns : List String}
    (outer : child.outer = outerNames (some w) a ns) {arg : String × Held} (mem : arg ∈ child.inputs)
    {n : String} (target : Root.binding a n ∈ arg.2.rootsNamed) : w.home a n = a := by
  unfold MemberAt.inputs at mem
  rw [outer, outerNames] at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  have eq : Root.binding a n = Root.binding (w.home a y) y := List.mem_singleton.mp target
  obtain ⟨same, rfl⟩ := Root.binding.inj eq
  exact same.symm

theorem unaffected {t u : History} {r q : Root} {j k : Nat} {ts us : List Place}
    {b c : RefSupport} {e d : Event} (left : lastBind t r = some (j, ts, b))
    (right : lastBind u q = some (k, us, c)) (old : refValid t r = refValid u q)
    (lt : lastBind (t.push e) r = lastBind t r) (rt : lastBind (u.push d) q = lastBind u q)
    (kept : MemberValid.survives r ts b e = MemberValid.survives q us c d) :
    refValid (t.push e) r = refValid (u.push d) q := by
  rw [MemberValid.valid_push left lt, MemberValid.valid_push right rt, kept, old]

open DescribeProof

theorem viewedObjects {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (types : TypesMatch (R.stateParams src) (R.cells src) (R.ownType src))
    (so : ViewedSoFar (R := R) src env start received m prior)
    (step : ∀ n rest, prior = n :: rest → ObjectPrefix.ObjectStep R src env m n rest) :
    R.ObjectStatesHold src env start (m :: prior) :=
  ObjectPrefix.objects_prefix types so.execution (fun n rest eq => by
    subst eq
    exact (so.before _ (List.suffix_refl _)).2) step

theorem nextEdge {c : SiteCode} (formed : SitesFormed c) {s : SourceSite} (hs : s ∈ c.sites)
    (form : s.form = .run) {before after : List SPos} {p q : SPos}
    (positions : s.positions = before ++ p :: q :: after) {g : SourceFn} (fn : c.base.source.fn? s.fn = some g) :
    following g.body p = some (q, 0) :=
  run_leads formed hs form positions fn

end MemberEventProbe
