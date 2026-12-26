import Fixtures.ConcurrencyPremises
import Whitefoot.ArrayRows
import Whitefoot.OverlapCase
import Whitefoot.Walk

/-! # Members that run rows of the source in an activation of their own

A probe for #2108. A member's row is the row the source gives at its point,
computed for the member's activation, with each binding declared outside the
member named in the activation that reached the site. The probe runs adjacent
statements and the iterations of a counted loop so, under the choice that
takes no site and the one that takes every site, and compares each end with
that of the code without sites.
-/

namespace MemberProbe

open Kernel Probe.ConcurrencyPremises

/-- A site of the probe: a run of adjacent statements, or a counted loop. -/
inductive Site where
  | run (positions : List SPos)
  | loop (pos : SPos)

structure ProbeCode where
  base : SourceCodeK
  site : Site

def returnPhase : Nat := 1000

variable (f : SourceFn)

/-- The region of the member that holds a position, if any. -/
def Site.region? (s : Site) (p : SPos) : Option SPos :=
  match s with
  | .run ps => ps.find? (·.isPrefixOf p)
  | .loop q => if (q ++ [0]).isPrefixOf p then some (q ++ [0]) else none

def loopBinder (q : SPos) : String :=
  match stmtAt f.body q with
  | some s => binderName ((bindsIn s 0).headD "") (q ++ [0])
  | none => ""

/-- The bindings a member names in the activation that reached the site. -/
def Site.outer (s : Site) (region : SPos) : List String :=
  match s with
  | .run _ => scopeOfPoint f region 0
  | .loop q => (scopeOfPoint f q 2).filter (· != loopBinder f q)

/-- What moves a binding of the member's activation to the outer one. -/
structure Moving where
  own : ActId
  caller : ActId
  outer : List String

def Moving.place (v : Moving) (p : Place) : Place :=
  match p.root with
  | .binding a n => if a == v.own && v.outer.contains n then { p with root := .binding v.caller n } else p
  | _ => p

def Moving.held (v : Moving) : Held → Held
  | .owned o => .owned o
  | .ref p ks => .ref (v.place p) (ks.map v.place)
  | .range b es ks => .range (v.place b) (es.map v.place) (ks.map v.place)

/-- A point of the member after a transfer: itself in the member's region, and
the member's return outside it. -/
def inside (region : SPos) (caller : ActId) (q : SourcePt) : SourcePt :=
  if region.isPrefixOf q.pos then { q with caller := some caller }
  else { fn := q.fn, pos := region, phase := returnPhase, caller := some caller }

def Moving.control (v : Moving) (region : SPos) : Control SourcePt → Row SourcePt
  | .goto q => .finish (.goto (inside region v.caller q))
  | .call e args dests resume =>
    .finish (.call e (args.map fun x => (x.1, v.held x.2)) (dests.map v.place) (inside region v.caller resume))
  | .scopeExit ends rel q =>
    .finish (.scopeExit (ends.filter (!v.outer.contains ·))
      (rel.filterMap fun x => if v.outer.contains (match x.1.root with | .binding _ n => n | _ => "") && x.1.path == [] then none
        else some (v.place x.1, x.2)) (inside region v.caller q))
  | _ => .outside "a control the probe gives no member"

def Moving.row (v : Moving) (region : SPos) : Row SourcePt → Row SourcePt
  | .read p k => .read (v.place p) fun h => v.row region (k h)
  | .consume p k u => .consume (v.place p) (fun h => v.row region (k h)) u
  | .write p h next => .write (v.place p) (v.held h) (v.row region next)
  | .claim p u k => .claim (v.place p) (fun h => (u h).map v.held) fun h => v.row region (k h)
  | .outside why => .outside why
  | .finish c => v.control region c

def refs (caller : ActId) (names : List String) : List (String × Held) :=
  names.map fun n => ("%arg." ++ n, Held.ref (Place.binding caller n))

/-- The bindings a member's own statements name, among the outer ones. -/
def namedIn (region : SPos) (s : Site) : List String :=
  s.outer f region

def ProbeCode.rowAt (c : ProbeCode) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  let plain := sourceRowOf c.base.params c.base.source posInfo { pt with caller := none } act
  match c.base.source.fn? pt.fn with
  | none => plain
  | some f =>
    if pt.fn != "main" then plain else
    match pt.caller with
    | some caller =>
      if pt.phase == returnPhase then .finish (.ret [])
      else match c.site.region? pt.pos with
        | some region => (Moving.mk act caller (c.site.outer f region)).row region plain
        | none => .outside "a member's point outside its region"
    | none =>
      match c.site with
      | .run ps =>
        if ps.head? == some pt.pos && pt.phase == 0 then
          match ps.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) with
          | some (last, target) =>
            let next := stmtContinuation posInfo f last target
            .finish (.overlap (ps.map fun p =>
                ({ fn := pt.fn, pos := p, caller := some act }, refs act (namedIn f p c.site))) []
              { fn := pt.fn, pos := next.1.1, phase := next.1.2 })
          | none => .outside whyNormalExit
        else plain
      | .loop q =>
        if pt.pos == q && pt.phase == 2 then
          let b := loopBinder f q
          match enterWith f.body q 0 with
          | none => .outside whyNormalExit
          | some ((first, phase), _) =>
            .read (Place.binding act b) fun lo => .read (Place.binding act (hiddenName "upper" q)) fun hi =>
              match lo, hi with
              | .owned (.int 64 false l), .owned (.int 64 false u) =>
                .finish (.overlap ((List.range (u - l).toNat).map fun (k : Nat) =>
                    (({ fn := pt.fn, pos := first, phase, caller := some act } : SourcePt),
                      (b, Held.owned (.int 64 false (l + k))) :: refs act (namedIn f (q ++ [0]) c.site))) []
                  { pt with phase := leavePhase 1 })
              | _, _ => .outside "a counted loop binder that is no u64"
        else plain

instance : Code ProbeCode SourcePt where
  entry c := c.base.source.entryPt
  rowAt := ProbeCode.rowAt

def params : RowParams :=
  { overlapCaseParams with subscript := fun _ _ => some directSubscript }

def sourceOf (lines : List String) : SourceCodeK :=
  { source := readSource (.node "program" (judgedItems (linesBytes lines))), params }

def mainOf (body : List String) : SourceCodeK :=
  sourceOf (["fn main() -> status: std::process::ExitStatus pure {"] ++ body ++
    ["  return std::process::exit_status(code: 0_u8);", "}"])

def u64V (n : Int) : Held := .owned (.int 64 false n)
def cells (vs : List Int) : Held := .owned (Owned.fullArray (vs.map fun n => .int 64 false n))
def main (n : String) (p : SPos) : Place := Place.binding ([], 0) (binderName n p)

/-- The machine after its first step, with an array in the first binding. The
fragment's table has no array operation, so the store is given one here. -/
def startOf {C : Type} [Code C SourcePt] (c : C) (array : Option (List Int)) : Option (Machine SourcePt) :=
  match array with
  | none => some (Machine.start c)
  | some vs => (stepBy c {} (Machine.start c) []).map fun m =>
      { m with store := m.store.setRoot (main "a" [0]).root (some (cells vs)) }

/-- The last values some places held before their scope ended. -/
def last (ps : List Place) (old : List (Option Held)) (m : Machine SourcePt) : List (Option Held) :=
  (ps.zip old).map fun (p, h) => (m.store.get? p).or h

/-- One schedule that takes the first strand it can, for a message. -/
def follow {C : Type} [Code C SourcePt] (c : C) (env : Env) : Nat → Machine SourcePt → String
  | 0, _ => "out of steps"
  | n + 1, m =>
    match (nextMachines c env m).head? with
    | some m' => follow c env n m'
    | none => s!"ended {m.ended.isSome}; stopped at " ++
        toString (m.strands.map fun st =>
          (st.id, (st.frames.head?.map fun fr => (fr.act, reprStr fr.point,
            match execRow {} (Code.rowAt c fr.point fr.act) m.store [] with
            | .stuck why => why
            | .ok _ _ _ => "a row that executes")).getD (([], 0), "no frame", "")))

/-- One schedule: `pick` chooses among the next machines by the steps left. -/
def along {C : Type} [Code C SourcePt] (c : C) (env : Env) (pick : Nat → Nat → Nat)
    (node : Machine SourcePt → Bool) (watch : List Place) (expected : List Held) :
    Nat → List (Option Held) → Machine SourcePt → Bool
  | 0, _, _ => false
  | n + 1, vs, m =>
    node m &&
      let ms := nextMachines c env m
      match ms[pick n ms.length]? with
      | some m' => along c env pick node watch expected n (last watch vs m') m'
      | none => m.ended.isSome && vs == expected.map some

/-- The end under each of three schedules: the first strand that can step, the
last one, and the two in turn. -/
def runs {C : Type} [Code C SourcePt] (c : C) (env : Env) (array : Option (List Int)) (fuel : Nat)
    (local? : Bool) (watch : List Place) (expected : List Held) : List Bool :=
  match startOf c array with
  | none => []
  | some m =>
    let picks : List (Nat → Nat → Nat) := [fun _ _ => 0, fun _ k => k - 1, fun n k => if n % 2 == 0 then 0 else k - 1]
    picks.map fun pick => along c env.unordered pick
      (fun m => !local? || (rowsStayLocalAt c env.unordered m && soloRowsAt c env.solo m))
      watch expected fuel (last watch (watch.map fun _ => none) m) m

def allHold (bs : List Bool) : Bool := bs == [true, true, true]

def check (name : String) (base : SourceCodeK) (site : Site) (array : Option (List Int)) (fuel : Nat)
    (watch : List Place) (expected : List Held) : IO (List String) := do
  let c : ProbeCode := ⟨base, site⟩
  let told (what : String) {C : Type} [Code C SourcePt] (c : C) (env : Env) : List String :=
    if allHold (runs c env array fuel true watch expected) then []
    else [s!"{name}, {what}: without the locality tests {runs c env array fuel false watch expected}; " ++
      ((startOf c array).map (follow c env.unordered fuel)).getD "no start"]
  return told "source" base {} ++ told "in order" c {} ++ told "taken" c overlapTaken

def twoSets := mainOf ["  let x = 0_u64;", "  let y = 0_u64;", "  set x = 1_u64;", "  set y = 2_u64;"]
def twoLets := mainOf ["  let x = 1_u64;", "  let y = x;", "  let z = x;"]
def twoIfs := mainOf ["  let x = 0_u64;", "  let y = 0_u64;",
  "  if 0_u64 == 0_u64 {", "    let k = 5_u64;", "    set x = k;", "  }",
  "  if 0_u64 == 0_u64 {", "    let k = 6_u64;", "    set y = k;", "  }"]
def twoLoops := mainOf ["  let x = 0_u64;", "  let y = 0_u64;",
  "  for (i in 0_u64..2_u64) {", "    set x = i;", "  }",
  "  for (i in 0_u64..2_u64) {", "    set y = i;", "  }"]
def sameCell := mainOf ["  let a = 0_u64;", "  for (i in 0_u64..2_u64) {", "    set a[0_u64] = i;", "  }"]
def sameSet := mainOf ["  let x = 0_u64;", "  set x = 1_u64;", "  set x = 2_u64;"]
def fill := mainOf ["  let a = 0_u64;", "  for (i in 0_u64..2_u64) {", "    set a[i] = 7_u64;", "  }"]
def computed := mainOf ["  let a = 0_u64;", "  for (i in 0_u64..2_u64) {", "    let k = i + 1_u64;",
  "    set a[k] = i;", "  }"]

#eval show IO Unit from do
  let all := [
    ← check "two sets" twoSets (.run [[2], [3]]) none 40 [main "x" [0], main "y" [1]] [u64V 1, u64V 2],
    ← check "two lets" twoLets (.run [[1], [2]]) none 40 [main "y" [1], main "z" [2]] [u64V 1, u64V 1],
    ← check "two conditionals" twoIfs (.run [[2], [3]]) none 60 [main "x" [0], main "y" [1]] [u64V 5, u64V 6],
    ← check "two loops" twoLoops (.run [[2], [3]]) none 80 [main "x" [0], main "y" [1]] [u64V 1, u64V 1],
    ← check "a loop over the binder" fill (.loop [1]) (some [0, 0]) 60 [main "a" [0]] [cells [7, 7]],
    ← check "a loop over a computed offset" computed (.loop [1]) (some [0, 0, 0]) 60 [main "a" [0]]
      [cells [0, 0, 1]]]
  let c : ProbeCode := ⟨sameSet, .run [[1], [2]]⟩
  -- Two members that write one place: a schedule ends with the first's.
  let apart := if allHold (runs c overlapTaken none 40 false [main "x" [0]] [u64V 2]) then
      ["two sets of one binding end alike under these schedules"] else []
  let d : ProbeCode := ⟨sameCell, .loop [1]⟩
  let ends (what : String) (env : Env) (vs : List Int) (expected : Bool) : List String :=
    if allHold (runs d env (some [0, 0]) 60 false [main "a" [0]] [cells vs]) == expected then []
    else [s!"iterations that write one element, {what}: ended otherwise"]
  let problems := all.flatten ++ apart ++ ends "in order" {} [1, 0] true ++ ends "taken" overlapTaken [1, 0] false
  unless problems.isEmpty do throw <| IO.userError (" | ".intercalate problems)

end MemberProbe
