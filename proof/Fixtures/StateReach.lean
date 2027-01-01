import Fixtures.CopyValues
import Whitefoot.CallProof.StateReach

/-! Where a row takes a place in the state of an object from
(`CallProof.InputReach.RowsTakeStates`). Iterations write the state that an
atomic statement around them opened, directly and in a called function, under
both schedules. Each row names the state through a reference its own frame
holds, or opens it, and each iteration borrowed the state as it began
(`CallProof.InputReach.borrowed`). A function that no reference was passed to,
whose row is changed to write the state, fails the condition. -/

namespace StateReach

open Kernel DerivedSites MemberProbe LentAccess

/-- The rows of the probes, with the creation and the opening of an object.
They release nothing. -/
def params (src : Source) : RowParams :=
  { (codeOf src).params with
    release := fun _ _ _ => []
    readOnlyTarget := fun _ _ _ => some false
    callee := fun src path => match path with
      | [n] => match Prelude.objectOp n secondCaseWalk with
        | some op => .object op
        | none => DerivedSites.params.callee src path
      | _ => DerivedSites.params.callee src path }

def source : Source :=
  mainWith (["fn fill(r: &Array<u64, 3>) -> result: unit writes(r) {"] ++ times 3 ["    set r^[i] = 2_u64;"] ++
      ["  return unit;", "}", "fn idle(n: u64) -> result: unit pure {", "  let m = n;", "  return unit;", "}"])
    ([array "a" 3, "  let h = shared_new::<Array<u64, 3>>(value: move a);", "  atomic s = &h {"] ++
      times 3 ["    set s^[i] = 1_u64;"] ++ ["    fill(r: s);", "    idle(n: 1_u64);", "  }"])

def code : SiteCode :=
  ⟨{ source, params := params source },
    [{ fn := "main", first := [2, 0, 0], count := 1, form := .loop }, { fn := "fill", first := [0], count := 1, form := .loop }]⟩

/-- A code whose function `idle` also writes the first element of the state. -/
structure Stray where
  code : SiteCode

def element : Place := ⟨.state ([], 0), [3, 0]⟩

instance : Code Stray SourcePt where
  entry c := Code.entry c.code
  rowAt c pt act :=
    if pt.fn == "idle" && pt.pos == [0] then .write element (.owned (.int 64 false 9)) (Code.rowAt c.code pt act)
    else Code.rowAt c.code pt act

def held (s : Store) (a : ActId) (q : Place) : Bool :=
  s.roots.any fun (R, h) => match R with
    | .binding b _ => b == a && h.places.any (·.covers q)
    | _ => false

/-- The binding of the atomic statement refers to the state. -/
def opens (s : Store) (a : ActId) (o : ObjId) : Bool :=
  match s.root? (.binding a (binderName "s" [2, 0])) with
  | some (.ref ⟨.state w, []⟩ _) => w == o
  | _ => false

/-- What a row that a turn runs names in a state: the place, whether its frame
opens the state, and whether its frame holds a reference over it. -/
def taken {C : Type} [Code C SourcePt] (c : C) (t : Turn) : List (ActId × Place × Bool × Bool) :=
  match t.pre.strand? t.who with
  | none => []
  | some st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) t.pre.store [] with
      | .ok s' evs ctl =>
        (RowEvent.places evs ++ ctl.places ++
          ctl.passes.flatMap (Held.sources t.pre.store (ctl.argumentReads t.pre f evs))).filterMap fun q =>
          match q.root with
          | .state o => some (f.act, q, opens t.pre.store f.act o || opens s' f.act o, held t.pre.store f.act q)
          | _ => none
      | _ => []
    | _, _, _ => []

/-- The writes of members in the state, each with whether a binding of the
member borrowed the place as it began, and whether one borrowed the state of
another object. -/
def lent (steps : List Turn) : List (Bool × Bool) :=
  let launches := steps.zipIdx.flatMap fun (t, j) =>
    (t.post.members.filter fun k => !t.pre.members.contains k).map fun (y, _) => (j, ((y, 0) : ActId))
  steps.zipIdx.flatMap fun (t, i) =>
    match (t.pre.strand? t.who).bind (·.frames.head?) with
    | none => []
    | some f => (launches.filter (·.2 == f.act)).flatMap fun (j, act) =>
        (stepAccesses t.pre t.post).filterMap fun (_, a) => if !a.writes then none else match a.place.root, steps[j]? with
          | .state o, some launch =>
            let Z := closure launch.post.store (((steps.take (i + 1)).drop (j + 1)).map (·.pre.store)) act
            some (Z.any (·.covers a.place), Z.any (·.covers { a.place with root := .state (o.1, o.2 + 1) }))
          | _, _ => none

def problems {C : Type} [Code C SourcePt] (c : C) (overlapped : Bool) : List String :=
  let steps := CopyValues.turnsOf c { overlap := fun _ _ => overlapped } fuel (Machine.start c)
  let rows := steps.flatMap (taken c)
  let members := lent steps
  let stopped := (steps.getLast?.map (standing ·.post)).getD "no step"
  (if members.length == 6 then [] else [s!"{members.length} writes of members in the state; {stopped}"]) ++
    (if rows.any (·.2.2.1) then [] else ["no row opens the state"]) ++
    (rows.filter fun (_, _, o, h) => !o && !h).map (fun (a, q, _) => s!"{reprStr a} takes {reprStr q}") ++
    if members.all (· == (true, false)) then [] else [s!"borrowed: {members}"]

#eval show IO Unit from do
  let found := [true, false].flatMap fun way => (problems code way).map fun p => s!"overlapped {way}: {p}"
  unless found.isEmpty do throw <| IO.userError ("\n".intercalate found)

-- The changed row is the one that takes the state from nowhere.
#guard [true, false].all fun way =>
  let steps := CopyValues.turnsOf (⟨code⟩ : Stray) { overlap := fun _ _ => way } fuel (Machine.start (⟨code⟩ : Stray))
  let stray := (steps.flatMap (taken (⟨code⟩ : Stray))).filter fun (_, _, o, h) => !o && !h
  stray.length == 1 && stray.all (·.2.1 == element)

end StateReach
