import Fixtures.MemberProbe

/-! An iteration that reaches a binding outside its function through the
function's reference parameter. No name the launch gave the iteration is that
binding, so an operand that starts at a given name does not cover the access.
The same loop over a binding of its own function reaches given names alone. -/

namespace LentAccess

open Kernel DerivedSites MemberProbe

/-- The places a member's row accesses at a machine that are bindings neither
of the member nor given to it by name. -/
def unnamed (c : SiteCode) (m : Machine SourcePt) : List Place :=
  m.strands.flatMap fun st =>
    match st.frames with
    | [] => []
    | fr :: _ =>
      match fr.point.inside, execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] with
      | some w, .ok _ evs _ => ((RowEvent.accesses evs).map (·.place)).filter fun q =>
          match q.root with
          | .binding d x => d != fr.act && !w.outer.contains (x, d)
          | _ => false
      | _, _ => []

/-- Those places at every machine of one execution. -/
def visited (c : SiteCode) (env : Env) : Nat → Machine SourcePt → List Place
  | 0, _ => []
  | n + 1, m => unnamed c m ++
    match (nextMachines c env m)[0]? with
    | some m' => visited c env n m'
    | none => []

def loop (fn : String) (at_ : SPos) : Option (List SourceSite) := some [{ fn, first := at_, count := 1, form := .loop }]

def lent : Program :=
  { name := "a loop writes the elements its function was passed"
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)" (times 3 ["    set r^[i] = 1_u64;"]) []
    watch := [("a", [0], cells [1, 1, 1])], sites := loop "f" [0] }

def own : Program :=
  { name := "a loop writes the elements of its function's array"
    source := mainOf (array "a" 3 :: times 3 ["    set a[i] = 1_u64;"])
    watch := [("a", [0], cells [1, 1, 1])], sites := loop "main" [1] }

def reached (p : Program) (overlapped : Bool) : List Place :=
  visited p.code { overlap := fun _ _ => overlapped } fuel (Machine.start p.code)

-- Both programs end as their sources do, with every iteration launched.
#guard wrong lent == [] && wrong own == []

#guard [true, false].all fun way =>
  ((reached lent way).filter fun q => q.root == .binding ([], 0) (binderName "a" [0])).length ≥ 3

#guard [true, false].all fun way => reached own way == []

end LentAccess
