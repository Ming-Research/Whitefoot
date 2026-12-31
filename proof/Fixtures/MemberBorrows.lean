import Whitefoot.OperandsFollow
import Whitefoot.StuckOwners
import Fixtures.ReadBodyLaunches

/-!
# The borrows of members run in order against their nodes (#2253)

A member that is a call reads the activation that reached the site. Any other
member keeps the bindings it declares in an activation of its own, while its
node names them in the one that reached the site. `BorrowsFollowTheirNode`
compares a member's borrow as its statements read it (`Machine.asStatements`).

Each program here is read with its bodies and run with its members in order. At
each call whose first argument is a direct borrow, `borrowFollows` compares that
borrow with the node in three readings: the machine's own store at the activation
the frame reads and at the frame's own, and the statements' reading. The third
holds at every row, whether the call completes, stops at a later argument's read
or stops at a later argument's operation. For a binding the member declares the
first does not hold, and for one of the activation that reached the site the
second does not.

The sites are written by hand, so nothing here says that the judgment permits
them.
-/

namespace Kernel.ReadBodies.MemberBorrows

open Kernel Kernel.ReadBodies.Fixtures
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq)

local instance memberTyDecEq : DecidableEq Ty := Ty.decEq

/-- What one row shows: where it stands, how it ends, and the comparison in the
machine's store at the activation read, there at the frame's own, in the
statements' reading, and in that reading with a node that names another
binding. -/
structure Seen where
  pos : SPos
  ends : String
  raw : Bool
  own : Bool
  viewed : Bool
  other : Bool
  deriving BEq, Repr

instance : ToString Seen := ⟨reprStr⟩

/-- How a comparison reads a frame: its store, the frame, the strand's frames
and the activation in which it resolves the node's places. -/
structure Reading where
  store : Store
  frame : Frame SourcePt
  frames : List (Frame SourcePt)
  act : ActId

/-- A running frame with its node, its position's reading and its arguments. -/
structure Point where
  st : Strand SourcePt
  f : Frame SourcePt
  ctx : Ctx Ty
  state : AState Ty
  node : Node Ty
  pi : PosInfo
  first : Tree
  rest : List (String × Tree)

/-- One comparison of a borrow with a node's events. -/
abbrev Compare := OwnProgram Ty → NodeMap SourcePt Ty → Point → Reading → List (Ev Ty) → Place → Bool

/-- Each row of `main` whose statement is a call with a direct borrow as its
first argument and to which `takes` applies, in the run in order. The borrow is
the one the frame's own code evaluates, so a member's names its activation. -/
def seen (txt : String) (sites : List SourceSite) (compare : Compare) (events : Point → List (Ev Ty))
    (another : List (Ev Ty) → List (Ev Ty)) (takes : List (String × String) → Tree → Bool := fun _ _ => true) :
    Except String (List Seen) := do
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, sites⟩
  let .ok r := readLaunched inp c.sites | throw "no launched body"
  let nodes : NodeMap SourcePt Ty := { node := c.nodeOf r, memberEnd := c.memberEndNode r }
  let prm := c.base.params
  let src := c.base.source
  let mut out : List Seen := []
  for m in schedule c {} (fun _ _ => 0) 300 (Machine.start c) do
    if m.ended.isSome then continue
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    if f.point.fn != "main" || f.point.phase != 0 || !st.pending.isEmpty then continue
    if (c.siteAt f.point).isSome || c.between f.point then continue
    let some pi := (src.fn? "main").bind (posInfo · f.point.pos) | continue
    let some (_, (_, first) :: rest) := pi.stmt.kids.head?.bind fun e => callOf prm src (.node "expr" [e]) | continue
    if (borrowedOutright (atomExpr first)).isNone || !takes pi.scope pi.stmt then continue
    let some (fn, j) := nodes f.point | throw "no node"
    let some (ctx, state, node) := nodeAt? inp.tc r.prog Fixtures.inRange fn j | throw "no input"
    let borrowed := fun (s : Store) (act : ActId) => show Option Place from
      let one : Row SourcePt := withAtom prm src act pi.scope pi.fuel first fun h =>
        .finish (.call f.point [("b", h)] [] f.point)
      match execRow st.reach one s [] with
      | .ok _ _ (.call _ [(_, .ref q _)] _ _) => some q
      | _ => none
    let some q := borrowed m.store (if f.point.inside.isSome then f.act else f.readAct) | throw "no borrow"
    let p := match f.point.inside with
      | some w => w.place f.act q
      | none => q
    let names := viewNames m.running
    let view := f.asStatement names
    let store := (m.asStatements c).store
    let some pv := borrowed store view.readAct | throw "no borrow in the statements' reading"
    -- The statement's own row names the place the machine's row does.
    if pv != p.renamed names then throw s!"another place at {f.point.pos}"
    let x : Point := { st, f, ctx, state, node, pi, first, rest }
    let mine : ActId → Reading := fun act => ⟨m.store, f, st.frames, act⟩
    let viewed : Reading := ⟨store, view, readFrames nodes (st.frames.map (Frame.asStatement names)), view.readAct⟩
    let evs := events x
    let ends := match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok .. => "completes"
      | .stuck why => if stuckOwner why == some StopOwner.operations then "stops at an operation" else s!"stops, {why}"
    out := out ++ [{ pos := f.point.pos, ends, raw := compare r.prog nodes x (mine f.readAct) evs p
                     own := compare r.prog nodes x (mine f.act) evs p
                     viewed := compare r.prog nodes x viewed evs pv
                     other := compare r.prog nodes x viewed (another evs) pv }]
  return out

/-! ## Arguments of a call -/

/-- `borrowFollows` at the first argument, before which the row does nothing. -/
def argument : Compare := fun prog nodes x at_ evs p =>
  borrowFollows x.ctx (fun _ => 0) at_.store at_.store (stackRootTy prog nodes at_.frames at_.store) at_.act [] x.state
    evs (x.rest.length + 1) p

/-- The array `main` declares second, which no call here borrows. -/
def array : RPlace Ty := ⟨.binding (binderName "a" [1]), []⟩

def borrowsArray (evs : List (Ev Ty)) : List (Ev Ty) := evs.map fun
  | .call g (.ref _ :: more) x y z => .call g (.ref array :: more) x y z
  | e => e

def arguments (body : String) (sites : List SourceSite) : Except String (List Seen) :=
  seen (withMain Fixtures.store ("let z = 0_u64; let a = array_filled::<u64, 2>(value: 7_u64); let i = 5_u64; " ++
    "let v = &a[0_u64..2_u64]; " ++ body)) sites argument (·.node.evs) borrowsArray

def check (label : String) (got : Except String (List Seen)) (want : List Seen) : IO Unit :=
  match got with
  | .ok rows => expectEq label rows want
  | .error why => throw (IO.userError s!"{label}: {why}")

/-- What stops a call: the read of an element that is not there, which is the
place judgment's, or a subscript past a range reference, which is an operation's. -/
def missing : String := "a[i]"
def past : String := "v^[i]"
def noPlace : String := "stops, a read of a place that does not exist, holds no value or does not admit it"
def operation : String := "stops at an operation"

/-- Two calls that each borrow a binding of `main`. -/
def pair (value : String) : String :=
  "let x = 0_u64; let y = 0_u64; store(slot: &x, value: 3_u64); store(slot: &y, value: " ++ value ++ ");"

def run : List SourceSite := [{ fn := "main", first := [6], count := 2 }]

-- A call member's borrow is one of the activation it reads, not of its own.
#eval check "a run whose calls complete" (arguments (pair "i") run)
  [⟨[6], "completes", true, false, true, false⟩, ⟨[7], "completes", true, false, true, false⟩]
#eval check "a run whose second call stops at a read" (arguments (pair missing) run)
  [⟨[6], "completes", true, false, true, false⟩, ⟨[7], noPlace, true, false, true, false⟩]
#eval check "a run whose second call stops at an operation" (arguments (pair past) run)
  [⟨[6], "completes", true, false, true, false⟩, ⟨[7], operation, true, false, true, false⟩]
-- Without the site the frame is `main`'s own, and the readings are one.
#eval check "the calls without a site" (arguments (pair past) [])
  [⟨[6], "completes", true, true, true, false⟩, ⟨[7], operation, true, true, true, false⟩]

/-- A loop whose body borrows its own `t`, and then `main`'s `z`. -/
def each (value : String) : String :=
  "for (k in 0_u64 .. 2_u64) { let t = 1_u64; store(slot: &t, value: " ++ value ++ "); store(slot: &z, value: 4_u64); }"

def loop : List SourceSite := [{ fn := "main", first := [4], count := 1, form := .loop }]

def ownRow (ends : String) : Seen := ⟨[4, 0, 1], ends, false, true, true, false⟩
def outerRow : Seen := ⟨[4, 0, 2], "completes", true, false, true, false⟩

#eval check "a loop whose calls complete" (arguments (each "3_u64") loop)
  [ownRow "completes", outerRow, ownRow "completes", outerRow]
#eval check "a loop whose first call stops at a read" (arguments (each missing) loop) [ownRow noPlace]
#eval check "a loop whose first call stops at an operation" (arguments (each past) loop) [ownRow operation]
#eval check "the loop without a site" (arguments (each past) []) [⟨[4, 0, 1], operation, true, true, true, false⟩]

/-! ## A borrow held before a part is moved out

A row that moves a part keeps a direct borrow among its operands for its second
row, and holds only a map's key borrowed for a subscript (`holdOperand`). The
bodies read here give no map subscript a row. So the row is written by hand at
the member's own statement that moves a part: `holdAll` of that statement's
borrow, and a node that forms it. -/

def heldName (x : Point) : String := binderName "held" x.f.point.pos

/-- `heldFollows` at the write of the borrow, before which the row does
nothing. -/
def held : Compare := fun prog nodes x at_ evs p =>
  heldFollows x.ctx (fun _ => 0) at_.store at_.store (stackRootTy prog nodes at_.frames at_.store) at_.act [] x.state
    evs 0 (heldName x) p

/-- The node's formation of the held borrow of `n`. -/
def forms (n : String) (pos : SPos) (x : Point) : List (Ev Ty) :=
  [.formRef (heldName x) ⟨.binding (binderName n pos), []⟩]

def formsArray (evs : List (Ev Ty)) : List (Ev Ty) := evs.map fun
  | .formRef y _ => .formRef y array
  | e => e

/-- A loop whose body moves a part of its own `s` in a call that borrows
`slot`. -/
def parts (slot : String) : String :=
  withMain ("nocopy struct Token { number: u64; } nocopy struct Purse { count: u64; token: Token; } " ++
      "fn take(slot: &u64, token: Token) -> result: unit writes(slot) { set slot^ = token.number; return unit; }")
    ("let z = 0_u64; let a = array_filled::<u64, 2>(value: 7_u64); for (k in 0_u64 .. 2_u64) { let t = 1_u64; " ++
      "let n = Token(number: 1_u64); let s = Purse(count: 8_u64, token: move n); " ++
      "take(slot: &" ++ slot ++ ", token: move s.token); }")

def partLoop : List SourceSite := [{ fn := "main", first := [2], count := 1, form := .loop }]

def movesPart (names : List (String × String)) (s : Tree) : Bool := (partMove? names s).isSome

def heldRow (raw own : Bool) : Seen := ⟨[2, 0, 3], "completes", raw, own, true, false⟩

#eval check "a held borrow of the member's binding"
  (seen (parts "t") partLoop held (forms "t" [2, 0, 0]) formsArray movesPart) [heldRow false true, heldRow false true]
#eval check "a held borrow of an outer binding"
  (seen (parts "z") partLoop held (forms "z" [0]) formsArray movesPart) [heldRow true false, heldRow true false]
#eval check "a held borrow without a site"
  (seen (parts "t") [] held (forms "t" [2, 0, 0]) formsArray movesPart) [heldRow true true, heldRow true true]

end Kernel.ReadBodies.MemberBorrows
