import Fixtures.DeclaredPlaces
import Fixtures.FormedReferences
import Whitefoot.ReferenceInputs

/-! # References that a block binds on entry

An atomic statement binds its variable in the row that starts to wait and
saves the opened object when the block is entered. The arm of a match binds
a payload where the match selects it. On the steps of real executions these
checks compare what `RowChange` asks of the two forms with the ledger and
the store, and require that no other step can supply the evidence. -/

namespace BlockRequests

open Kernel Kernel.ReferenceSelection

structure Step where
  before : M
  source : StepSource
  after : M
  ledger : Ledger

def walk (code : SiteCode) : Nat → M → Ledger → List Step
  | 0, _, _ => []
  | k + 1, m, L =>
    match stepBy code { overlap := fun _ _ => false } m [] with
    | none => []
    | some n => ⟨m, .strand [], n, L⟩ :: walk code k n (L.step code m (.strand []) n)

def stepsOf (code : SiteCode) : List Step := walk code 200 (Machine.start code) {}

def act : ActId := ([], 0)

/-- What the ledger after a step requests for a name of the root's frame. -/
def Step.request (s : Step) (code : SiteCode) (r : String) : Option Request := do
  let f ← (← s.after.strand? []).frames.head?
  Name.request ⟨f, r, false, []⟩ code (s.ledger.step code s.before s.source s.after)

def Step.formed (s : Step) (code : SiteCode) (r via : String) : Option (RPlace String) :=
  formation code s.before s.after s.source s.ledger act r (some (.binding act via))

/-! ## An opened state -/

def reopened : SiteCode :=
  ⟨{ source := FormedReferences.reopened, params := FormedReferences.openingParams }, [FormedReferences.openingSite]⟩

def s := binderName "s" [4, 0, 0, 0]
def q := binderName "q" [4, 0, 0, 0, 0]

/-- The objects that the block's entries open, each as the ledger and the
store agree on it. -/
def openings : List (Option Place) :=
  ((stepsOf reopened).filter fun x => entering reopened x.before x.after x.source act s).map fun x => do
    let d ← x.request reopened s
    guard (d.path == ⟨.state (referentName s), []⟩ && d.holder == .binding act s)
    let p ← d.home.opened (referentName s)
    guard (x.after.store.root? (.binding act s) == some (.ref p))
    return p

#guard openings.length == 2 && openings.all (·.isSome) && openings[0]? != openings[1]?
-- The copy is formed through the statement's variable, and no block entry
-- supplies it. The entry itself binds nothing: the row before it did.
#guard (stepsOf reopened).all fun x => !entering reopened x.before x.after x.source act q
#guard ((stepsOf reopened).filterMap (·.formed reopened q s)) ==
  [⟨.state (referentName s), []⟩, ⟨.state (referentName s), []⟩]
#guard (stepsOf reopened).all fun x =>
  !entering reopened x.before x.after x.source act s || !rebound x.before x.after (.binding act s)

/-! ## A payload -/

def matched : SiteCode :=
  let text := DeclaredPlaces.program DeclaredPlaces.choiceDecl
    ["  let m = choose(count: 6_u64);", "  let r = &m;", "  let k = 0_u64;", "  match r^ {", "    Missing() => {", "    }",
      "    Taken(amount: a, spare: b) => {", "      set k = b^;", "    }", "  }"]
  ⟨{ source := ((DeclaredPlaces.treeOf text).map readSource).getD { aliases := [], fns := [] }, params := DeclaredPlaces.params }, []⟩

def m := binderName "m" [0]
def r := binderName "r" [1]

/-- The path of a payload with the place that the arm's variable holds. -/
def payload (x : String) : List (RPlace String × Option (List Place)) :=
  (stepsOf matched).filterMap fun t => (t.formed matched x r).map fun p =>
    (p, (t.after.store.root? (.binding act x)).bind fun h =>
      if writtenOn t.before t.after (.binding act x) h then h.targets else none)

#guard payload (binderName "a" [3, 1]) ==
  [(⟨.binding m, [.payload 1 0]⟩, some [(Place.binding act m).below [0]])]
#guard payload (binderName "b" [3, 1]) ==
  [(⟨.binding m, [.payload 1 1]⟩, some [(Place.binding act m).below [1]])]

end BlockRequests
