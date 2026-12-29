import Fixtures.MemberProbe
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.ReferenceInputs

/-! # A taken member launches a run through an outer array reference -/

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

def lines : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  DerivedSites.array "a" 2,
  "  let r = &a[1_u64];",
  "  if 1_u64 == 1_u64 {",
  "    let v = r^;",
  "    let k = 4_u64;",
  "  }",
  "  let z = 3_u64;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))
def source := readSource (.node "program" (CTree.toTreeList items))
def inner : SourceSite := { fn := "main", first := [2, 0, 0], count := 2 }
def code : SiteCode := ⟨MemberProbe.codeOf source, [{ fn := "main", first := [2], count := 2 }, inner]⟩
def subject : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩
def env := MemberProbe.taking.unordered
def a := binderName "a" [0]
def r := binderName "r" [1]
def base := Place.binding ([], 0) a

def child : ActId := ([0], 0)
def parent : ActId := ([], 0)
def slot := base.below (Layout.slotPath 1)
def path : RPlace String := ⟨.binding a, [.index arrayCell (.at 1)]⟩

def turn (i : Nat) : StepSource := .strand (if i < 4 then [] else [0])

def machine : Nat → M
  | 0 => Machine.start subject
  | i + 1 => (stepAt subject env (machine i) (turn i)).getD (machine i)

def ledger : Nat → Ledger
  | 0 => {}
  | i + 1 => (ledger i).step code (machine i) (turn i) (machine (i+1))

def focus (i : Nat) : Frame SourcePt :=
  (rowFrame? (machine i) (turn i)).getD { point := source.entryPt, act := parent, origin := [] }

def single (f : Frame SourcePt) (crossed : Bool) : Watch :=
  fun _ _ name => name = ⟨f, r, crossed, [base]⟩

def heldAt (i : Nat) := needsOf code (single (focus i) false) (machine i) (ledger i)

def req (i : Nat) (act : ActId) : Request :=
  ⟨.binding act r, owner (focus i), path, [base]⟩

abbrev PrefixAt (i : Nat) := Checked subject env (machine i) (ledger i) (heldAt i)

theorem runs {i : Nat} (ok : (stepAt subject env (machine i) (turn i)).isSome = true) :
    stepAt subject env (machine i) (turn i) = some (machine (i+1)) := by
  rw [machine]
  cases eq : stepAt subject env (machine i) (turn i) with
  | none => rw [eq] at ok; cases ok
  | some => rfl

def matchesAt (i : Nat) (act : ActId) : Bool :=
  (rowFrame? (machine i) (turn i)).isSome && owner (focus i) r == act &&
    Name.path ⟨focus i, r, false, [base]⟩ code (ledger i) == some path

theorem recorded {i : Nat} {act : ActId} (check : matchesAt i act = true) :
    Name.request ⟨focus i, r, false, [base]⟩ code (ledger i) = some (req i act) := by
  simp only [matchesAt, Bool.and_eq_true, beq_iff_eq] at check
  simp only [Name.request, check.2, Option.map_some, Name.atPath, check.1.2, req]

theorem prior {i : Nat} {act : ActId} (check : matchesAt i act = true) :
    (heldAt i).binding (req i act) :=
  ⟨⟨focus i, r, false, [base]⟩, rfl, recorded check⟩

theorem word (i : Nat) : (heldAt i).descriptor base :=
  ⟨⟨focus i, r, false, [base]⟩, rfl, List.mem_singleton_self _⟩

theorem advance {i : Nat} {before : Needs} {act : ActId}
    (old : Checked subject env (machine i) (ledger i) before)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (after : matchesAt (i+1) act = true)
    (change : RowChange code (machine i) (machine (i+1)) (turn i) (ledger i) before.binding (req (i+1) act))
    (words : Words (machine i).store (machine (i+1)).store before base) : PrefixAt (i+1) := by
  refine old.step (runs ok) (single (focus (i+1)) false) ?_
  intro name eq
  change name = (⟨focus (i+1), r, false, [base]⟩ : Kernel.ReferenceSelection.Name) at eq
  subst name
  refine ⟨⟨_, recorded after, change⟩, ?_⟩
  intro p mem
  change p ∈ [base] at mem
  rw [List.mem_singleton.mp mem]
  exact words

#eval show IO Unit from do
  let obs := [matchesAt 2 parent, matchesAt 3 parent, matchesAt 4 child, matchesAt 5 child,
    formation code (machine 1) (machine 2) (turn 1) (ledger 1) parent r == some path,
    rebound (machine 2) (machine 3) (.binding parent r), rebound (machine 4) (machine 5) (.binding child r)]
  unless obs == [true, true, true, true, true, false, false] do throw <| IO.userError (reprStr obs)

end NestedSelection
