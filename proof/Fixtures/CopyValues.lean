import Fixtures.LentAccess
import Fixtures.AccumulatedForms
import Whitefoot.CallProof.CopyValues

/-! A row stores no reference at a member's copy of a cell
(`CallProof.InputReach.RowsSpareCopies`), so no copy holds one
(`CallProof.InputReach.CopiesHoldNone`). Both are checked at each turn of a
program whose iterations accumulate and bind references. A reference variable
made a cell by hand fails both, but only where its members have copies. -/

namespace CopyValues

open Kernel DerivedSites MemberProbe LentAccess

section
variable {C : Type} [Code C SourcePt] (c : C) (env : Env)

def turnsOf : Nat → Machine SourcePt → List Turn
  | 0, _ => []
  | n + 1, m =>
    match (strandSteps c env m)[0]? with
    | some (who, post) => ⟨m, post, who⟩ :: turnsOf n post
    | none => []

/-- The roots at which the row of a turn records a reference. -/
def bound (t : Turn) : List Root :=
  match t.pre.strand? t.who with
  | none => []
  | some st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) t.pre.store [] with
      | .ok _ evs _ => evs.filterMap fun
        | .refBind R _ _ => some R
        | _ => none
      | _ => []
    | _, _, _ => []

end

def isCopy : Root → Bool
  | .binding a n => a.1 != [] && n.startsWith copyPrefix
  | _ => false

/-- Whether the copies of a store hold no reference. -/
def spared (s : Store) : Bool := s.roots.all fun (R, h) => !isCopy R || h.places.isEmpty

structure Finding where
  /-- The execution ended. -/
  ended : Bool
  /-- Some member had a copy. -/
  copies : Bool
  /-- Some row of a member recorded a reference. -/
  binds : Bool
  rows : Bool
  stores : Bool
  deriving DecidableEq, Repr

def find {C : Type} [Code C SourcePt] (c : C) (overlapped : Bool) : Finding :=
  let ts := turnsOf c { overlap := fun _ _ => overlapped } fuel (Machine.start c)
  { ended := ts.getLast?.any (·.post.ended.isSome)
    copies := ts.any fun t => t.post.store.roots.any (isCopy ·.1)
    binds := ts.any fun t => t.who != [] && !(bound c t).isEmpty
    rows := ts.all fun t => (bound c t).all fun R => !isCopy R
    stores := ts.all fun t => spared t.post.store }

/-- Each iteration refers to its own temporary and to the cell, and adds
through the second reference. -/
def summed : Program :=
  { name := "a sum through a reference"
    source := AccumulatedForms.calling AccumulatedForms.adder
      ["    let t = i;", "    let q = &t;", "    let w = q^;", "    add(p: &s, v: w);"]
    watch := [("s", [0], u64V 16)], refers := true }

#guard wrong summed == []
#guard find summed.code true == ⟨true, true, true, true, true⟩

/-- Each iteration assigns the variable `r` the same reference. -/
def rebinding : Source := mainOf ("  let x = 1_u64;" :: "  let y = 2_u64;" :: "  let r = &x;" :: times 2 ["    set r = &y;"])

/-- `r` as a cell of the loop, which no reading gives. -/
def rebound : AccumulatedForms.Forced :=
  { code := ⟨codeOf rebinding, [{ fn := "main", first := [3], count := 1, form := .loop }]⟩
    cells := [{ cell := Place.binding ([], 0) (binderName "r" [2]), family := .mark (.int 64 false 0) }] }

-- Overlapped, the row stores the reference at the copy, and the copy holds it.
#guard
  let f := find rebound true
  f.copies && f.binds && !f.rows && !f.stores

-- In order the members have no copies, and the same row stores it at `r`.
#guard
  let f := find rebound false
  f.ended && !f.copies && f.rows && f.stores

end CopyValues
