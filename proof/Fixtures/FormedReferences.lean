import Fixtures.DerivedSites
import Whitefoot.RaceByEvents
import Whitefoot.SiteLaunches

/-! # What an outer reference holds at a launch

In the program below, `r` leads to the run of `a` from 2 up to 6, `q` to the
part of that run from its 1 up to its 3, and `e` to the element of `b` at `k`.
Then `k` is assigned, and the iterations of a loop name `q` and `e` but not `r`.
They read `k`, which keeps the loop out of a run with the assignment. At
the loop's launch the members' views have for each of the two a location whose
offsets are what the references keep (`launchOffset`), so it selects the places
the references hold (`SiteReferencesFormed`): `q^[0]` is `a[3]`, and `e^` the
element for the `k` of the formation. A reference to another place fails the
check. -/

namespace FormedReferences

open Kernel DerivedSites

def program : Source :=
  mainOf ([array "a" 6, array "b" 3] ++ partOfRun ++
    ["  let k = 1_u64;", "  let e = &b[k];", "  set k = 2_u64;"] ++
    times 2 ["    let x = e^;", "    let y = k;", "    set q^[i] = x;"])

def loop : SourceSite := { fn := "main", first := [7], form := .loop }

def code : SiteCode := ⟨{ source := program, params := secondCaseParams }, [loop]⟩

-- A site granted in the loop's body is written in the loop's entry too.
#guard (sitesOf secondCaseParams program).any fun s => { s with inner := [] } == loop

def env : Env := { overlap := fun _ _ => true }

/-- The machine at which a frame launches a site, with that frame, looked for
along the root's own steps. -/
def launchFrom (code : SiteCode) : Nat → Machine SourcePt → Option (Machine SourcePt × Frame SourcePt)
  | 0, _ => none
  | n + 1, m =>
    let launching : Option (Frame SourcePt) :=
      (m.strand? []).bind fun st => st.frames.head?.filter fun f =>
        match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
        | .ok _ _ (.overlap ..) => true
        | _ => false
    match launching with
    | some f => some (m, f)
    | none => (stepBy code env m []).bind (launchFrom code n)

def launched : Option (Store × ActId) :=
  (launchFrom code 60 (Machine.start code)).map fun (m, f) => (launchStore m f, f.act)

/-- What `f` says of the reference named `x`: the store of the launch, its
activation, the variable and the location its view has for it. -/
def ofReference {A : Type} (x : String) (f : Store → ActId → String → ResolvedPlace → A) : Option A :=
  launched.bind fun (st, act) =>
    ((code.outerReferences loop).find? fun (r, _) => (scopeAt ((program.fn? "main").getD default) [7]).contains (x, r)).map
      fun (r, q) => f st act r q

/-- The slots of `main`'s array `x`, declared at `p`, that places are, or none
where one is no such slot. -/
def slotsOf (x : String) (p : SPos) (ps : List Place) : List (Option Nat) :=
  ps.map fun y => (List.range 6).find? fun i =>
    y == (Place.binding ([], 0) (binderName x p)).below (Layout.slotPath i)

-- The members name two reference variables, and not the one `q` goes through.
#guard (code.outerReferences loop).length == 2

-- Each holds what its location selects.
#guard ofReference "q" holdsFormed == some true
#guard ofReference "e" holdsFormed == some true
#guard ofReference "r" holdsFormed == none

-- The places are the ones the program reaches.
#guard (ofReference "q" fun st act _ q => (formedTargets st act q).map (slotsOf "a" [0])) == some (some [some 3, some 4])
#guard (ofReference "e" fun st act _ q => (formedTargets st act q).map (slotsOf "b" [1])) == some (some [some 1])

-- The offsets are read from the references, each counted in the run it was
-- counted in: `e` keeps the 1 it was formed for and not the 2 `k` has now.
#guard (ofReference "e" fun st act _ q => q.offsets.map (launchOffset st act)) == some [some 1]

/-- The launch's store where `q` holds the slots `slots` of `a`. -/
def leading (st : Store) (act : ActId) (r : String) (slots : List Nat) : Store :=
  let a := Place.binding act (binderName "a" [0])
  { st with roots := (.binding act r, .range ⟨a, false⟩ (slots.map fun i => a.below (Layout.slotPath i))) :: st.roots }

-- A reference that held another place than its location selects would fail.
#guard (ofReference "q" fun st act r q => holdsFormed (leading st act r [3, 4]) act r q) == some true
#guard (ofReference "q" fun st act r q => holdsFormed (leading st act r [2, 3]) act r q) == some false

end FormedReferences
