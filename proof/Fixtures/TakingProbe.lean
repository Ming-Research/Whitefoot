import Fixtures.ArrivalMoments
import Fixtures.EdgesTaken

namespace TakingProbe
open Kernel Fixture DeclaredPlaces

section
open ArrivalMoments

def shown (steps : List (Except String Step)) : List String :=
  steps.map fun
    | .error e => "error " ++ e
    | .ok s => s!"{s.text} | " ++ "; ".intercalate (s.seen.map fun x =>
        s!"{x.tag} held {x.held} moment {x.moment} before {x.before} row {x.row} noEnds {x.noEnds} placed {x.placed} referred {x.referred}") ++
      s!" | releases {reprStr s.releases} leaving {s.leaving} made {s.made} back {s.back} missed {s.missed}"

def show_ (prm : RowParams) (text : String) : IO Unit := do
  for (what, steps) in [("as they are", stepsOf prm text), ("no end", stepsOf prm text (change := unended)),
      ("no write", stepsOf prm text (change := unwritten))] do
    IO.println s!"== {what}"
    for l in shown steps do IO.println l

#eval show_ sparing twoParted
#eval show_ handling gaveUp
#eval show_ DeclaredPlaces.params updated
#eval IO.println (reprStr ((DeclaredPlaces.machines { source := (treeOf twoParted).elim (readSource (.node "" [])) readSource, params := sparing }).length))
end

section
open EdgesTaken
#eval stepsOf handling gaveUp "give_up" [3] 0
#eval stepsOf handling gaveUp "give_up" [3] 21
#eval stepsOf handling gaveUp "give_up" [3] 22
#eval stepsOf handling gaveUp "give_up" [3] 22 (acts := unmade)
#eval stepsOf handling gaveUp "give_up" [3] 22 (store := other "#list1")
#eval stepsOf handling gaveUp "give_up" [3] 21 (store := other "#list0")
#eval stepsOf handling gaveUp "give_up" [3] 17
#eval stepsOf DeclaredPlaces.params matched "main" [2] 0
#eval stepsOf DeclaredPlaces.params matched "main" [2] 0 (acts := unconsumed)
#eval stepsOf DeclaredPlaces.params matched "main" [2] 0 (store := other (binderName "n" [2, 1]))
#eval [0, 1, 2, 3].map fun ph => stepsOf DeclaredPlaces.params counted "main" [1] ph
#eval [0, 1, 2, 3].map fun ph => stepsOf DeclaredPlaces.params counted "main" [1] ph (acts := unwritten)
#eval [0, 1, 2, 3].map fun ph => stepsOf DeclaredPlaces.params counted "main" [1] ph (store := other (binderName "k" [0]))
end
end TakingProbe
