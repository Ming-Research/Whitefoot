import Fixtures.FormedReferences
import Whitefoot.OwnProofs.TargetIdentities

/-! # Reading a saved target at a launch [REF-1]

Compare the actual binding on arrival with the ledger's reconstruction.
The two successful walks need only agree on the root and captured offsets.
The existence of the second walk is a separate obligation. -/

namespace FormedReferences.LaunchTargets

open Kernel DerivedSites

theorem reread {L : Ledger} {act : ActId} {loop : SPos} {r : String} {e : LastBound}
    {q : TargetPlace} {v : Valuation} {before after : Store} {base x : Sel}
    (entry : L.headers act (targetName loop r) = some e) (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (kept : q.place.steps.all isKept = true)
    (root : rootSel before act q.place.root = some base)
    (root' : rootSel after act q.place.root = some base)
    (held : (before.root? (.binding act r)).bind Held.sel? = some x)
    (first : concretize siteCells v before act q.place = some x)
    (exists_ : ∃ y, concretize siteCells v after act q.place = some y)
    (k : Nat) (G : TargetMap) :
    headerTarget L after act (targetName loop r) =
      TargetIdentities.renew k before act G (k, r) := by
  obtain ⟨y, last⟩ := exists_
  have eq := concretize_kept kept root root' first last
  simp only [headerTarget, entry, Option.bind_some, path, numbers, last,
    TargetIdentities.renew, ite_true, held, eq]

/-- Follow the root strand to the first launch it takes. Observe the holder
before the header row, separately from the offsets the ledger takes along. -/
def check (c : Case) (w : RefFlow) (loop : SPos) (r : String) :
    Nat → Machine SourcePt → Ledger → Option Sel → String
  | 0, _, _, _ => "no launch"
  | n + 1, m, L, saved =>
    match rowFrame? m (.strand []), stepBy c.code env m [] with
    | some f, some next =>
      let h := (w.reads.stepAt w.names (w.nodeAt f.point)).header
      let here := if h.any (fun pair => pair.1 == loop && pair.2.contains r) then
          TargetIdentities.renew 0 m.store f.act (fun _ => none) (0, r)
        else saved
      if next.members.any (·.2.taken) then
        let S := launchStore m f
        let A := L.atLaunch params c.source f
        let fromHead := here.map (·.capture [])
        let fromSite := (headerTarget A S f.act (targetName loop r)).map (·.capture [])
        let a := Place.binding f.act (binderName c.array.1 c.array.2)
        let changed := (S.root? (.binding f.act r)).bind Held.sel?
        let named := (c.code.outerReferences c.site).any fun (_, qs) => qs.any fun q =>
            q.any fun p => p.current.any fun t => t.loop == loop && t.holder == r
        let tests := [("first", !m.members.any (·.2.taken)), ("position", f.point.pos == c.site.first),
          ("header", fromHead == some (.range a.run (c.places c.slots))), ("ledger", fromSite == fromHead),
          ("rebound", changed.map (·.capture []) != fromHead), ("listed", named)]
        let failed := (tests.filter fun x => !x.2).map Prod.fst
        if failed.isEmpty then "" else
          let targets := (c.code.outerReferences c.site).map fun z =>
            (z.1, z.2.map fun (q : Option ResolvedPlace) => q.bind (·.current))
          s!"failed {failed} at {f.point.pos}, targets {reprStr targets}, names {w.names}"
      else check c w loop r n next (L.stepIn (flowAt c.code (some w)) m (.strand []) next) here
    | none, some next => check c w loop r n next (L.stepIn (flowAt c.code (some w)) m (.strand []) next) saved
    | _, none => s!"no step with {n} remaining"

#eval show IO Unit from do
  let some c := cases[5]? | throw <| IO.userError "missing alias case"
  let some w := flowOf params c.source c.source.entryPt | throw <| IO.userError "missing flow"
  let why := check c w [4] (binderName "r" [3]) 100 (Machine.start c.code) {} none
  unless why.isEmpty do throw <| IO.userError why

end FormedReferences.LaunchTargets
