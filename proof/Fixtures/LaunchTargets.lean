import Fixtures.FormedReferences
import Whitefoot.LaunchFrames
import Whitefoot.MemberSteps
import Whitefoot.OwnProofs.TargetIdentities
import Whitefoot.SiblingStatements

/-! # Reading a saved target at a launch [REF-1]

Compare the actual binding on arrival with the ledger's reconstruction.
The second walk needs the same root and captured offsets, and the shapes
of the storage it visits. -/

namespace FormedReferences.LaunchTargets

open Kernel DerivedSites

/-- Requiring a statement view at a pending counted launch rules out both
forms of iteration view, even before its first member has started. -/
theorem pendingLoop {T K C P Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {R : RunReading P Q T}
    {m : Machine P} {s : StrandId} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (running : RunningFrame c env m s st g) (site : AtSite c m st g members cells next)
    (choice : env.overlap g.origin (m.counts g.origin).sites = true) (node : AtNode prog r g.point fn i f b)
    (view : (∃ it, R.views g.point = .loop it) ∨ (∃ cert, R.views g.point = .certified cert)) :
    ¬ RunsViewedAt c env prog r R m := by
  intro viewed
  obtain ⟨xs, eq, _⟩ := (viewed s st g members cells next fn i f b running site choice node).1
  rw [eq] at view
  rcases view with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Put a selection saved in machine names into the launching frame's names. -/
def named (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (·.renamed g))

/-- Reading the actual owner's binding and renaming the selection commutes
with renewal in the renamed store, even when the reference has no elements. -/
theorem arrival (m : Machine SourcePt) (f : Frame SourcePt) (r : String) (k : Nat) (G : TargetMap) :
    ((m.store.root? (.binding (homeIn f.point.inside f.act r) r)).bind Held.sel?).map
      (named (LaunchFrame.rename f)) =
    TargetIdentities.renew k (launchStore m f) f.act G (k, r) := by
  let g := LaunchFrame.rename f
  have key : g (.binding (homeIn f.point.inside f.act r) r) = .binding f.act r := by
    have flip : g (.binding f.act r) = .binding (homeIn f.point.inside f.act r) r := by
      simp [g, LaunchFrame.rename, swapOwner]
    exact (congrArg g flip.symm).trans (LaunchFrame.inverse f _)
  have h := Store.root?_renamed (g := g) (fun _ _ => swapOwner_injective _ _) m.store
    (.binding (homeIn f.point.inside f.act r) r)
  rw [key] at h
  simp only [TargetIdentities.renew, ite_true]
  change _ = ((m.store.renamed g).root? (.binding f.act r)).bind Held.sel?
  rw [h]
  cases m.store.root? (.binding (homeIn f.point.inside f.act r) r) with
  | none => rfl
  | some x => cases x <;> rfl

theorem back (f : Frame SourcePt) (x : Sel) :
    named (LaunchFrame.rename f) (named (LaunchFrame.rename f) x) = x := by
  cases x with
  | one p => exact congrArg Sel.one (LaunchFrame.twice f p)
  | elems b es =>
    cases b
    simp only [named, LaunchFrame.twice, List.map_map, Function.comp_def, List.map_id']

private theorem step {v : Valuation} {before after : Store} {x y : Sel} {a : StepR String}
    (kept : isKept a = true) (shape : x.stepShaped siteCells v after a = true)
    (first : selStep siteCells v before x a = some y) :
    selStep siteCells v after x a = some y := by
  cases x with
  | elems =>
    cases a <;> first | exact first | exact absurd kept (by simp [isKept, isPlain])
  | one p =>
    cases a with
    | field => exact first
    | index | range =>
      cases old : descriptor before p with
      | none => simp [selStep, old] at first
      | some d =>
        cases now : descriptor after p with
        | none => simp [Sel.stepShaped, Sel.lenShaped, now] at shape
        | some d' =>
          rw [selStep, old] at first
          rw [selStep, now]
          exact first
    | _ => exact absurd kept (by simp [isKept, isPlain])

theorem replay {v : Valuation} {before after : Store} {act : ActId} {p : RPlace String}
    (kept : p.steps.all isKept = true)
    (roots : rootSel before act p.root = rootSel after act p.root)
    (shape : shapedAlong siteCells v after act p = true) {x : Sel}
    (first : concretize siteCells v before act p = some x) :
    concretize siteCells v after act p = some x := by
  have walk : ∀ n ≤ p.steps.length, ∀ z,
      concretize siteCells v before act (p.take n) = some z →
      concretize siteCells v after act (p.take n) = some z := by
    intro n
    induction n with
    | zero => simp [concretize, RPlace.take, roots]
    | succ n ih =>
      intro le z endAt
      have lt : n < p.steps.length := le
      have at_ := List.getElem?_eq_getElem lt
      have next (s : Store) : concretize siteCells v s act (p.take (n + 1)) =
          (concretize siteCells v s act (p.take n)).bind fun u => selStep siteCells v s u p.steps[n] := by
        simp only [concretize, RPlace.take, List.take_add_one, at_, Option.toList_some, List.foldl_append]
        rfl
      rw [next] at endAt ⊢
      obtain ⟨u, prev, got⟩ := Option.bind_eq_some_iff.mp endAt
      have there := ih (Nat.le_of_lt lt) u prev
      have ok := List.all_eq_true.mp shape n (List.mem_range.mpr lt)
      rw [at_] at ok
      simp only [there, Option.all_some] at ok
      rw [there, Option.bind_some]
      exact step (List.all_eq_true.mp kept _ (List.getElem_mem lt)) ok got
  have full : p.take p.steps.length = p := by simp [RPlace.take]
  rw [← full] at first ⊢
  exact walk _ (Nat.le_refl _) _ first

theorem reread {L : Ledger} {act : ActId} {loop : SPos} {r : String} {e : LastBound}
    {q : TargetPlace} {v : Valuation} {before after : Store} {base x : Sel}
    (entry : L.headers act (targetName loop r) = some e) (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (kept : q.place.steps.all isKept = true)
    (root : rootSel before act q.place.root = some base)
    (root' : rootSel after act q.place.root = some base)
    (held : (before.root? (.binding act r)).bind Held.sel? = some x)
    (first : concretize siteCells v before act q.place = some x)
    (shape : shapedAlong siteCells v after act q.place = true)
    (k : Nat) (G : TargetMap) :
    headerTarget L after act (targetName loop r) =
      TargetIdentities.renew k before act G (k, r) := by
  have last := replay kept (root.trans root'.symm) shape first
  simp only [headerTarget, entry, Option.bind_some, path, numbers, last,
    TargetIdentities.renew, ite_true, held]

/-- Equal empty selections need not give equal captured endpoints. -/
def empty (n : Nat) : Ledger :=
  let q : TargetPlace := { place := ⟨.binding "a", [.range arrayCell (.at 0) (.at 1)]⟩,
                           offsets := [.lit n, .lit n] }
  { headers := fun _ key => if key == targetName [0] "r" then
      some { target := { place := some q }, values := [some n, some n], whole := some q }
    else none }

def emptyAt (n : Nat) : Bool :=
  let a := Place.binding ([], 0) "a"
  let s : Store := { roots := [(a.root, .owned (.fullArray [.int 64 false 0]))] }
  let L := empty n
  let x := headerTarget L s ([], 0) (targetName [0] "r")
  (x.map (·.capture [])) == some (.range a.run []) &&
    [0, 1].all fun i => launchOffset L ([], 0) (.header [0] "r" (.binding "a") i) == some n

#guard emptyAt 0 && emptyAt 1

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
