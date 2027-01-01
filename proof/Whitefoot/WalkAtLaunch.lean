module

public import Whitefoot.PlaceAccesses
public import Whitefoot.CallProof.MemberListed

/-!
# A place a row read, as the launch's reading selects it (PAR-1, REF-1)

`place_walk` gives the steps that lead a row of a member to the place it reads,
from the binding the source names or from what a reference variable holds.
`Selected.at_launch` takes the same steps in the store of the launching machine
(`siteReading`): where the walk begins at what the launch's ledger and store
give the reference (`Origin`), under numbers the offsets have at the member's
visit, the entry's location selects the very place the row read. The store the
member itself has written is not asked: a kept step selects by its offset
(`Walk.identity`).

`Origin` of a reference declared outside the member is the held-reference fact
of #2395; of a binding it is immediate.
-/

@[expose] public section


namespace Kernel.PlaceWalk

open ReferenceSelection (Readable Ordinary homesOf names)
open CallProof (ListedSelection)

/-! ## Steps a call does not move -/

theorem during_kept : ∀ {ss : List (StepR String)}, ss.all isKept = true → stepsDuringCall ss = ss
  | [], _ => rfl
  | [s], kept => by
    have one : isKept s = true := by simpa using kept
    cases s <;> first | rfl | (simp [isKept, isPlain] at one)
  | s :: t :: ss, kept => by
    have rest : (t :: ss).all isKept = true := by
      rw [List.all_cons, Bool.and_eq_true] at kept
      exact kept.2
    exact congrArg (List.cons s) (during_kept rest)

/-! ## The selection in the launch store -/

section Launch

variable {src : Source} {L : Ledger} {m : Machine SourcePt} {f : Frame SourcePt} {v : Valuation}
  {targets : Nat × String → Option Sel} {x y : Sel} {ds : List Place} {q : SitePlace}

theorem path_selected (loc : q.loc = .path q.place)
    (root : ReferenceSelection.RootAt m.store (homesOf src L f) q.place.root x)
    (walk : ReferenceSelection.Walk v x q.place.steps y ds) (reads : Readable m.store ds) (ordinary : Ordinary f ds) :
    q.loc.duringCall.select siteCells v (siteStore src L m f) f.act targets =
      some (ReferenceSelection.rename (names f) y) := by
  rw [loc]
  change concretize siteCells v (siteStore src L m f) f.act ⟨q.place.root, stepsDuringCall q.place.steps⟩ = _
  rw [during_kept walk.kept]
  exact ReferenceSelection.Walk.path (p := q.place) (walk.rename _) root.launch (reads.launch ordinary)

theorem cover_selected {key : String} {ss : List (StepR String)} (loc : q.loc = .cover q.place (0, key) ss false)
    (base : targets (0, key) = some (ReferenceSelection.rename (names f) x))
    (walk : ReferenceSelection.Walk v x ss y ds) (reads : Readable m.store ds) (ordinary : Ordinary f ds) :
    q.loc.duringCall.select siteCells v (siteStore src L m f) f.act targets =
      some (ReferenceSelection.rename (names f) y) := by
  rw [loc]
  change (stepsDuringCall ss).foldl (fun acc s => acc.bind fun sel => selStep siteCells v (siteStore src L m f) sel s)
    (targets (0, key)) = _
  rw [during_kept walk.kept, base]
  exact (walk.rename _).eval (reads.launch ordinary)

/-- The names of the launch store, read back, are the machine's. -/
theorem names_back (f : Frame SourcePt) (p : Place) : (p.renamed (names f)).renamed (names f) = p := by
  cases p with
  | mk root path =>
    show (⟨names f (names f root), path⟩ : Place) = ⟨root, path⟩
    rw [show names f (names f root) = root from swapOwner_twice _ _ _]

end Launch

/-! ## What the walk begins at -/

/-- The selection `from_` is what `start` names at the launch: along its steps
from its root, or from what the variable of its loop-header summary referred to
at that header. -/
inductive Origin (src : Source) (L : Ledger) (m : Machine SourcePt) (f : Frame SourcePt) (q : SitePlace)
    (v : Valuation) (start : TargetPlace) (from_ : Sel) : Prop
  | path (x : Sel) (ds : List Place) (plain : start.current = none)
      (root : ReferenceSelection.RootAt m.store (homesOf src L f) start.place.root x)
      (walk : ReferenceSelection.Walk v x start.place.steps from_ ds)
      (reads : Readable m.store ds) (ordinary : Ordinary f ds)
  | cover (t : CurrentTarget) (x : Sel) (ds : List Place) (current : start.current = some t)
      (outside : q.localHeader t.loop = false)
      (saved : headerTarget L (siteStore src L m f) f.act (targetName t.loop t.holder) =
        some (ReferenceSelection.rename (names f) x))
      (walk : ReferenceSelection.Walk v x t.steps from_ ds) (reads : Readable m.store ds) (ordinary : Ordinary f ds)

/-- A binding of the launching frame begins where it stands. -/
theorem Origin.direct {src : Source} {L : Ledger} {m : Machine SourcePt} {f : Frame SourcePt} {q : SitePlace}
    {v : Valuation} (r : String) :
    Origin src L m f q v { place := ⟨.binding r, []⟩ } (.one (Place.binding (ReferenceSelection.owner f r) r)) :=
  .path _ [] rfl (.localRoot r) (.nil _) (fun _ no => by cases no) (fun _ no => by cases no)

section Selection

variable {src : Source} {L : Ledger} {m : Machine SourcePt} {f : Frame SourcePt} {v : Valuation}
  {get : Place → Option Held} {x : MemberCtx} {p : SPos} {act : ActId} {t : Tree} {target : Option TargetPlace}
  {r : ResolvedPlace} {d : Place}

/-- **The entry selects the place read.** `g` gives the machine's name of each
root the row names. -/
theorem Selected.at_launch (S : Selected get x.toFnReads p act t target r d) (g : Root → Root)
    (origin : Origin src L m f (x.name p r) v S.start.toTargetPlace (ReferenceSelection.rename g S.from_))
    (numbers : Numbers v S.start.offsets.length S.ks)
    (reads : Readable m.store (S.ds.map (Place.renamed g))) (ordinary : Ordinary f (S.ds.map (Place.renamed g))) :
    (x.name p r).loc.duringCall.select siteCells v (siteStore src L m f) f.act
        (fun k => headerTarget L (siteStore src L m f) f.act k.2) =
      some (.one ((d.renamed g).renamed (names f))) := by
  have walk := (S.walk v numbers).rename g
  cases origin with
  | path z ds plain root before known plainly =>
    have plain : S.start.current = none := plain
    have place := S.adds.place
    rw [plain] at place
    have current := S.adds.current
    rw [plain] at current
    have place : r.place = ⟨S.start.place.root, S.start.place.steps ++ S.added⟩ := place
    have loc : (x.name p r).loc = .path (x.name p r).place := by
      unfold SitePlace.loc
      rw [show (x.name p r).current = none from current]
    refine path_selected (x := z) (y := .one (d.renamed g)) (ds := ds ++ S.ds.map (Place.renamed g)) loc ?_ ?_ ?_ ?_
    · show ReferenceSelection.RootAt _ _ r.place.root z
      rw [place]
      exact root
    · show ReferenceSelection.Walk _ _ r.place.steps _ _
      rw [place]
      exact before.append walk
    · intro w mem
      exact (List.mem_append.mp mem).elim (known w) (reads w)
    · intro w mem
      exact (List.mem_append.mp mem).elim (plainly w) (ordinary w)
  | cover h z ds here outside saved before known plainly =>
    have here : S.start.current = some h := here
    have current := S.adds.current
    rw [here] at current
    have current : (x.name p r).current = some { h with steps := h.steps ++ S.added } := current
    have loc : (x.name p r).loc =
        .cover (x.name p r).place (0, targetName h.loop h.holder) (h.steps ++ S.added) false := by
      unfold SitePlace.loc
      rw [current]
      simp only [outside, Bool.false_eq_true, ite_false]
    refine cover_selected (x := z) (y := .one (d.renamed g)) (ds := ds ++ S.ds.map (Place.renamed g)) loc saved
      (before.append walk) ?_ ?_
    · intro w mem
      exact (List.mem_append.mp mem).elim (known w) (reads w)
    · intro w mem
      exact (List.mem_append.mp mem).elim (plainly w) (ordinary w)

end Selection

/-! ## The entry covers the read -/

section Listed

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m : Machine SourcePt}
  {f : Frame SourcePt} {i : Nat} {u : FootAccess SitePlace} {q : SitePlace} {v : Valuation} {d : Place}
  {values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop}

/-- The reading of a site's view at its launch under the values `values` admits.
It is `siteReading` for a taken site and `statementReading` for any. -/
noncomputable def readingWith (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger)
    (values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop) :
    LaunchReading SourcePt SitePlace String :=
  { siteReading c env history with value := values }

/-- An entry whose location selects `d` in the launch store stands for it. -/
theorem selected_denotes (mem : u ∈ ((c.code.launchView f.point).member i).accesses)
    (external : u.own = false) (resolved : u.place = some q) (value : values m f i q v)
    (stands : (readingWith c env history values).Stands m f v q.loc.duringCall)
    (selected : q.loc.duringCall.select siteCells v (siteLaunchStore c env m f history) f.act
        (fun k => headerTarget (launchLedger c env m f history) (siteLaunchStore c env m f history) f.act k.2) =
      some (.one (d.renamed (names f)))) :
    launchDenotes (readingWith c env history values) m f i q d := by
  have listed : ListedSelection (readingWith c env history values) m f i u q q.loc v (.one (d.renamed (names f))) :=
    { mem, external, resolved, named := rfl, value, stands, selected }
  have at_ := listed.place (z := d.renamed (names f)) (List.mem_singleton_self _)
  have back : (readingWith c env history values).place f.point f.act (d.renamed (names f)) = d := names_back f d
  rwa [back] at at_

end Listed

#print axioms Selected.at_launch
#print axioms selected_denotes

end Kernel.PlaceWalk
