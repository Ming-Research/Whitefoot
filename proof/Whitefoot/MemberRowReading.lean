module

public import Whitefoot.MemberSelections
public import Whitefoot.MemberReaders
public import Whitefoot.ReadBodies.Releases

/-!
# Reading source rows at the activation that reached a site

The chapter 7 reader derives walks from the body. Only the places they
release depend on the activation. Marking a cell changes neither fact.
-/

@[expose] public section


namespace Kernel.RowsAlong

private theorem mapReleases {α : Type} (f : Root → Root)
    (k l : α → Option (Place × (Owned → List ObjId)))
    (eq : ∀ x, l x = (k x).map fun e => (e.1.renamed f, e.2)) (xs : List α) :
    xs.mapM l = (xs.mapM k).map (releasesRenamed f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, eq, ih]
    cases k x <;> cases xs.mapM k <;> rfl

open ReadBodies in
theorem bodyReader_follows {T : Type} [DecidableEq T] (b : ReadBodies T) (tc : TypeCells T) (prm : RowParams) :
    ReaderFollows (b.params tc prm) where
  release names pt gone := releaseParam_follows tc b.edge names pt gone
  displaced _ _ _ _ := rfl
  parts names pt := by
    change b.taken tc pt _ = (b.taken tc pt _).map _
    unfold ReadBodies.taken
    cases b.takenAs tc pt with
    | none => rfl
    | some e => simp [TakenParts.renamed, Place.renamed, Place.binding, names, Function.comp_def]
  remaining := by
    intro f a a' names pt gone
    change b.remaining tc pt a' = (b.remaining tc pt a).map (releasesRenamed f)
    unfold ReadBodies.remaining
    cases b.nodesOf pt with
    | none => rfl
    | some pair =>
      obtain ⟨body, js⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind]
      apply mapReleases
      rintro ⟨l, t⟩
      cases l with
      | path p =>
        obtain ⟨root, steps⟩ := p
        cases root <;> try rfl
        simp [Place.renamed, Function.comp_def, names]
      | _ => rfl

theorem ReaderFollows.marking {c : SiteCode} (h : ReaderFollows c.base.params) :
    ReaderFollows c.marking.base.params where
  release := h.release
  remaining := h.remaining
  parts := h.parts
  displaced src pt a a' := by
    simp only [SiteCode.marking, h.displaced src pt a a']

end Kernel.RowsAlong

namespace Kernel.MemberSelections

variable {m : Machine SourcePt} {c : SiteCode} {R : StrandReach}

/-- The row dispatches to ordinary source code rather than a loop header,
loop end or the starter's last edge. -/
def Ordinary (c : SiteCode) (pt : SourcePt) : Prop :=
  (pt.phase == 2 && c.isLoop pt.fn pt.pos) = false ∧
  (pt.phase == loopLaunchPhase && c.isLoop pt.fn pt.pos) = false ∧
  (pt.phase == runLeavePhase && c.inRun pt.fn pt.pos) = false

theorem ordinary {pt : SourcePt} (h : Ordinary c pt) (a : ActId) :
    c.plainRow pt a = sourceRowOf c.base.params c.base.source posInfo pt a := by
  unfold SiteCode.plainRow
  cases c.base.source.fn? pt.fn <;> simp [h.1, h.2.1, h.2.2]

theorem member {xs ys : List (ActId × MemberAt)} {own : ActId} {w : MemberAt}
    (running : m.running = xs ++ (own, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom own y)
    (live : ∀ r, m.store.rootExists (viewNames m.running r) = m.store.rootExists r)
    (held : ∀ r v, m.store.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    (rd : RowsAlong.ReaderFollows c.base.params) (plain : R.redirect = []) {pt : SourcePt}
    (site : c.siteAt pt = none) (caller : pt.caller = some (.member w)) (has : c.hasMember w = true)
    (phase : pt.phase ≠ memberReturnPhase) (ord : Ordinary c.marking {pt with caller := none}) :
    let u := sourceRowOf c.marking.base.params c.base.source posInfo {pt with caller := none} w.base
    let g := viewNames m.running
    let f := viewNames (xs ++ ys) ∘ w.inBase own
    let C := RowsAlong.ControlAlong f
    NamedRows g (MemberAt.Sound g f) (MemberAt.Refused C) (w.Ends own C)
      R m.store m.asSource.store (c.rowAt pt own) u ∧
    ResultAlong g (MemberAt.Sound g f) (MemberAt.Refused C) (w.Ends own C)
      (execRow R (c.rowAt pt own) m.store []) (execRow R u m.asSource.store []) := by
  have row : c.rowAt pt own =
      w.row own (sourceRowOf c.marking.base.params c.base.source posInfo {pt with caller := none} own) := by
    simp only [SiteCode.rowAt, site, caller, has, phase, ordinary ord, ite_true, ite_false,
      beq_iff_eq]
    rfl
  rw [row]
  exact ⟨MemberAt.namedRows running apart live held (rd.marking (c := c)) _ _ _ plain,
    w.sourceRow_asSource own running apart live held (rd.marking (c := c)) _ _ _ plain⟩

theorem callee {act : ActId} (fixed : ∀ n, viewNames m.running (.binding act n) = .binding act n)
    (live : ∀ r, m.store.rootExists (viewNames m.running r) = m.store.rootExists r)
    (rd : RowsAlong.ReaderFollows c.base.params) (plain : R.redirect = []) {pt : SourcePt}
    (site : c.siteAt pt = none) (caller : pt.caller = none) (ord : Ordinary c pt) :
    let g := viewNames m.running
    let u := sourceRowOf c.base.params c.base.source posInfo pt act
    NamedRows g (fun _ => True) (fun _ _ => False) (RowsAlong.ControlAlong g)
      R m.store m.asSource.store (c.rowAt pt act) u ∧
    ResultAlong g (fun _ => True) (fun _ _ => False) (RowsAlong.ControlAlong g)
      (execRow R (c.rowAt pt act) m.store []) (execRow R u m.asSource.store []) := by
  have row : c.rowAt pt act = sourceRowOf c.base.params c.base.source posInfo pt act := by
    simp [SiteCode.rowAt, site, caller, ordinary ord]
  rw [row]
  have seen : NamedAs (viewNames m.running) (fun _ => True) m.store m.asSource.store :=
    Store.named (viewNames_injective _) live fun _ _ _ => trivial
  exact ⟨⟨viewNames_rootMap _, viewNames_injective _, fun _ => trivial, plain, seen,
    RowsAlong.sourceRow_along fixed rd (viewNames_rootMap _) pt⟩,
    RowsAlong.callee_run (viewNames_rootMap _) (viewNames_injective _) fixed rd _ _ pt plain [] seen⟩

#print axioms RowsAlong.bodyReader_follows
#print axioms member
#print axioms callee

end Kernel.MemberSelections
