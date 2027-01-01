import Whitefoot.PremiseFormsProof
import Whitefoot.SourceCopies
import Whitefoot.RowReasons.Defs
import Fixtures.SiteViews

/-!
# The conditions chapter 12's proofs put on a reader, on instances

The parts proved of a source's code take conditions on what a reader gives
of it (#762). `SitesFormed` is proved of the sites the model derives
(`sitesFormed_of_sitesOf`) and refused in `SiteViews.lean`. Each of the other
three has here an instance that meets it, on the first overlap case, and one
that does not: the texts of the reader's parameters (`ReaderTexts`), the
source's names and the releases (`ReaderNames`), and the views of the sites
(`ViewsHaveTheirMembers`).
-/

namespace Probe.ReaderConditions

open Kernel Probe.SiteViews

/-! ## The texts -/

/-- Each reason the operation table gives, at any spelling and operands, has
an owner, which is not chapter 12. -/
theorem table_texts {row : String} {targs : List String} {vs : List Owned} {why : String}
    (h : tableOperation row targs vs = .error why) :
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts := by
  unfold tableOperation at h
  split at h
  · split at h
    · cases h
      exact other_of_around (b := "a type argument of ") (a := " that is no numeric type")
        (by decide +kernel) (by decide +kernel) (matches_around _ row _)
    · split at h
      · cases h
      · cases h
        exact other_of_around (b := "the domain of ") (a := "'s row does not hold at its operands")
          (by decide +kernel) (by decide +kernel) (matches_around _ row _)
      · cases h
        exact other_of_around (b := "no row of ") (a := " takes these operands")
          (by decide +kernel) (by decide +kernel) (matches_around _ row _)
  · cases h
    have same := matches_around "" row " is called through its record"
    rw [String.empty_append] at same
    exact other_of_around (by decide +kernel) (by decide +kernel) same
  · cases h
    have same := matches_around "" row " names no row of the operation table"
    rw [String.empty_append] at same
    exact other_of_around (by decide +kernel) (by decide +kernel) same

/-- A callee with a listed reason where it resolves to nothing. -/
def listed : Callee → Callee
  | .unresolved _ => .unresolved "a call with no callee"
  | .function n => .function n
  | .operation r => .operation r
  | .construction t fs => .construction t fs
  | .exchange => .exchange
  | .object op => .object op
  | .external name => .external name

theorem listed_text {c : Callee} {why : String} (h : listed c = .unresolved why) : why = "a call with no callee" := by
  cases c <;> simp only [listed, Callee.unresolved.injEq, reduceCtorEq] at h
  exact h.symm

/-- The first overlap case's parameters, the operation table unchanged, with
name resolution and the forwarding outcome giving listed reasons. -/
def listedParams : RowParams := { overlapCaseParams with
  callee := fun src path => listed (overlapCaseParams.callee src path)
  outcome := fun _ _ => .error "a propagation with no expression" }

theorem listed_texts (src : Source) : ReaderTexts listedParams src where
  operation := by
    intro row targs vs why h
    simp only [listedParams, overlapCaseParams, firstCaseParams] at h
    split at h
    · cases h
    · exact table_texts h
  callee := by
    intro path why h
    rw [listed_text (c := overlapCaseParams.callee src path) h]
    decide +kernel
  outcome := by
    intro v why h
    cases h
    decide +kernel
  supplied := by
    intro caller at_ t entry given
    have given : (none : Option CallTarget) = some t := given
    cases given
  host := by
    intro caller n t fn writes ends _ given
    have given : instanceAt listedParams caller n = some t := given
    unfold instanceAt at given
    obtain ⟨_, _, given⟩ := Option.bind_eq_some_iff.mp given
    have given : (none : Option CallTarget) = some t := given
    cases given

/-- A host function that waits and takes no reference. -/
def startedHost : CallTarget :=
  { name := "f", params := [], waits := true, copy := true, kind := .host "f" [] false }

/-- A host function that waits and takes no reference is one WAIT-3 lets a
call start, so no reader gives one. -/
theorem started_host (src : Source) (caller : String) (n c : Tree) (t : Tok) (written : StartWritten src caller n)
    (found : n.kids.find? (·.prod == "callee") = some c) (first : c.tokens.head? = some t) : ¬ ReaderTexts
    { listedParams with
      target := fun _ _ => some startedHost }
    src := fun h => h.host caller n startedHost "f" [] false written
      (by simp only [instanceAt, found, Option.bind_some, first]) rfl rfl
      (by simp only [judgedReferences, formalCallee, found, Option.bind_some, first]; rfl)

/-- The case's own parameters give a reason that is not listed. -/
theorem unlisted_texts (src : Source) : ¬ ReaderTexts overlapCaseParams src := fun h =>
  (h.outcome .unit "the first case propagates nothing" rfl).1 (by decide +kernel)

/-! ## The names and the releases -/

/-- `FnNames` decided. -/
def namesPlain (f : SourceFn) : Bool :=
  (f.params ++ (f.body.flatMap Tree.tokens).map (·.text)).all fun x =>
    ((copyPrefix :: temporaryStarts).all fun w => !w.toList.isPrefixOf x.toList) && !namesOpened x

theorem fnNames_of {f : SourceFn} (h : namesPlain f = true) : FnNames f := by
  have plain : ∀ x ∈ f.params ++ (f.body.flatMap Tree.tokens).map (·.text), OpenName x := by
    intro x hx
    obtain ⟨starts, bound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)
    refine openName_of (fun w mem p => ?_) (by simpa using bound)
    have free : (!w.toList.isPrefixOf x.toList) = true := List.all_eq_true.mp starts w mem
    rw [List.isPrefixOf_iff_prefix.mpr p] at free
    cases free
  exact
    { params := fun p hp => plain p (List.mem_append_left _ hp)
      body := fun s hs t ht => plain t.text
        (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_flatMap.mpr ⟨s, hs, ht⟩, rfl⟩)) }

theorem case_names : ReaderNames overlapCaseParams overlapCaseSource where
  source := by
    intro f hf
    have all : overlapCaseSource.fns.all namesPlain = true := by decide +kernel
    exact fnNames_of (List.all_eq_true.mp all f hf)
  target := by
    intro caller at_ t given
    have given : (none : Option CallTarget) = some t := given
    cases given
  release := by
    intro pt act gone _ e he
    have he : e ∈ ([] : List (Place × (Owned → List ObjId))) := he
    cases he
  remaining := by
    intro pt act gone rest _ left
    have left : (none : Option (List (Place × (Owned → List ObjId)))) = some rest := left
    cases left

/-- A source with a function whose parameter has a copy's name. -/
def copyNamed : Source :=
  { overlapCaseSource with fns := [{ name := "f", params := [copyPrefix], results := [], body := [] }] }

theorem copy_names : ¬ ReaderNames overlapCaseParams copyNamed := fun h =>
  ((h.source _ (List.mem_singleton.mpr rfl)).params copyPrefix (List.mem_singleton.mpr rfl)).apart copyPrefix
    List.mem_cons_self (List.prefix_refl _)

/-- A source with a function whose parameter has the name of the temporary an
assignment's row keeps the value it displaces in. -/
def temporaryNamed : Source :=
  { overlapCaseSource with fns := [{ name := "f", params := [displacedName], results := [], body := [] }] }

theorem temporary_names : ¬ ReaderNames overlapCaseParams temporaryNamed := fun h =>
  displaced_reserved ((h.source _ (List.mem_singleton.mpr rfl)).params displacedName (List.mem_singleton.mpr rfl))

/-- A source with a function whose parameter has the name the symbolic code
gives the state of a statement's binding. -/
def openedNamed : Source :=
  { overlapCaseSource with fns := [{ name := "f", params := ["x@[0]^"], results := [], body := [] }] }

#guard "x@[0]^" == referentName (binderName "x" [0])

theorem opened_names : ¬ ReaderNames overlapCaseParams openedNamed := fun h =>
  absurd ((h.source _ (List.mem_singleton.mpr rfl)).params "x@[0]^" (List.mem_singleton.mpr rfl)).bound
    (by decide +kernel)

/-! ## The views -/

/-- Members none of whose accesses touches an accumulated cell accumulate
none. -/
theorem acc_none {Q : Type} (J : Judges Q) (serves : Serves) (i : Nat) {uses : List Use}
    (h : ∀ u ∈ uses, u.cell? = none) : J.cellAcc serves uses i = none := by
  apply cellAcc_none
  intro u hu
  simp [h u hu]

theorem run_acc_none {Q : Type} (J : Judges Q) {ms : List (Member Q)}
    (h : ∀ m ∈ ms, ∀ a ∈ m.accesses, a.use.cell? = none) (i : Nat) : (SiteView.run ms).acc J i = none := by
  refine acc_none J .statements i (uses := ms.flatMap fun m => m.accesses.map (·.use)) fun u hu => ?_
  obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  exact h m hm a ha

/-- The first overlap case's site. -/
theorem case_site {s : SourceSite} {pt : SourcePt} (h : overlapCaseCode.siteAt pt = some s) :
    s = { fn := "main", first := [2], count := 2 } :=
  List.mem_singleton.mp (show s ∈ overlapCaseSites from List.mem_of_find?_eq_some h)

theorem case_views : ViewsHaveTheirMembers overlapCaseCode overlapCaseCode.judges (pointViews overlapCaseCode) := by
  intro pt s here
  obtain rfl := case_site here
  have view : pointViews overlapCaseCode pt = .run
      (((SourceSite.members overlapCaseCode.base.params overlapCaseCode.base.source
        { fn := "main", first := [2], count := 2 }).getD []).map (·.1)) := by
    simp only [pointViews, here, SourceSite.view, Option.getD_some]
  have none : SourceSite.cells overlapCaseCode.base.params overlapCaseCode.base.source
      { fn := "main", first := [2], count := 2 } = [] :=
    List.eq_nil_of_length_eq_zero (by decide +kernel)
  dsimp only
  rw [none]
  refine ⟨⟨_, view, by decide +kernel⟩, fun i => ?_, fun i x h => by simp at h⟩
  rw [view, run_acc_none _ (by decide +kernel) i]
  simp

/-- The same views, each without its first member. -/
def shortViews (pt : SourcePt) : SiteView SitePlace :=
  match pointViews overlapCaseCode pt with
  | .run ms => .run ms.tail
  | view => view

/-- How many members a run's view has. -/
def runCount : SiteView SitePlace → Nat
  | .run ms => ms.length
  | _ => 0

theorem short_views : ¬ ViewsHaveTheirMembers overlapCaseCode overlapCaseCode.judges shortViews := by
  intro h
  let pt : SourcePt := { fn := "main", pos := [2], phase := 0 }
  have there : (overlapCaseCode.siteAt pt).isSome = true := by decide +kernel
  obtain ⟨s, here⟩ := Option.isSome_iff_exists.mp there
  obtain rfl := case_site here
  obtain ⟨⟨ms, view, length⟩, _⟩ := h pt _ here
  have one : runCount (shortViews pt) = 1 := by decide +kernel
  rw [view] at one
  have one : ms.length = 1 := one
  have two : ms.length = 2 := length
  omega

end Probe.ReaderConditions
