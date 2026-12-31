module

public import Whitefoot.SiteLaunches
public import Whitefoot.PremiseWalk
public import Whitefoot.SiblingStatements
public import Whitefoot.CallProof.Answers

/-! # The frame at a launch [PAR-1, EFF-5]

The host can end an execution with the strand still at a site. Membership
gives the reference invariant even then. Only comparing actual members
requires the launching frame to be running. -/

@[expose] public section


namespace Kernel

/-- Answers of a node are read in the activation its frame reads. The frame
of a launch is no member, so that is its own. -/
theorem launchesJudgedTruly {T K C P Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    [Code C P] [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {m : Machine P}
    {J : Judges Q} {R : RunReading P Q T} (answers : AnswersHoldAt c env r m)
    (own : ∀ s st g members cells next, RunningFrame c env m s st g → AtSite c m st g members cells next →
      g.readAct = g.act) :
    LaunchesJudgedTrulyAt c env prog r J R m := by
  intro s st g members cells next fn i f b l l' run site _ node _ sep
  exact ⟨((r.states fn i).withRow f.boundary).pr,
    fun q yes => ⟨yes, fun no => by
      rw [← own s st g members cells next run site]
      exact answers s st g fn i q run node.site (CallProof.own_answer no yes)⟩, sep⟩

namespace LaunchFrame

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {f : Frame SourcePt}

theorem running {history : Machine SourcePt → Ledger} (launch : LaunchingAt c env m f) {k : Nat} {p : SitePlace} {v : Valuation}
    (value : SiteValue c env m f k p v history) : ∃ st, RunningFrame c env m st.id st f := by
  obtain ⟨_, _, _, _, _, start, _⟩ := value.2
  obtain ⟨_, _, _, step⟩ := start.launch
  obtain ⟨st, _, _, _, lookup, pending, mode, top, _⟩ := launch.site
  exact ⟨st, launch.reached, ended_of_stepBy step, lookup, pending, mode, top⟩

abbrev rename (f : Frame SourcePt) := swapOwner f.act (homeIn f.point.inside f.act)

theorem inverse (f : Frame SourcePt) (r : Root) : rename f (rename f r) = r :=
  swapOwner_twice _ _ _

theorem twice (f : Frame SourcePt) (p : Place) : (p.renamed (rename f)).renamed (rename f) = p := by
  simp [Place.renamed, inverse]

theorem injective (f : Frame SourcePt) : Function.Injective (Place.renamed (rename f)) :=
  Function.LeftInverse.injective (twice f)

private theorem distinct (f : Frame SourcePt) (es : List Place) (h : distinctPlaces es = true) :
    distinctPlaces (es.map (Place.renamed (rename f))) = true := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    simp only [distinctPlaces, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨Bool.eq_false_iff.mpr ?_, ih h.2⟩
    intro yes
    obtain ⟨x, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    exact Bool.eq_false_iff.mp h.1 (List.contains_iff_mem.mpr (injective f eq ▸ mem))

private theorem ranges (h : rangesWellFormed m.store = true) :
    rangesWellFormed (launchStore m f) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨⟨r, a⟩, mem, rfl⟩ := List.mem_map.mp ht
  have ok := List.all_eq_true.mp h _ mem
  cases a with
  | owned | ref => rfl
  | range b es ks =>
    obtain ⟨slots, diff⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, distinct f es diff⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact beq_iff_eq.mpr (congrArg (Place.renamed (rename f)) (beq_iff_eq.mp (List.all_eq_true.mp slots x hx)))

/-- For a member's borrowed names, the caller's storage lies outside the
bindings named by the member. The test is on original owners, including
selectors and the base of an empty range. -/
def Owners (m : Machine SourcePt) (f : Frame SourcePt) : Prop :=
  ∀ w, f.point.inside = some w → ∀ n h,
    (Root.binding (homeIn (some w) f.act n) n, h) ∈ m.store.roots → isEntryName n = true →
    ∀ p ∈ (h.targets.getD [] ++ h.support.places), ∀ a x,
      p.root = .binding a x → a ≠ homeIn (some w) f.act x

private theorem borrowed (own : Owners m f) {w : MemberAt} (inside : f.point.inside = some w) :
    passedRefsOutside (launchStore m f) f.act = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨⟨r, h⟩, mem, eq⟩ := List.mem_map.mp ht
  change (rename f r, h.renamed (rename f)) = t at eq
  subst t
  cases e : rename f r with
  | binding a n =>
    simp only [passedOutside, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
    by_cases same : a = f.act
    · subst a
      by_cases entry : isEntryName n = true
      · right
        have root : r = .binding (homeIn (some w) f.act n) n := by
          rw [← inverse f r, e]
          simp [rename, swapOwner, inside]
        rw [root] at mem
        have outside : ∀ p ∈ (h.targets.getD [] ++ h.support.places),
            outsideAct f.act (p.renamed (rename f)) = true := by
          intro p hp
          simp only [outsideAct, Place.renamed, rename, inside]
          cases er : p.root with
          | binding b x =>
            have ne := own w inside n h mem entry p hp b x er
            by_cases eq : b = f.act
            · subst b
              simp [swapOwner, Ne.symm ne]
            · simp [swapOwner, eq, ne]
          | _ => rfl
        have all : ((h.targets.getD [] ++ h.support.places).all fun p =>
            outsideAct f.act (p.renamed (rename f))) = true := List.all_eq_true.mpr outside
        cases h with
        | owned => rfl
        | ref | range => simpa [Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places,
            Held.renamed, List.all_map, Function.comp_def] using all
      · exact .inl (.inr (Bool.eq_false_iff.mpr entry))
    · exact .inl (.inl same)
  | _ => rfl

theorem references (launch : LaunchingAt c env m f) (frames : FramesHoldReferencesAt m)
    (own : Owners m f) : heldWellFormed (launchStore m f) f.act = true := by
  obtain ⟨st, _, _, _, lookup, _, _, ⟨rest, top⟩, _⟩ := launch.site
  have held := frames st (List.mem_of_find?_eq_some lookup) f (by simp [top])
  refine Bool.and_eq_true_iff.mpr ⟨?_, ranges (Bool.and_eq_true_iff.mp held).2⟩
  cases inside : f.point.inside with
  | some w => exact borrowed own inside
  | none =>
    have idRoot (r : Root) : rename f r = r := by
      cases r <;> simp [rename, swapOwner, homeIn, inside] <;> split <;> simp_all
    have idPlace : Place.renamed (rename f) = id := by funext p; simp [Place.renamed, idRoot]
    have idHeld (h : Held) : h.renamed (rename f) = h := by
      cases h <;> simp [Held.renamed, idPlace]
    have eq : launchStore m f = m.store := by
      change m.store.renamed (rename f) = _
      simp [Store.renamed, idRoot, idHeld]
    rw [eq]
    exact (Bool.and_eq_true_iff.mp held).1

end LaunchFrame
end Kernel
