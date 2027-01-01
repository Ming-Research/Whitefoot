module

public import Whitefoot.DescribeProof.MemberInputNames
public import Whitefoot.DescribeProof.MemberRecorded
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# A binding a run's first statement reads at its own place

The machine before a launch step says whether the binding's slot is in the
scope the launch compares names by (`InScope`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

/-- An empty source slot needs no argument. For a populated slot it
suffices to check the syntax of a possible rebind and the destinations
in the old value. Recover the actual argument from the preparation. -/
theorem InScope.binding {b : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {s : StrandId} {site : SourceSite} {fn : SourceFn}
    {p : SPos} {pi : PosInfo} {n : String} {σ : StateSetting}
    {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (reads : StateReading b.code.base.source b.code.base.params sp bound)
    (names : ReaderNames b.code.base.params b.code.base.source)
    (caller : (Code.entryStart (P := SourcePt) b).CallerPlain)
    (rows : RowsStayLocalIn b env m) (reach : Reaches b env (Machine.start b) m)
    (record : m.SettledIn (Recorded b.code)) (copies : Copies.All m)
    (ready : Ready m s g) (at_ : b.code.siteAt g.point = some site) (form : site.form = .run)
    (body : b.code.base.source.fn? site.fn = some fn) (yes : site.ready fn g.point = true)
    (root : n ∈ bindingRoots fn)
    (present : ∀ v, m.store.root? (.binding (homeIn g.point.inside g.act n) n) = some v →
      n ∈ namesOutside fn p pi.here ∧
      (n ∈ boundRefs fn p pi.here → n ∈ usedRefs fn site.positions ∧ v.targets.isSome = true) ∧
      ∀ d name, .binding d name ∈ v.rootsNamed →
        (d = reaching g.point.inside g.act ∨ d = homeIn g.point.inside g.act name) →
        isReference fn ((fnPositions fn).length + 1) name = false ∧ name ∈ namesOutside fn p pi.here) :
    InScope m g fn p pi (reaching g.point.inside g.act) n := by
  cases get : m.store.root? (.binding (homeIn g.point.inside g.act n) n) with
  | none => exact InScope.unbound reads (List.mem_of_find?_eq_some body) root get
  | some v =>
    obtain ⟨outside, rebound, targets⟩ := present v get
    refine .inl ⟨rfl, ?_, ?_⟩
    · by_cases binds : n ∈ boundRefs fn p pi.here
      · obtain ⟨used, ref⟩ := rebound binds
        have mem := preparedRef names caller rows reach record copies ready at_ form body yes used get ref
        exact .inl (List.mem_map.mpr ⟨(n, v), mem, rfl⟩)
      · exact .inr (.inl ⟨outside, binds⟩)
    · intro h found
      cases get.symm.trans found
      exact targets

#print axioms InScope.binding

end Kernel.DescribeProof.MemberStacks
