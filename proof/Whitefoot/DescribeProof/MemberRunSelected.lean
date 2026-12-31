module

public import Whitefoot.DescribeProof.MemberInputNames
public import Whitefoot.DescribeProof.MemberRecorded
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# Where a run's predecessor obtains a selected binding

Use the state at the first statement for a direct binding. A place
obtained from an arrival record instead retains its earlier store.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ViewedArrivals

theorem selectedBinding {R : Reader} {src : SourceProgram} {site : SourceSite} {fn : SourceFn}
    {g : Frame SourcePt} {s : StrandId} {m : Machine SourcePt} {prior : ReadOrigins.History}
    {a : ActId} {n : String} {names : Root → Root}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (at_ : (R.code src).siteAt g.point = some site) (form : site.form = .run)
    (body : (R.source src).fn? site.fn = some fn)
    (read : R.ReadsRoot src m prior s (g.asStatement names) (.binding a n)) :
    let base := reaching g.point.inside g.act
    (a = base ∧ RootTypes.Named (R.params src) (R.source src) fn site.first 0 n) ∨
      ∃ p, ReadOrigins.Captured (m :: prior) base p ∧ p.root = .binding a n := by
  have viewed : (R.code src).siteAt (g.asStatement names).point = some site :=
    (siteAt_viewed (c := R.code src) names g.point).trans at_
  obtain ⟨eq, pos, _, phase, call⟩ := RunLaunches.site_point viewed form
  have act : (g.asStatement names).readAct = reaching g.point.inside g.act := by
    rw [frame_reads]
    change g.point.callAct?.getD (reaching g.point.inside g.act) = _
    rw [(RunLaunches.site_point at_ form).2.2.2.2]
    rfl
  obtain ⟨st, state, ⟨key, ver⟩, mem, p, place, root⟩ := read
  rcases ReadOrigins.placeAt place with direct | past
  · subst p
    rw [act] at root
    change Root.binding (reaching g.point.inside g.act) key = .binding a n at root
    obtain ⟨actEq, keyEq⟩ := Root.binding.inj root
    subst a
    subst n
    refine .inl ⟨rfl, ?_⟩
    have name : fn.name = site.fn := by simpa using List.find?_some body
    let pt : SourcePt := { fn := site.fn, pos := site.first }
    have point : SPt.of (g.asStatement names).point = SPt.of pt := by
      rw [SPt.of_plain (pt := pt) rfl]
      simp [SPt.of, eq, pos, phase, call, pt]
    rw [point] at state
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (Option.isSome_iff_ne_none.mpr (StateProof.lookup_ne_none _ mem))
    exact (RootTypes.roots_named R src accepts reads laws (List.mem_of_find?_eq_some body)).1
      pt name.symm rfl st state key v hv
  · rw [act] at past
    exact .inr ⟨p, past, root⟩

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
#print axioms selectedBinding

end Kernel.DescribeProof.MemberStacks
