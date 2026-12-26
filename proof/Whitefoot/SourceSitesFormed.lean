import Whitefoot.ContextParts
import Whitefoot.SourceSites

/-!
# Each derived site is one the launch makes entries of

The sites `sitesOf` derives from a source are runs of two statements or more,
each with an entry (`siteMember`) and the last with a normal successor, or counted loops with a body to enter
(`sitesFormed_of_sitesOf`): the judgment permits no site with a member that
has no view, and a statement that moves a part out of a binding has none.
-/

namespace Kernel

private theorem foldl_keeps {A B : Type} {K : B → Prop} {f : B → A → B} (step : ∀ b a, K b → K (f b a)) :
    ∀ (l : List A) (b : B), K b → K (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_keeps step l (f b a) (step b a h)

/-- What each derived site is: permitted, and a run of two statements or more
whose last has a normal successor, or a counted loop of its function with a body
to enter. -/
def SourceSite.Derived (prm : RowParams) (src : Source) (s : SourceSite) : Prop :=
  sitePermitted prm src s = true ∧
    ((s.form = .run ∧ 2 ≤ s.count ∧
        ∀ f, src.fn? s.fn = some f → (s.positions.getLast?.bind (followingWith f.body)).isSome = true) ∨
      s.form ≠ .run ∧ ∃ f, src.fn? f.name = some f ∧ s.fn = f.name ∧ ∃ pi, posInfo f s.first = some pi ∧
        pi.stmt.prod = "for_stmt" ∧ (enterWith f.body s.first 0).isSome = true)

/-- The last statement of a derived run has a normal successor. -/
private theorem runLength_goes_on (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (b : SPos) (i len : Nat) :
    runLength prm src f outer b i len = 1 ∨
      (following f.body (b ++ [i + (runLength prm src f outer b i len - 1)])).isSome = true := by
  unfold runLength
  refine foldl_keeps (K := fun k => k = 1 ∨ (following f.body (b ++ [i + (k - 1)])).isSome = true) ?_ _ _ (.inl rfl)
  intro best count h
  dsimp only
  split
  · rename_i longer
    simp only [Bool.and_eq_true, beq_iff_eq] at longer
    obtain ⟨⟨⟨count, _⟩, goes⟩, _⟩ := longer
    refine .inr ?_
    rw [← count, Nat.add_sub_cancel]
    exact goes
  · exact h

/-- The last position of a run of `n + 1` statements from index `i`. -/
private theorem positions_last (fn : String) (b : SPos) (i n : Nat) (outer : List SoloMember) :
    ({ fn, first := b ++ [i], count := n + 1, outer } : SourceSite).positions.getLast? = some (b ++ [i + n]) := by
  simp only [SourceSite.positions, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.getLast?_concat, List.dropLast_concat, Option.getD_some]

private theorem runLength_permitted (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (b : SPos) (i len : Nat) :
    runLength prm src f outer b i len = 1 ∨
      sitePermitted prm src { fn := f.name, first := b ++ [i], count := runLength prm src f outer b i len, outer } =
        true := by
  unfold runLength
  refine foldl_keeps (K := fun k => k = 1 ∨
    sitePermitted prm src { fn := f.name, first := b ++ [i], count := k, outer } = true) ?_ _ _ (.inl rfl)
  intro best count h
  dsimp only
  split
  · rename_i longer
    simp only [Bool.and_eq_true] at longer
    exact .inr longer.2
  · exact h

private theorem blockSites_derived (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (b : SPos) (len : Nat) (found : src.fn? f.name = some f) :
    ∀ (fuel i : Nat), ∀ s ∈ blockSites prm src f outer b len fuel i, s.Derived prm src
  | 0, _, s, h => by simp [blockSites] at h
  | fuel + 1, i, s, h => by
    simp only [blockSites] at h
    split at h
    · simp at h
    · split at h
      · rename_i two
        rcases List.mem_cons.mp h with rfl | h
        · refine ⟨?_, .inl ⟨rfl, two, fun g same => ?_⟩⟩
          rotate_left
          · have same : src.fn? f.name = some g := same
            rw [found] at same
            cases same
            have goes := (runLength_goes_on prm src f outer b i len).resolve_left (by omega)
            obtain ⟨n, length⟩ : ∃ n, runLength prm src f outer b i len = n + 1 :=
              ⟨runLength prm src f outer b i len - 1, by omega⟩
            rw [length, Nat.add_sub_cancel] at goes
            rw [length, positions_last, Option.bind_some]
            simpa only [following, Option.isSome_map] using goes
          rcases runLength_permitted prm src f outer b i len with one | ok
          · rw [one] at two
            exact absurd two (by decide)
          · exact ok
        · exact blockSites_derived prm src f outer b len found fuel _ s h
      · exact blockSites_derived prm src f outer b len found fuel _ s h

private theorem loopSite_derived {prm : RowParams} {src : Source} {f : SourceFn} (found : src.fn? f.name = some f)
    (outer : List SoloMember) (q : SPos) : ∀ s ∈ loopSite prm src f outer q, s.Derived prm src := by
  intro s h
  unfold loopSite at h
  split at h
  · rename_i pi info
    dsimp only at h
    split at h
    · rename_i holds
      simp only [Bool.and_eq_true, beq_iff_eq] at holds
      obtain rfl := List.mem_singleton.mp h
      refine ⟨holds.2, .inr ⟨?_, f, found, rfl, pi, info, holds.1.1.1, holds.1.1.2⟩⟩
      show loopForm pi.stmt ≠ .run
      unfold loopForm
      split <;> intro e <;> cases e
    · simp at h
  · simp at h

private theorem sitesIn_derived {prm : RowParams} {src : Source} {f : SourceFn} (found : src.fn? f.name = some f) :
    ∀ (fuel : Nat) (outer : List SoloMember) (b : SPos), ∀ s ∈ sitesIn prm src f fuel outer b, s.Derived prm src
  | 0, _, _, s, h => by simp [sitesIn] at h
  | fuel + 1, outer, b, s, h => by
    unfold sitesIn at h
    split at h
    · simp at h
    · dsimp only at h
      rcases List.mem_append.mp h with h | h
      · exact blockSites_derived _ _ _ _ _ _ found _ _ s h
      · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h | h
        · exact loopSite_derived found _ _ s h
        · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
          exact sitesIn_derived found fuel _ _ s h

/-- What a derived site is (`SourceSite.Derived`). -/
theorem sitesOf_derived {prm : RowParams} {src : Source} {s : SourceSite} (h : s ∈ sitesOf prm src) :
    s.Derived prm src := by
  unfold sitesOf at h
  obtain ⟨f, mem, h⟩ := List.mem_flatMap.mp h
  obtain ⟨g, _, found⟩ := List.mem_filterMap.mp mem
  have name : f.name = g.name := by
    have same := List.find?_some (p := fun x : SourceFn => x.name == g.name) found
    simpa using same
  exact sitesIn_derived (by rw [name]; exact found) _ _ _ s h

/-- A list's successful map has a result for each entry, and no more. -/
theorem mapM_some_each {A B : Type} {f : A → Option B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = some ys →
      ys.length = l.length ∧ ∀ x ∈ l, ∃ y ∈ ys, f x = some y
  | [], ys, h => by
    rw [List.mapM_nil] at h
    have h : some [] = some ys := h
    cases h
    exact ⟨rfl, by simp⟩
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases first : f a with
    | none =>
      rw [first] at h
      have h : none = some ys := h
      cases h
    | some y =>
      cases more : l.mapM f with
      | none =>
        rw [first, more] at h
        have h : none = some ys := h
        cases h
      | some zs =>
        rw [first, more] at h
        have h : some (y :: zs) = some ys := h
        cases h
        obtain ⟨len, each⟩ := mapM_some_each more
        refine ⟨by rw [List.length_cons, List.length_cons, len], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, List.mem_cons_self, first⟩
        · obtain ⟨z, hz, e⟩ := each x hx
          exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- Each result of a list's successful map comes from one of its entries. -/
theorem mapM_some_of {A B : Type} {f : A → Option B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h, y, hy => by
    rw [List.mapM_nil] at h
    have h : some [] = some ys := h
    cases h
    cases hy
  | a :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases first : f a with
    | none =>
      rw [first] at h
      have h : none = some ys := h
      cases h
    | some z =>
      cases more : l.mapM f with
      | none =>
        rw [first, more] at h
        have h : none = some ys := h
        cases h
      | some zs =>
        rw [first, more] at h
        have h : some (z :: zs) = some ys := h
        cases h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, first⟩
        · obtain ⟨x, hx, e⟩ := mapM_some_of more y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- A statement that has a view is one the launch makes an entry of. -/
private theorem member_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {first p : SPos}
    {outer : List SoloMember} {m : Member SitePlace × Bool} {cells : List String}
    (h : memberOf prm src f outer (.statement first p) cells = some m) (inside : Option MemberAt)
    (caller : ActId) (refs : List (String × Held)) : ∃ e, siteMember prm src s f inside caller refs p = .ok e := by
  unfold memberOf at h
  dsimp only at h
  cases info : posInfo f p with
  | none =>
    rw [info] at h
    cases h
  | some pi =>
    rw [info] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i whole
      have whole : partMove? pi.scope pi.stmt = none := by
        cases part : partMove? pi.scope pi.stmt with
        | none => rfl
        | some _ =>
          rw [part] at whole
          exact absurd (Bool.true_or _) whole
      simp only [siteMember, info, whole]
      split <;> exact ⟨_, rfl⟩

/-- Each site a source's code derives is one the launch makes entries of. -/
theorem sitesFormed_of_sitesOf (base : SourceCodeK) : SitesFormed (siteCodeOf base) := by
  intro s hs
  obtain ⟨ok, form⟩ := sitesOf_derived (show s ∈ sitesOf base.params base.source from hs)
  rcases form with ⟨form, two, goes⟩ | ⟨form, f, found, name, pi, info, kind, body⟩
  · unfold sitePermitted SourceSite.members membersOf at ok
    cases fn : base.source.fn? s.fn with
    | none =>
      rw [fn] at ok
      cases ok
    | some f =>
      rw [fn] at ok
      dsimp only at ok
      cases views : s.solo.mapM (fun m => memberOf base.params base.source f s.outer m
          ((cellsOf base.params base.source f s.outer s.serves s.solo).map (·.root))) with
      | none =>
        rw [views] at ok
        cases ok
      | some ms =>
        refine ⟨f, fn, ?_⟩
        simp only [form]
        refine ⟨two, fun inside act refs p hp => ?_, goes f fn⟩
        obtain ⟨m, _, view⟩ := (mapM_some_each views).2 (.statement s.first p) (by
          unfold SourceSite.solo
          rw [form]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact member_entry view inside act refs
  · refine ⟨f, by rw [name]; exact found, ?_⟩
    cases kind' : s.form with
    | run => exact absurd kind' form
    | loop => exact ⟨pi, info, kind, body⟩
    | certified => exact ⟨pi, info, kind, body⟩

end Kernel
