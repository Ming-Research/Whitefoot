module

public import Whitefoot.ContextParts
public import Whitefoot.SiteSelection
public import Whitefoot.SourceStarts

/-!
# Each derived site is one the launch makes entries of

The sites `sitesOf` derives from a source are runs of two statements or more,
each with an entry (`siteMember`) and the last with a normal successor, or
counted loops with a body to enter (`sitesFormed_of_sitesOf`): the judgment
permits no site with a member that has no view, and a statement that moves a
part out of a binding has none. A run is extended only by a statement the one
before leads to directly (`SourceSite.direct`). No site has a member that
waits, so no statement of a member starts a context.
-/

@[expose] public section


namespace Kernel

/-! ## The recipient of a run member's output -/

private theorem lookup_outer {inside : Option MemberAt} {act : ActId} {r : String} {xs : List String}
    (mem : r ∈ xs) : (outerNames inside act xs).lookup r = some (homeIn inside act r) := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    by_cases eq : r = x
    · subst x
      simp [outerNames, homeIn]
    · have miss : (r == x) = false := by simp [eq]
      simpa only [outerNames, List.map_cons, List.lookup, miss] using ih ((List.mem_cons.mp mem).resolve_left eq)

/-- An output has its own slot while the member runs and the starter's
slot on return. For a nested assignment that starter may itself keep r. -/
theorem runMember_output {fn : String} {f : SourceFn} {inside : Option MemberAt} {act : ActId}
    {p : SPos} {pi : PosInfo} {refs : List String} {r : String} (own : ActId)
    (out : r ∈ (runMember fn f inside act p pi refs).bound) :
    (runMember fn f inside act p pi refs).home own r = own ∧
    (runMember fn f inside act p pi refs).owner own r = homeIn inside act r := by
  have member : r ∈ boundRefs f p pi.here := out
  have scope : r ∈ pi.here :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).1
  constructor
  · have kept : (runMember fn f inside act p pi refs).keeps r = true := by
      simp [MemberAt.keeps, out]
    simp [MemberAt.home, kept]
  · change ((outerNames inside act pi.here).lookup r).getD own = _
    rw [lookup_outer scope]
    rfl

/-- No other member can produce or name this result, including in an
operand or nested statement. All names have already been resolved. -/
theorem SourceSite.other_member {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    (checked : s.keepsHandBacks prm src f = true) {m n : SoloMember} (hm : m ∈ s.solo) (hn : n ∈ s.solo)
    (ne : n ≠ m) {r : String} (out : r ∈ (MemberCtx.of prm src f s.outer m [] s.inner).outputs) :
    r ∉ (MemberCtx.of prm src f s.outer n [] s.inner).outputs ∧ r ∉ namedBases f (n.statementNodes f) := by
  let ctx := fun a => MemberCtx.of prm src f s.outer a [] s.inner
  have ok := List.all_eq_true.mp checked (ctx m) (List.mem_map_of_mem (f := ctx) hm)
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r out
  have others := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).1).2
  have other := List.all_eq_true.mp others (ctx n) (List.mem_map_of_mem (f := ctx) hn)
  change (n == m || (!(ctx n).outputs.contains r && !(namedBases f (n.statementNodes f)).contains r)) = true at other
  simpa [ne, ctx] using other

/-- A launch in a member reads only names occurring in that member.
Together with `other_member`, this excludes a stale copy even when its
first use would have been to supply an inner member's input. -/
theorem usedRefs_under {f : SourceFn} {m : SoloMember} {ps : List SPos} {r : String}
    (inside : ∀ q ∈ ps, m.region <+: q) (used : r ∈ usedRefs f ps) :
    r ∈ namedBases f (m.statementNodes f) := by
  cases ps with
  | nil => cases used
  | cons p ps =>
    have names := List.mem_eraseDups.mp (List.mem_filter.mp used).1
    obtain ⟨node, hn, found⟩ := List.mem_filterMap.mp names
    obtain ⟨q, hq, part⟩ := List.mem_flatMap.mp hn
    obtain ⟨a, ha, at_⟩ := List.mem_flatMap.mp part
    obtain ⟨pos, below⟩ := List.mem_filter.mp ha
    have pre : q <+: a := List.isPrefixOf_iff_prefix.mp below
    have mem : a ∈ m.positions f :=
      List.mem_filter.mpr ⟨pos, List.isPrefixOf_iff_prefix.mpr ((inside q hq).trans pre)⟩
    exact List.mem_filterMap.mpr ⟨node, List.mem_flatMap.mpr ⟨a, mem, at_⟩, found⟩

private theorem foldl_keeps {A B : Type} {K : B → Prop} {f : B → A → B} (step : ∀ b a, K b → K (f b a)) :
    ∀ (l : List A) (b : B), K b → K (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_keeps step l (f b a) (step b a h)

/-- What each derived site is: permitted, and a run of two statements or more
of a block, each leading to the next directly and the last with a normal
successor, or a counted loop of its function with a body to enter. -/
def SourceSite.Derived (prm : RowParams) (src : Source) (s : SourceSite) : Prop :=
  sitePermitted prm src s = true ∧
    ((s.form = .run ∧ 2 ≤ s.count ∧ s.first ≠ [] ∧ s.direct src = true ∧
        ∀ f, src.fn? s.fn = some f → (s.positions.getLast?.bind (followingWith f.body)).isSome = true) ∨
      s.form ≠ .run ∧ ∃ f, src.fn? f.name = some f ∧ s.fn = f.name ∧ ∃ pi, posInfo f s.first = some pi ∧
        pi.stmt.prod = "for_stmt" ∧ (enterWith f.body s.first 0).isSome = true)

/-- A site that another is granted inside stays a derived one where it stays
permitted: the judgment reads the other's record, and nothing else of the site
changes. -/
private theorem holding_derived {prm : RowParams} {src : Source} {g s : SourceSite} (d : g.Derived prm src)
    (kept : (!g.around s || sitePermitted prm src (g.holding prm src s)) = true) :
    (g.holding prm src s).Derived prm src := by
  unfold SourceSite.holding at kept ⊢
  split
  · rename_i around
    rw [ite_eq_left around, around, Bool.not_true, Bool.false_or] at kept
    exact ⟨kept, d.2⟩
  · exact d

/-- What the scan keeps of the sites of `f` it has granted. -/
structure Granted (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) : Prop where
  derived : ∀ s ∈ granted, s.Derived prm src
  named : ∀ s ∈ granted, s.fn = f.name
  back : handsBack prm src f granted = true

/-- Granting a derived site that fits leaves all of them derived. -/
private theorem grant_derived {prm : RowParams} {src : Source} {f : SourceFn} {granted : List SourceSite}
    {s : SourceSite} (all : Granted prm src f granted) (fit : fits (sitePermitted prm src) prm src f granted s = true)
    (d : s.Derived prm src) (name : s.fn = f.name) : Granted prm src f (grant prm src granted s) := by
  have rest := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fit).2
  refine ⟨fun g hg => ?_, fun g hg => ?_, rest.2⟩
  · unfold grant at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g₀, before, rfl⟩ := List.mem_map.mp hg
      exact holding_derived (all.derived g₀ before) (List.all_eq_true.mp rest.1 g₀ before)
    · obtain rfl := List.mem_singleton.mp hg
      exact d
  · unfold grant at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g₀, before, rfl⟩ := List.mem_map.mp hg
      have same : (g₀.holding prm src s).fn = g₀.fn := by
        unfold SourceSite.holding
        split <;> rfl
      exact same.trans (all.named g₀ before)
    · obtain rfl := List.mem_singleton.mp hg
      exact name

/-- What the scan asks of a run it extends to. -/
def Taken (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite)
    (outer : List SoloMember) (b : SPos) (i k : Nat) : Prop :=
  let s : SourceSite := { fn := f.name, first := b ++ [i], count := k, outer }
  s.direct src = true ∧ (following f.body (b ++ [i + (k - 1)])).isSome = true ∧ fits (sitePermitted prm src) prm src f granted s = true

private theorem runLength_taken (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite)
    (outer : List SoloMember) (b : SPos) (i len : Nat) :
    runLength (sitePermitted prm src) prm src f granted outer b i len = 1 ∨
      Taken prm src f granted outer b i (runLength (sitePermitted prm src) prm src f granted outer b i len) := by
  unfold runLength
  refine foldl_keeps (K := fun k => k = 1 ∨ Taken prm src f granted outer b i k) ?_ _ _ (.inl rfl)
  intro best count h
  dsimp only
  split
  · rename_i longer
    simp only [Bool.and_eq_true, beq_iff_eq] at longer
    obtain ⟨⟨⟨count, direct⟩, goes⟩, ok⟩ := longer
    refine .inr ⟨direct, ?_, ok⟩
    rw [← count, Nat.add_sub_cancel]
    exact goes
  · exact h

/-- The last position of a run of `n + 1` statements from index `i`. -/
private theorem positions_last (fn : String) (b : SPos) (i n : Nat) (outer : List SoloMember) :
    ({ fn, first := b ++ [i], count := n + 1, outer } : SourceSite).positions.getLast? = some (b ++ [i + n]) := by
  simp only [SourceSite.positions, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.getLast?_concat, List.dropLast_concat, Option.getD_some]

private theorem blockSites_derived (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (b : SPos) (len : Nat) (found : src.fn? f.name = some f) :
    ∀ (fuel : Nat) (granted : List SourceSite) (i : Nat), Granted prm src f granted →
      Granted prm src f (blockSites (sitePermitted prm src) prm src f outer b len fuel granted i)
  | 0, _, _, all => all
  | fuel + 1, granted, i, all => by
    simp only [blockSites]
    split
    · exact all
    · split
      · rename_i two
        obtain ⟨direct, goes, fit⟩ := (runLength_taken prm src f granted outer b i len).resolve_left (by omega)
        refine blockSites_derived prm src f outer b len found fuel _ _ (grant_derived all fit ?_ rfl)
        refine ⟨((Bool.and_eq_true _ _).mp fit).1, .inl ⟨rfl, two, by simp, direct, fun g same => ?_⟩⟩
        have same : src.fn? f.name = some g := same
        rw [found] at same
        cases same
        obtain ⟨n, length⟩ : ∃ n, runLength (sitePermitted prm src) prm src f granted outer b i len = n + 1 :=
          ⟨runLength (sitePermitted prm src) prm src f granted outer b i len - 1, by omega⟩
        rw [length, Nat.add_sub_cancel] at goes
        rw [length, positions_last, Option.bind_some]
        simpa only [following, Option.isSome_map] using goes
      · exact blockSites_derived prm src f outer b len found fuel _ _ all

private theorem loopSite_derived {prm : RowParams} {src : Source} {f : SourceFn} (found : src.fn? f.name = some f)
    {granted : List SourceSite} {outer : List SoloMember} {q : SPos} {s : SourceSite}
    (h : loopSite (sitePermitted prm src) prm src f granted outer q = some s) :
    fits (sitePermitted prm src) prm src f granted s = true ∧ s.Derived prm src ∧ s.fn = f.name := by
  unfold loopSite at h
  split at h
  · rename_i pi info
    dsimp only at h
    split at h
    · rename_i holds
      simp only [Bool.and_eq_true, beq_iff_eq] at holds
      cases h
      refine ⟨holds.2, ⟨((Bool.and_eq_true _ _).mp holds.2).1,
        .inr ⟨?_, f, found, rfl, pi, info, holds.1.1.1, holds.1.1.2⟩⟩, rfl⟩
      show loopForm pi.stmt ≠ .run
      unfold loopForm
      split <;> intro e <;> cases e
    · cases h
  · cases h

private theorem sitesIn_derived {prm : RowParams} {src : Source} {f : SourceFn} (found : src.fn? f.name = some f) :
    ∀ (fuel : Nat) (granted : List SourceSite) (outer : List SoloMember) (b : SPos),
      Granted prm src f granted → Granted prm src f (sitesIn (sitePermitted prm src) prm src f fuel granted outer b)
  | 0, _, _, _, all => all
  | fuel + 1, granted, outer, b, all => by
    unfold sitesIn
    split
    · exact all
    · refine foldl_keeps (K := Granted prm src f) ?_ _ _
        (blockSites_derived _ _ _ _ _ _ found _ _ _ all)
      intro granted i all
      refine foldl_keeps (K := Granted prm src f) ?_ _ _ ?_
      · intro granted k all
        exact sitesIn_derived found fuel _ _ _ all
      · generalize found_ : loopSite (sitePermitted prm src) prm src f granted _ _ = loop
        cases loop with
        | none => exact all
        | some s =>
          obtain ⟨fit, d, name⟩ := loopSite_derived found found_
          exact grant_derived all fit d name

private theorem sitesOf_granted {prm : RowParams} {src : Source} {s : SourceSite} (h : s ∈ sitesOf prm src) :
    ∃ f, src.fn? f.name = some f ∧
      let sites := sitesIn (sitePermitted prm src) prm src f ((f.body.map (·.tokens.length)).sum + 1) [] [] []
      s ∈ sites ∧ Granted prm src f sites := by
  unfold sitesOf at h
  obtain ⟨f, mem, h⟩ := List.mem_flatMap.mp h
  obtain ⟨g, _, found⟩ := List.mem_filterMap.mp mem
  have name : f.name = g.name := by
    have same := List.find?_some (p := fun x : SourceFn => x.name == g.name) found
    simpa using same
  have found : src.fn? f.name = some f := by rw [name]; exact found
  exact ⟨f, found, h, sitesIn_derived found _ [] _ _
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, rfl⟩⟩

/-- What a derived site is (`SourceSite.Derived`). -/
theorem sitesOf_derived {prm : RowParams} {src : Source} {s : SourceSite} (h : s ∈ sitesOf prm src) :
    s.Derived prm src :=
  let ⟨_, _, mem, all⟩ := sitesOf_granted h
  all.derived s mem

/-- The references that a derived site's members hand back were checked beside
all the sites of its function (`handsBack`). -/
theorem sitesOf_handsBack {prm : RowParams} {src : Source} {s : SourceSite} (h : s ∈ sitesOf prm src) :
    ∃ f sites, src.fn? s.fn = some f ∧ f.name = s.fn ∧ s ∈ sites ∧ handsBack prm src f sites = true ∧
      ∀ o ∈ sitesOf prm src, o.fn = s.fn → o ∈ sites := by
  obtain ⟨f, found, mem, all⟩ := sitesOf_granted h
  have name := all.named s mem
  refine ⟨f, _, by rw [name]; exact found, name.symm, mem, all.back, fun o ho same => ?_⟩
  obtain ⟨g, there, in_, rest⟩ := sitesOf_granted ho
  have eq : g = f := by
    rw [← rest.named o in_, same, name, found] at there
    exact (Option.some.inj there).symm
  rw [eq] at in_
  exact in_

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

/-! ## No member starts a context -/

/-- A statement that starts a context holds the marked call of its own. -/
theorem starts_own {t : Tree} (h : spawnBinding? t ≠ none ∨ spawnStatement? t ≠ none) :
    ∃ ck, Tree.node "call" ck ∈ t.stmt.own ∧ hasLeaf ck "spawn" = true := by
  rcases h with h | h
  · obtain ⟨⟨x, ck⟩, start⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨a, y, b, c, shape, _, _, marked⟩ := SourceStarts.binding_shape start
    have rhs : SourceStarts.Below 1 t.stmt (.node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]) :=
      (SourceStarts.Below.refl _).kid (by rw [shape]; simp [SourceStarts.letCall, Tree.kids]) (by simp [Tree.prod])
        (.inl (by rw [shape]; simp [SourceStarts.letCall, Tree.prod]))
    have expr : SourceStarts.Below 2 t.stmt (.node "expr" [.node "call" ck]) :=
      rhs.kid (by simp [Tree.kids]) (by simp [Tree.prod]) (.inl (by simp [Tree.prod]))
    have call : SourceStarts.Below 3 t.stmt (.node "call" ck) :=
      expr.kid (by simp [Tree.kids]) (by simp [Tree.prod]) (.inl (by simp [Tree.prod]))
    exact ⟨ck, call.own (by omega), marked⟩
  · obtain ⟨ck, start⟩ := Option.ne_none_iff_exists'.mp h
    unfold spawnStatement? at start
    dsimp only at start
    split at start
    · cases start
    · rename_i kind
      have kind : t.stmt.prod = "expr_stmt" := by simpa using kind
      split at start
      · rename_i kids
        split at start
        · rename_i marked
          cases start
          exact ⟨ck, ((SourceStarts.Below.refl t.stmt).kid (by rw [kids]; exact List.mem_cons_self)
            (by simp [Tree.prod]) (.inl (by simp [kind]))).own (by omega), marked⟩
        · cases start
      · cases start

/-- What a member's view judges holds each own node of a statement in it. -/
private theorem node_of_own {c : MemberCtx} {p : SPos} {t n : Tree} (inside : c.member.region <+: p)
    (at' : stmtAt c.f.body p = some t) (own : n ∈ t.stmt.own) : (p, n) ∈ c.nodes := by
  have at_ : p ∈ c.member.positions c.f :=
    List.mem_filter.mpr ⟨mem_bodyPositions at', List.isPrefixOf_iff_prefix.mpr inside⟩
  refine List.mem_flatMap.mpr ⟨p, at_, ?_⟩
  rw [at']
  exact List.mem_map.mpr ⟨_, own, rfl⟩

/-- No statement of a member that does not wait is atomic. -/
private theorem waits_atomless {c : MemberCtx} (quiet : c.waits = false) {p : SPos} {t : Tree}
    (inside : c.member.region <+: p) (at' : stmtAt c.f.body p = some t) : t.stmt.prod ≠ "atomic_stmt" := by
  intro atomic
  have node := node_of_own inside at' ((SourceStarts.Below.refl t.stmt).own (by omega))
  unfold MemberCtx.waits at quiet
  have this := List.any_eq_false.mp (Bool.or_eq_false_iff.mp quiet).1 _ node
  simp [atomic] at this

/-- No statement of a member that does not wait starts a context. -/
private theorem waits_startless {c : MemberCtx} (quiet : c.waits = false) {p : SPos} {t : Tree}
    (inside : c.member.region <+: p) (at' : stmtAt c.f.body p = some t) :
    spawnBinding? t = none ∧ spawnStatement? t = none := by
  have none_ : ∀ ck, Tree.node "call" ck ∈ t.stmt.own → hasLeaf ck "spawn" = true → False := by
    intro ck own marked
    have node : (p, Tree.node "call" ck) ∈ c.nodes := node_of_own inside at' own
    unfold MemberCtx.waits at quiet
    have nodes := (Bool.or_eq_false_iff.mp quiet).1
    have this := List.any_eq_false.mp nodes _ node
    simp [Tree.prod, Tree.kids, marked] at this
  constructor
  · cases found : spawnBinding? t with
    | none => rfl
    | some r =>
      obtain ⟨ck, own, marked⟩ := starts_own (t := t) (.inl (by rw [found]; simp))
      exact (none_ ck own marked).elim
  · cases found : spawnStatement? t with
    | none => rfl
    | some r =>
      obtain ⟨ck, own, marked⟩ := starts_own (t := t) (.inr (by rw [found]; simp))
      exact (none_ ck own marked).elim

/-- A member's view preserves its waiting and control checks. -/
theorem memberOf_control {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {cells : List String} {within : List InnerSite} {v : Member SitePlace × Bool}
    (h : memberOf prm src f outer m cells within = some v) :
    (MemberCtx.of prm src f outer m cells within).waits = v.1.mayWait ∧ m.leaves f = v.1.leaves := by
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)

/-- The two control checks made for every member of a permitted site. -/
theorem permitted_control {prm : RowParams} {src : Source} {s : SourceSite}
    (ok : sitePermitted prm src s = true) {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember}
    (hm : m ∈ s.solo) :
    (MemberCtx.of prm src f s.outer m
      ((cellsOf prm src f s.outer s.serves s.solo).map (·.root)) s.inner).waits = false ∧
    m.leaves f = false := by
  unfold sitePermitted SourceSite.members membersOf at ok
  rw [fn] at ok
  dsimp only at ok
  cases views : s.solo.mapM (fun m => memberOf prm src f s.outer m
      ((cellsOf prm src f s.outer s.serves s.solo).map (·.root)) s.inner) with
  | none =>
    rw [views] at ok
    cases ok
  | some ms =>
    rw [views] at ok
    obtain ⟨v, hv, view⟩ := (mapM_some_each views).2 m hm
    have quiet := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 v hv
    obtain ⟨waits, leaves⟩ := memberOf_control view
    exact ⟨waits.trans (by simpa using (Bool.and_eq_true_iff.mp quiet).1),
      leaves.trans (by simpa using (Bool.and_eq_true_iff.mp quiet).2)⟩

/-- No member of a permitted site, as its views are read, waits. -/
private theorem permitted_quiet {prm : RowParams} {src : Source} {s : SourceSite}
    (ok : sitePermitted prm src s = true) {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember}
    (hm : m ∈ s.solo) : (MemberCtx.of prm src f s.outer m
      ((cellsOf prm src f s.outer s.serves s.solo).map (·.root)) s.inner).waits = false :=
  (permitted_control ok fn hm).1

/-- No statement of a member of a permitted site starts a context or is
atomic. -/
private theorem permitted_still {prm : RowParams} {src : Source} {s : SourceSite}
    (ok : sitePermitted prm src s = true) {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember}
    (hm : m ∈ s.solo) {p : SPos} {t : Tree} (inside : m.region <+: p) (at' : stmtAt f.body p = some t) :
    (spawnBinding? t = none ∧ spawnStatement? t = none) ∧ t.stmt.prod ≠ "atomic_stmt" :=
  ⟨waits_startless (c := MemberCtx.of prm src f s.outer m _ s.inner) (permitted_quiet ok fn hm) inside at',
    waits_atomless (c := MemberCtx.of prm src f s.outer m _ s.inner) (permitted_quiet ok fn hm) inside at'⟩

/-- A statement that has a view, and that leads to the next one of its site, is
one the launch makes an entry of. -/
private theorem member_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {first p : SPos}
    {outer : List SoloMember} {m : Member SitePlace × Bool} {cells : List String} {within : List InnerSite}
    (h : memberOf prm src f outer (.statement first p) cells within = some m) (leads : s.leadsOn f p = true)
    (inside : Option MemberAt)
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
      simp only [siteMember, info, whole, leads, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> exact ⟨_, rfl⟩

/-- No statement of a member of a derived site is atomic: an atomic statement
is a waiting step [WAIT-1]. This rules out a completion by the member's own
statements. Other strands can complete atomic statements in the meantime
(`refValid_asSource`). -/
theorem member_atomless (base : SourceCodeK) {w : MemberAt} (hw : (siteCodeOf base).hasMember w = true)
    {f : SourceFn} (fn : base.source.fn? w.fn = some f) {p : SPos} {t : Tree} (inside : w.region <+: p)
    (at' : stmtAt f.body p = some t) : t.stmt.prod ≠ "atomic_stmt" := by
  unfold SiteCode.hasMember at hw
  rcases Bool.or_eq_true_iff.mp hw with run | loop
  · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at at_
    obtain ⟨⟨name, form⟩, here⟩ := at_
    refine waits_atomless (c := MemberCtx.of base.params base.source f s.outer (.statement s.first w.region) _ s.inner)
      (permitted_quiet (sitesOf_derived (show s ∈ sitesOf base.params base.source from hs)).1
        (by rw [name]; exact fn) ?_) inside at'
    unfold SourceSite.solo
    rw [form]
    exact List.mem_map.mpr ⟨_, here, rfl⟩
  · obtain ⟨last, loop⟩ := Bool.and_eq_true_iff.mp loop
    have last : w.region.getLast? = some 0 := by simpa using last
    obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp loop
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
    obtain ⟨⟨name, form⟩, first⟩ := at_
    have region : s.first ++ [0] = w.region := by
      obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [first, eq, List.dropLast_concat]
    refine waits_atomless (c := MemberCtx.of base.params base.source f s.outer (.iteration s.first) _ s.inner)
      (permitted_quiet (sitesOf_derived (show s ∈ sitesOf base.params base.source from hs)).1
        (by rw [name]; exact fn) ?_) (by rw [← region] at inside; exact inside) at'
    unfold SourceSite.solo
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified => exact List.mem_singleton.mpr rfl

/-- Each site a source's code derives is one the launch makes entries of. -/
theorem sitesFormed_of_sitesOf (base : SourceCodeK) : SitesFormed (siteCodeOf base) := by
  intro s hs
  obtain ⟨ok, form⟩ := sitesOf_derived (show s ∈ sitesOf base.params base.source from hs)
  have permitted := ok
  rcases form with ⟨form, two, placed, direct, goes⟩ | ⟨form, f, found, name, pi, info, kind, body⟩
  · unfold sitePermitted SourceSite.members membersOf at ok
    cases fn : base.source.fn? s.fn with
    | none =>
      rw [fn] at ok
      cases ok
    | some f =>
      rw [fn] at ok
      dsimp only at ok
      cases views : s.solo.mapM (fun m => memberOf base.params base.source f s.outer m
          ((cellsOf base.params base.source f s.outer s.serves s.solo).map (·.root)) s.inner) with
      | none =>
        rw [views] at ok
        cases ok
      | some ms =>
        refine ⟨f, fn, fun m hm p t inside at' => permitted_still permitted fn hm inside at', ?_⟩
        simp only [form]
        have leads : s.positions.all (s.leadsOn f) = true := by
          unfold SourceSite.direct at direct
          rw [fn] at direct
          exact direct
        refine ⟨two, placed, fun inside act refs p hp => ?_, goes f fn⟩
        obtain ⟨m, _, view⟩ := (mapM_some_each views).2 (.statement s.first p) (by
          unfold SourceSite.solo
          rw [form]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact member_entry view (List.all_eq_true.mp leads p hp) inside act refs
  · have fn : base.source.fn? s.fn = some f := by rw [name]; exact found
    refine ⟨f, fn, fun m hm p t inside at' => permitted_still permitted fn hm inside at', ?_⟩
    cases kind' : s.form with
    | run => exact absurd kind' form
    | loop => exact ⟨pi, info, kind, body⟩
    | certified => exact ⟨pi, info, kind, body⟩

#print axioms member_atomless

end Kernel
