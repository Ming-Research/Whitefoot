module

public import Whitefoot.SiteSelection

/-!
# The sites a derived site records inside its members [PAR-1, PAR-2]

What the join of a site inside a member accesses is told of the enclosing member
only where the enclosing site records the inner one (`SourceSite.inner`,
`MemberCtx.joinAccesses`). `sitesOf` grants an outer site first and records each
later one that lies in a member of it. So a derived site records every other
derived site of its function whose first statement stands in the region of one of
its members (`sitesOf_inner`): the run a statement belongs to is no site inside
that statement, though it may begin there.
-/

@[expose] public section


namespace Kernel

namespace SiteNesting

variable {prm : RowParams} {src : Source} {f : SourceFn}

/-- A site without what it records of those inside it. -/
def bare (s : SourceSite) : SourceSite := { s with inner := [] }

theorem bare_holding (prm : RowParams) (src : Source) (g s : SourceSite) :
    bare (g.holding prm src s) = bare g := by
  unfold SourceSite.holding
  split <;> rfl

theorem bare_fields {g h : SourceSite} (e : bare g = bare h) :
    g.fn = h.fn ∧ g.first = h.first ∧ g.form = h.form ∧ g.outer = h.outer ∧ g.positions = h.positions ∧
      g.solo = h.solo := by
  show (bare g).fn = (bare h).fn ∧ (bare g).first = (bare h).first ∧ (bare g).form = (bare h).form ∧
    (bare g).outer = (bare h).outer ∧ (bare g).positions = (bare h).positions ∧ (bare g).solo = (bare h).solo
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bare_asInner {g h : SourceSite} (e : bare g = bare h) : g.asInner prm src = h.asInner prm src := by
  show (bare g).asInner prm src = (bare h).asInner prm src
  rw [e]

theorem bare_around {g g' s s' : SourceSite} (e : bare g = bare g') (d : bare s = bare s') :
    g.around s = g'.around s' := by
  show (bare g).around (bare s) = (bare g').around (bare s')
  rw [e, d]

theorem mem_grant {granted : List SourceSite} {s x : SourceSite} (h : x ∈ grant prm src granted s) :
    x = s ∨ ∃ g ∈ granted, x = g.holding prm src s := by
  unfold grant at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, mem, eq⟩ := List.mem_map.mp h
    exact .inr ⟨g, mem, eq.symm⟩
  · exact .inl (List.mem_singleton.mp h)

/-! ## Positions -/

/-- Two entries of one list at which one position stands are the same. -/
theorem same_step {b q : SPos} {i j : Nat} (h : b ++ [i] <+: q) (h' : b ++ [j] <+: q) : i = j := by
  have e := (List.prefix_of_prefix_length_le h h' (by simp)).eq_of_length (by simp)
  have e := (List.append_inj' e rfl).2
  exact (List.cons.inj e).1

/-- A statement stands at an index of a block, and a block's position is of even
length: it alternates statements and their blocks. -/
def Placed (s : SourceSite) : Prop := ∃ c j, s.first = c ++ [j] ∧ c.length % 2 = 0

theorem position_of {s : SourceSite} {c q : SPos} {j : Nat} (at_ : s.first = c ++ [j]) (mem : q ∈ s.positions) :
    ∃ n, n < s.count ∧ q = c ++ [j + n] := by
  obtain ⟨n, lt, eq⟩ := List.mem_map.mp mem
  refine ⟨n, List.mem_range.mp lt, eq.symm.trans ?_⟩
  show s.first.dropLast ++ [s.first.getLast?.getD 0 + n] = c ++ [j + n]
  rw [at_, List.dropLast_concat, List.getLast?_concat, Option.getD_some]

/-- A member of a run is one of its statements, and one of a loop its iteration. -/
theorem region_of {s : SourceSite} {c : SPos} {j : Nat} {m : SoloMember} (at_ : s.first = c ++ [j])
    (mem : m ∈ s.solo) :
    (s.form = .run ∧ m = .statement s.first m.region ∧ m.region ∈ s.positions ∧ ∃ n, m.region = c ++ [j + n]) ∨
      (s.form ≠ .run ∧ m = .iteration s.first ∧ m.region = c ++ [j] ++ [0]) := by
  unfold SourceSite.solo at mem
  cases form : s.form with
  | run =>
    rw [form] at mem
    obtain ⟨q, here, eq⟩ := List.mem_map.mp mem
    obtain ⟨n, _, place⟩ := position_of at_ here
    rw [← eq]
    exact .inl ⟨rfl, rfl, here, n, place⟩
  | loop | certified =>
    rw [form] at mem
    have eq := List.mem_singleton.mp mem
    rw [eq]
    exact .inr ⟨(by intro e; cases e), rfl, by rw [SoloMember.region, at_]⟩

theorem region_longer {s : SourceSite} {c : SPos} {j : Nat} {m : SoloMember} (at_ : s.first = c ++ [j])
    (mem : m ∈ s.solo) : c.length < m.region.length := by
  rcases region_of at_ mem with ⟨_, _, _, n, eq⟩ | ⟨_, _, eq⟩ <;> rw [eq] <;>
    simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-! ## Granting one more site -/

/-- No member of the one site has the region of a member of the other. -/
def Distinct (g h : SourceSite) : Prop := ∀ m ∈ g.solo, ∀ m' ∈ h.solo, m.region ≠ m'.region

/-- Each granted site is one of `f`, and records each other that lies in a member
of it. No two have a member of one region. -/
structure Good (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) : Prop where
  name : ∀ s ∈ granted, s.fn = f.name
  placed : ∀ s ∈ granted, Placed s
  nested : ∀ g ∈ granted, ∀ s ∈ granted, ∀ m ∈ g.solo, m.region <+: s.first →
    (s.form = .run → m.region ≠ s.first) → g.around s = true ∧ s.asInner prm src ∈ g.inner
  distinct : granted.Pairwise Distinct

theorem holding_keeps {g s : SourceSite} {x : InnerSite} (h : x ∈ g.inner) : x ∈ (g.holding prm src s).inner := by
  unfold SourceSite.holding
  split
  · exact List.mem_append_left _ h
  · exact h

theorem Good.more {granted : List SourceSite} {s₀ : SourceSite} (h : Good prm src f granted)
    (name : s₀.fn = f.name) (placed : Placed s₀)
    (inside : ∀ g ∈ granted, ∀ m ∈ g.solo, m.region <+: s₀.first → (s₀.form = .run → m.region ≠ s₀.first) →
      g.outer ++ [m] <+: s₀.outer)
    (fresh : ∀ g ∈ granted, ∀ m ∈ s₀.solo, ¬ m.region <+: g.first) (apart : ∀ g ∈ granted, Distinct s₀ g) :
    Good prm src f (grant prm src granted s₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_grant hx with eq | ⟨g, hg, eq⟩ <;> rw [eq]
    · exact name
    · exact (bare_fields (bare_holding prm src g s₀)).1.trans (h.name g hg)
  · intro x hx
    rcases mem_grant hx with eq | ⟨g, hg, eq⟩ <;> rw [eq]
    · exact placed
    · obtain ⟨c, j, at_, even⟩ := h.placed g hg
      exact ⟨c, j, (bare_fields (bare_holding prm src g s₀)).2.1.trans at_, even⟩
  · intro x hx y hy m mem pre proper
    rcases mem_grant hx with ex | ⟨g, hg, ex⟩
    · rw [ex] at mem
      rcases mem_grant hy with ey | ⟨s, hs, ey⟩
      · rw [ey] at pre proper
        obtain ⟨c, j, at_, _⟩ := placed
        rcases region_of at_ mem with ⟨run, _, _, n, eq⟩ | ⟨_, _, eq⟩
        · exact (proper run (pre.eq_of_length (by rw [eq, at_]; simp))).elim
        · have long := pre.length_le
          rw [eq, at_] at long
          simp only [List.length_append, List.length_cons, List.length_nil] at long
          omega
      · rw [ey, (bare_fields (bare_holding prm src s s₀)).2.1] at pre
        exact (fresh s hs m mem pre).elim
    · rw [ex, (bare_fields (bare_holding prm src g s₀)).2.2.2.2.2] at mem
      rw [ex]
      rcases mem_grant hy with ey | ⟨s, hs, ey⟩
      · rw [ey] at pre proper ⊢
        have around : g.around s₀ = true := by
          unfold SourceSite.around
          rw [Bool.and_eq_true]
          exact ⟨beq_iff_eq.mpr ((h.name g hg).trans name.symm),
            List.any_eq_true.mpr ⟨m, mem, List.isPrefixOf_iff_prefix.mpr (inside g hg m mem pre proper)⟩⟩
        refine ⟨(bare_around (bare_holding prm src g s₀) rfl).trans around, ?_⟩
        unfold SourceSite.holding
        rw [ite_eq_left around]
        exact List.mem_append_right _ List.mem_cons_self
      · obtain ⟨_, first, form, _⟩ := bare_fields (bare_holding prm src s s₀)
        rw [ey, first] at pre
        rw [ey, first, form] at proper
        rw [ey]
        obtain ⟨around, record⟩ := h.nested g hg s hs m mem pre proper
        refine ⟨(bare_around (bare_holding prm src g s₀) (bare_holding prm src s s₀)).trans around, ?_⟩
        rw [bare_asInner (bare_holding prm src s s₀)]
        exact holding_keeps record
  · have solo : ∀ g : SourceSite, (g.holding prm src s₀).solo = g.solo := fun g =>
      (bare_fields (bare_holding prm src g s₀)).2.2.2.2.2
    unfold grant
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (h.distinct.imp fun {a b} far => ?_),
      List.pairwise_singleton _ _, ?_⟩
    · intro m mem m' mem'
      rw [solo] at mem mem'
      exact far m mem m' mem'
    · intro x hx y hy m mem m' mem'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain rfl := List.mem_singleton.mp hy
      rw [solo] at mem
      exact (apart g hg m' mem' m mem).symm

/-! ## The order of the derivation -/

/-- Each member of a granted site whose region holds a position is one of the
members `outer`, after those its site lies in. -/
def Encloses (granted : List SourceSite) (outer : List SoloMember) (p : SPos) : Prop :=
  ∀ g ∈ granted, ∀ m ∈ g.solo, m.region <+: p → g.outer ++ [m] <+: outer

/-- Each site of a longer list is one of the shorter or stands at or below `b`. -/
def Grown (b : SPos) (granted later : List SourceSite) : Prop :=
  ∀ s ∈ later, (∃ s' ∈ granted, bare s = bare s') ∨ b <+: s.first

theorem Grown.refl (b : SPos) (granted : List SourceSite) : Grown b granted granted :=
  fun s hs => .inl ⟨s, hs, rfl⟩

theorem Grown.trans {b : SPos} {x y z : List SourceSite} (h : Grown b x y) (h' : Grown b y z) : Grown b x z := by
  intro s hs
  rcases h' s hs with ⟨t, ht, e⟩ | pre
  · rcases h t ht with ⟨u, hu, e'⟩ | pre
    · exact .inl ⟨u, hu, e.trans e'⟩
    · exact .inr (by rw [(bare_fields e).2.1]; exact pre)
  · exact .inr pre

theorem Grown.more {b : SPos} {granted : List SourceSite} {s : SourceSite} (below : b <+: s.first) :
    Grown b granted (grant prm src granted s) := by
  intro x hx
  rcases mem_grant hx with eq | ⟨g, hg, eq⟩ <;> rw [eq]
  · exact .inr below
  · exact .inl ⟨g, hg, bare_holding prm src g s⟩

/-- The scan of a block at index `i`: the sites at or below it are runs of
statements before that index, no two of which share a statement. -/
structure Scanned (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (b : SPos) (i : Nat)
    (granted : List SourceSite) : Prop where
  good : Good prm src f granted
  encloses : Encloses granted outer b
  runs : ∀ g ∈ granted, b <+: g.first → g.form = .run ∧ g.outer = outer ∧ (∃ j, j < i ∧ g.first = b ++ [j]) ∧
    ∀ q ∈ g.positions, ∃ j, j < i ∧ q = b ++ [j]
  alike : ∀ g ∈ granted, ∀ h ∈ granted, b <+: g.first → b <+: h.first →
    ∀ q ∈ g.positions, q ∈ h.positions → g.first = h.first

theorem Scanned.more {outer : List SoloMember} {b : SPos} {i k : Nat} {granted : List SourceSite}
    (h : Scanned prm src f outer b i granted) (even : b.length % 2 = 0) (some_ : 0 < k) :
    Scanned prm src f outer b (i + k)
      (grant prm src granted { fn := f.name, first := b ++ [i], count := k, outer }) := by
  generalize e₀ : ({ fn := f.name, first := b ++ [i], count := k, outer } : SourceSite) = s₀
  have name : s₀.fn = f.name := by rw [← e₀]
  have first : s₀.first = b ++ [i] := by rw [← e₀]
  have count : s₀.count = k := by rw [← e₀]
  have form : s₀.form = .run := by rw [← e₀]
  have around : s₀.outer = outer := by rw [← e₀]
  have mine : ∀ q ∈ s₀.positions, ∃ n, n < k ∧ q = b ++ [i + n] := fun q hq => by
    obtain ⟨n, lt, eq⟩ := position_of first hq
    exact ⟨n, by rw [← count]; exact lt, eq⟩
  have apart : ∀ g ∈ granted, b <+: g.first → ∀ q ∈ s₀.positions, q ∉ g.positions := by
    intro g hg below q hq hq'
    obtain ⟨n, _, eq⟩ := mine q hq
    obtain ⟨j, lt, eq'⟩ := (h.runs g hg below).2.2.2 q hq'
    have here : b ++ [i + n] <+: q := ⟨[], by rw [List.append_nil, eq]⟩
    have := same_step here (j := j) ⟨[], by rw [List.append_nil, eq']⟩
    omega
  refine ⟨h.good.more name ⟨b, i, first, even⟩ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro g hg m mem pre proper
    have proper := proper form
    rw [first] at pre proper
    rw [around]
    exact h.encloses g hg m mem ((List.prefix_concat_iff.mp pre).resolve_left proper)
  · intro g hg m mem pre
    rcases region_of first mem with ⟨_, _, _, n, eq⟩ | ⟨no, _⟩
    · rw [eq] at pre
      obtain ⟨_, _, ⟨j, lt, at_⟩, _⟩ := h.runs g hg ((List.prefix_append _ _).trans pre)
      rw [at_] at pre
      have := same_step pre (List.prefix_refl _)
      omega
    · exact no form
  · intro g hg m mem m' mem' eq
    obtain ⟨c, j, at_, evenc⟩ := h.good.placed g hg
    rcases region_of first mem with ⟨_, _, here, n, place⟩ | ⟨no, _⟩
    · rcases region_of at_ mem' with ⟨_, _, there, n', place'⟩ | ⟨_, _, place'⟩
      · have block : b = c := (List.append_inj' (place.symm.trans (eq.trans place')) rfl).1
        exact apart g hg (by rw [at_, block]; exact List.prefix_append _ _) _ here (eq ▸ there)
      · have block : b = c ++ [j] := (List.append_inj' (place.symm.trans (eq.trans place')) rfl).1
        have length := congrArg List.length block
        simp only [List.length_append, List.length_cons, List.length_nil] at length
        omega
    · exact no form
  · intro x hx m mem pre
    rcases mem_grant hx with eq | ⟨g, hg, eq⟩
    · rw [eq] at mem
      have := region_longer first mem
      have := pre.length_le
      omega
    · obtain ⟨_, _, _, same, _, solo⟩ := bare_fields (bare_holding prm src g s₀)
      rw [eq, solo] at mem
      rw [eq, same]
      exact h.encloses g hg m mem pre
  · intro x hx below
    rcases mem_grant hx with eq | ⟨g, hg, eq⟩
    · rw [eq]
      refine ⟨form, around, ⟨i, by omega, first⟩, fun q hq => ?_⟩
      obtain ⟨n, lt, at_⟩ := mine q hq
      exact ⟨i + n, by omega, at_⟩
    · obtain ⟨_, first', form', outer', positions, _⟩ := bare_fields (bare_holding prm src g s₀)
      rw [eq, first'] at below
      obtain ⟨run, out, ⟨j, lt, at_⟩, each⟩ := h.runs g hg below
      rw [eq, first', form', outer', positions]
      refine ⟨run, out, ⟨j, by omega, at_⟩, fun q hq => ?_⟩
      obtain ⟨j, lt, at_⟩ := each q hq
      exact ⟨j, by omega, at_⟩
  · intro x hx y hy below below' q hq hq'
    rcases mem_grant hx with ex | ⟨g, hg, ex⟩ <;> rcases mem_grant hy with ey | ⟨s, hs, ey⟩
    · rw [ex, ey]
    · obtain ⟨_, first', _, _, positions, _⟩ := bare_fields (bare_holding prm src s s₀)
      rw [ey, first'] at below'
      rw [ey, positions] at hq'
      rw [ex] at hq
      exact (apart s hs below' q hq hq').elim
    · obtain ⟨_, first', _, _, positions, _⟩ := bare_fields (bare_holding prm src g s₀)
      rw [ex, first'] at below
      rw [ex, positions] at hq
      rw [ey] at hq'
      exact (apart g hg below q hq' hq).elim
    · obtain ⟨_, first', _, _, positions, _⟩ := bare_fields (bare_holding prm src g s₀)
      obtain ⟨_, first'', _, _, positions', _⟩ := bare_fields (bare_holding prm src s s₀)
      rw [ex, first'] at below ⊢
      rw [ey, first''] at below' ⊢
      rw [ex, positions] at hq
      rw [ey, positions'] at hq'
      exact h.alike g hg s hs below below' q hq hq'

theorem Scanned.later {outer : List SoloMember} {b : SPos} {i : Nat} {granted : List SourceSite}
    (h : Scanned prm src f outer b i granted) : Scanned prm src f outer b (i + 1) granted := by
  refine ⟨h.good, h.encloses, ?_, h.alike⟩
  intro g hg below
  obtain ⟨run, out, ⟨j, lt, at_⟩, each⟩ := h.runs g hg below
  refine ⟨run, out, ⟨j, by omega, at_⟩, fun q hq => ?_⟩
  obtain ⟨j, lt, at_⟩ := each q hq
  exact ⟨j, by omega, at_⟩

theorem blockSites_scanned {outer : List SoloMember} {b : SPos} {len : Nat} (even : b.length % 2 = 0) :
    ∀ (fuel : Nat) (granted : List SourceSite) (i : Nat), Scanned prm src f outer b i granted →
      (∃ j, Scanned prm src f outer b j (blockSites (sitePermitted prm src) prm src f outer b len fuel granted i)) ∧
        Grown b granted (blockSites (sitePermitted prm src) prm src f outer b len fuel granted i)
  | 0, granted, i, h => ⟨⟨i, h⟩, .refl b granted⟩
  | fuel + 1, granted, i, h => by
    simp only [blockSites]
    split
    · exact ⟨⟨i, h⟩, .refl b granted⟩
    · split
      · rename_i two
        obtain ⟨done, grown⟩ := blockSites_scanned even fuel _ _
          (h.more (k := runLength (sitePermitted prm src) prm src f granted outer b i len) even (by omega))
        exact ⟨done, (Grown.more (prm := prm) (src := src)
          (s := { fn := f.name, first := b ++ [i], count := runLength (sitePermitted prm src) prm src f granted outer b i len, outer })
          (List.prefix_append b [i])).trans grown⟩
      · exact blockSites_scanned even fuel _ _ h.later

/-- The walk of a block at index `i`: the sites at or below it are its runs, and
those at or below its statements before that index. -/
structure Walked (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (b : SPos) (i : Nat)
    (granted : List SourceSite) : Prop where
  good : Good prm src f granted
  encloses : Encloses granted outer b
  below : ∀ g ∈ granted, b <+: g.first →
    (g.form = .run ∧ ∃ j, g.first = b ++ [j]) ∨ ∃ j, j < i ∧ b ++ [j] <+: g.first
  outers : ∀ g ∈ granted, g.form = .run → ∀ j, g.first = b ++ [j] → g.outer = outer
  alike : ∀ g ∈ granted, ∀ h ∈ granted, g.form = .run → h.form = .run → ∀ j j', g.first = b ++ [j] →
    h.first = b ++ [j'] → ∀ q ∈ g.positions, q ∈ h.positions → g.first = h.first

theorem Scanned.walked {outer : List SoloMember} {b : SPos} {i : Nat} {granted : List SourceSite}
    (h : Scanned prm src f outer b i granted) : Walked prm src f outer b 0 granted where
  good := h.good
  encloses := h.encloses
  below g hg pre := by
    obtain ⟨run, _, ⟨j, _, at_⟩, _⟩ := h.runs g hg pre
    exact .inl ⟨run, j, at_⟩
  outers g hg _ _ at_ := (h.runs g hg (by rw [at_]; exact List.prefix_append _ _)).2.1
  alike g hg s hs _ _ _ _ at_ at' :=
    h.alike g hg s hs (by rw [at_]; exact List.prefix_append _ _) (by rw [at']; exact List.prefix_append _ _)

/-- The members a statement lies in, that of the run it belongs to among them. -/
def within (granted : List SourceSite) (outer : List SoloMember) (p : SPos) : List SoloMember :=
  match granted.find? fun s => s.form == .run && s.positions.contains p with
  | some r => outer ++ [.statement r.first p]
  | none => outer

/-- The members the blocks of a statement lie in, an iteration of its own site
among them. -/
def inside (loop : Option SourceSite) (outer : List SoloMember) (p : SPos) : List SoloMember :=
  if loop.isNone then outer else outer ++ [.iteration p]

theorem Walked.encloses_at {outer : List SoloMember} {b : SPos} {i : Nat} {granted : List SourceSite}
    (w : Walked prm src f outer b i granted) (even : b.length % 2 = 0) :
    Encloses granted (within granted outer (b ++ [i])) (b ++ [i]) := by
  intro g hg m mem pre
  rcases List.prefix_concat_iff.mp pre with here | pre
  · obtain ⟨c, j, at_, evenc⟩ := w.good.placed g hg
    rcases region_of at_ mem with ⟨run, is, there, n, eq⟩ | ⟨_, _, eq⟩
    · rw [here] at is there
      have eq := here.symm.trans eq
      rw [← (List.append_inj' eq rfl).1] at at_
      have taken : (granted.find? fun s => s.form == .run && s.positions.contains (b ++ [i])).isSome = true :=
        List.find?_isSome.mpr ⟨g, hg, by simp [run, there]⟩
      obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp taken
      have holds := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at holds
      have hr := List.mem_of_find?_eq_some found
      obtain ⟨c', j', at', _⟩ := w.good.placed r hr
      obtain ⟨n', _, eq'⟩ := position_of at' holds.2
      rw [← (List.append_inj' eq' rfl).1] at at'
      have all : g.outer ++ [m] = outer ++ [.statement r.first (b ++ [i])] := by
        rw [w.outers g hg run j at_, is, w.alike g hg r hr run holds.1 j j' at_ at' _ there holds.2]
      have last : g.outer ++ [m] <+: outer ++ [.statement r.first (b ++ [i])] := ⟨[], by rw [List.append_nil, all]⟩
      unfold SiteNesting.within
      rw [found]
      exact last
    · have eq := congrArg List.length (here.symm.trans eq)
      simp only [List.length_append, List.length_cons, List.length_nil] at eq
      omega
  · have old := w.encloses g hg m mem pre
    unfold SiteNesting.within
    split
    · exact old.trans (List.prefix_append _ _)
    · exact old

/-- The walk of the blocks of the statement at index `i`, before its block `k`. -/
structure Inner (prm : RowParams) (src : Source) (f : SourceFn) (before : List SourceSite) (outer : List SoloMember)
    (b : SPos) (i k : Nat) (granted : List SourceSite) : Prop where
  good : Good prm src f granted
  encloses : ∀ k', Encloses granted outer (b ++ [i] ++ [k'])
  clear : ∀ g ∈ granted, ∀ k', k ≤ k' → ¬ b ++ [i] ++ [k'] <+: g.first
  grown : ∀ s ∈ granted, (∃ s' ∈ before, bare s = bare s') ∨
    b ++ [i] <+: s.first ∧ (s.form = .run → ∃ k', b ++ [i] ++ [k'] <+: s.first)

theorem Walked.enter {outer around : List SoloMember} {b : SPos} {i : Nat} {granted : List SourceSite}
    (w : Walked prm src f outer b i granted) (even : b.length % 2 = 0)
    (encloses : Encloses granted around (b ++ [i])) {loop : Option SourceSite}
    (is : ∀ s, loop = some s → s.fn = f.name ∧ s.first = b ++ [i] ∧ s.form ≠ .run ∧ s.outer = around) :
    Inner prm src f granted (inside loop around (b ++ [i])) b i 0 (loop.elim granted (grant prm src granted)) := by
  have clear : ∀ g ∈ granted, ∀ k', ¬ b ++ [i] ++ [k'] <+: g.first := by
    intro g hg k' pre
    have at_ : b ++ [i] <+: g.first := (List.prefix_append _ _).trans pre
    rcases w.below g hg ((List.prefix_append _ _).trans at_) with ⟨_, j, eq⟩ | ⟨j, lt, there⟩
    · rw [eq] at pre
      have long := pre.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at long
      omega
    · have := same_step there at_
      omega
  have old : ∀ k', Encloses granted around (b ++ [i] ++ [k']) := by
    intro k' g hg m mem pre
    rcases List.prefix_concat_iff.mp pre with here | pre
    · obtain ⟨c, j, at_, evenc⟩ := w.good.placed g hg
      rcases region_of at_ mem with ⟨_, _, _, n, eq⟩ | ⟨form, _, eq⟩
      · have eq := congrArg List.length (here.symm.trans eq)
        simp only [List.length_append, List.length_cons, List.length_nil] at eq
        omega
      · have same := (List.append_inj' (here.symm.trans eq) rfl).1
        have at_ : g.first = b ++ [i] := at_.trans same.symm
        rcases w.below g hg (by rw [at_]; exact List.prefix_append _ _) with ⟨run, _⟩ | ⟨j, lt, there⟩
        · exact (form run).elim
        · rw [at_] at there
          have := same_step there (List.prefix_refl _)
          omega
    · exact encloses g hg m mem pre
  cases loop with
  | none =>
    exact ⟨w.good, old, fun g hg k' _ => clear g hg k', fun s hs => .inl ⟨s, hs, rfl⟩⟩
  | some s₀ =>
    obtain ⟨name, first, form, out⟩ := is s₀ rfl
    have body : ∀ m ∈ s₀.solo, m = .iteration (b ++ [i]) ∧ m.region = b ++ [i] ++ [0] := by
      intro m mem
      rcases region_of first mem with ⟨run, _⟩ | ⟨_, eq, region⟩
      · exact (form run).elim
      · exact ⟨by rw [eq, first], region⟩
    show Inner prm src f granted (around ++ [.iteration (b ++ [i])]) b i 0 (Kernel.grant prm src granted s₀)
    refine ⟨w.good.more name ⟨b, i, first, even⟩ ?_ ?_ ?_, ?_, ?_, ?_⟩
    · intro g hg m mem pre _
      rw [first] at pre
      rw [out]
      exact encloses g hg m mem pre
    · intro g hg m mem pre
      rw [(body m mem).2] at pre
      exact clear g hg 0 pre
    · intro g hg m mem m' mem' eq
      have place := (body m mem).2
      obtain ⟨c, j, at_, evenc⟩ := w.good.placed g hg
      rcases region_of at_ mem' with ⟨_, _, _, n', place'⟩ | ⟨loop, _, place'⟩
      · have block : b ++ [i] = c := (List.append_inj' (place.symm.trans (eq.trans place')) rfl).1
        have length := congrArg List.length block
        simp only [List.length_append, List.length_cons, List.length_nil] at length
        omega
      · have block : b ++ [i] = c ++ [j] := (List.append_inj' (place.symm.trans (eq.trans place')) rfl).1
        have same : g.first = b ++ [i] := at_.trans block.symm
        rcases w.below g hg (by rw [same]; exact List.prefix_append _ _) with ⟨run, _⟩ | ⟨l, lt, there⟩
        · exact loop run
        · rw [same] at there
          have := same_step there (List.prefix_refl _)
          omega
    · intro k' x hx m mem pre
      rcases mem_grant hx with eq | ⟨g, hg, eq⟩
      · rw [eq] at mem ⊢
        exact ⟨[], by rw [List.append_nil, out, (body m mem).1]⟩
      · obtain ⟨_, _, _, same, _, solo⟩ := bare_fields (bare_holding prm src g s₀)
        rw [eq, solo] at mem
        rw [eq, same]
        exact (old k' g hg m mem pre).trans (List.prefix_append _ _)
    · intro x hx k' _ pre
      rcases mem_grant hx with eq | ⟨g, hg, eq⟩
      · rw [eq, first] at pre
        have long := pre.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at long
        omega
      · rw [eq, (bare_fields (bare_holding prm src g s₀)).2.1] at pre
        exact clear g hg k' pre
    · intro x hx
      rcases mem_grant hx with eq | ⟨g, hg, eq⟩ <;> rw [eq]
      · exact .inr ⟨⟨[], by rw [List.append_nil, first]⟩, fun run => (form run).elim⟩
      · exact .inl ⟨g, hg, bare_holding prm src g s₀⟩

/-- The walk of block `k` keeps what holds before it. -/
theorem Inner.next {before granted later : List SourceSite} {outer : List SoloMember} {b : SPos} {i k : Nat}
    (h : Inner prm src f before outer b i k granted) (even : b.length % 2 = 0) (good : Good prm src f later)
    (grown : Grown (b ++ [i] ++ [k]) granted later) : Inner prm src f before outer b i (k + 1) later := by
  refine ⟨good, ?_, ?_, ?_⟩
  · intro k' x hx m mem pre
    rcases grown x hx with ⟨g, hg, e⟩ | below
    · obtain ⟨_, _, _, same, _, solo⟩ := bare_fields e
      rw [solo] at mem
      rw [same]
      exact h.encloses k' g hg m mem pre
    · obtain ⟨c, j, at_, evenc⟩ := good.placed x hx
      have longer := region_longer at_ mem
      have short := pre.length_le
      rw [at_] at below
      rcases List.prefix_concat_iff.mp below with eq | under
      · have eq := congrArg List.length eq
        simp only [List.length_append, List.length_cons, List.length_nil] at eq
        omega
      · have long := under.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at long short
        omega
  · intro x hx k' le pre
    rcases grown x hx with ⟨g, hg, e⟩ | below
    · rw [(bare_fields e).2.1] at pre
      exact h.clear g hg k' (by omega) pre
    · have := same_step below pre
      omega
  · intro x hx
    rcases grown x hx with ⟨g, hg, e⟩ | below
    · obtain ⟨_, first, form, _⟩ := bare_fields e
      rcases h.grown g hg with ⟨s, hs, e'⟩ | here
      · exact .inl ⟨s, hs, e.trans e'⟩
      · exact .inr (by rw [first, form]; exact here)
    · exact .inr ⟨(List.prefix_append _ _).trans below, fun _ => ⟨k, below⟩⟩

theorem Walked.next {before granted : List SourceSite} {outer around : List SoloMember} {b : SPos} {i k : Nat}
    (w : Walked prm src f outer b i before) (h : Inner prm src f before around b i k granted) :
    Walked prm src f outer b (i + 1) granted := by
  have run : ∀ x ∈ granted, x.form = .run → ∀ j, x.first = b ++ [j] → ∃ s ∈ before, bare x = bare s := by
    intro x hx form j at_
    rcases h.grown x hx with old | ⟨_, deep⟩
    · exact old
    · obtain ⟨k', pre⟩ := deep form
      rw [at_] at pre
      have long := pre.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at long
      omega
  refine ⟨h.good, ?_, ?_, ?_, ?_⟩
  · intro x hx m mem pre
    rcases h.grown x hx with ⟨g, hg, e⟩ | ⟨below, _⟩
    · obtain ⟨_, _, _, same, _, solo⟩ := bare_fields e
      rw [solo] at mem
      rw [same]
      exact w.encloses g hg m mem pre
    · obtain ⟨c, j, at_, _⟩ := h.good.placed x hx
      have longer := region_longer at_ mem
      have short := pre.length_le
      have long := below.length_le
      rw [at_] at long
      simp only [List.length_append, List.length_cons, List.length_nil] at long
      omega
  · intro x hx pre
    rcases h.grown x hx with ⟨g, hg, e⟩ | ⟨below, _⟩
    · obtain ⟨_, first, form, _⟩ := bare_fields e
      rw [first] at pre
      rw [first, form]
      exact (w.below g hg pre).imp id fun ⟨j, lt, at_⟩ => ⟨j, by omega, at_⟩
    · exact .inr ⟨i, by omega, below⟩
  · intro x hx form j at_
    obtain ⟨g, hg, e⟩ := run x hx form j at_
    obtain ⟨_, first, form', same, _⟩ := bare_fields e
    rw [same]
    exact w.outers g hg (form'.symm.trans form) j (first.symm.trans at_)
  · intro x hx y hy form form' j j' at_ at' q hq hq'
    obtain ⟨g, hg, e⟩ := run x hx form j at_
    obtain ⟨s, hs, e'⟩ := run y hy form' j' at'
    obtain ⟨_, first, kind, _, positions, _⟩ := bare_fields e
    obtain ⟨_, first', kind', _, positions', _⟩ := bare_fields e'
    rw [first, first']
    exact w.alike g hg s hs (kind.symm.trans form) (kind'.symm.trans form') j j' (first.symm.trans at_)
      (first'.symm.trans at') q (positions ▸ hq) (positions' ▸ hq')

theorem Inner.shape {before granted : List SourceSite} {outer : List SoloMember} {b : SPos} {i k : Nat}
    (h : Inner prm src f before outer b i k granted) : Grown b before granted := by
  intro s hs
  exact (h.grown s hs).imp id fun here => (List.prefix_append _ _).trans here.1

/-- What a step with an index keeps, a walk of the indices below `n` does. -/
theorem range_keeps {B : Type} {K : Nat → B → Prop} {Q : B → Prop} {step : B → Nat → B} {n : Nat} {b : B}
    (each : ∀ i b, K i b → K (i + 1) (step b i)) (start : K 0 b) (last : ∀ b, K n b → Q b) :
    Q ((List.range n).foldl step b) := by
  have all : ∀ n, K n ((List.range n).foldl step b) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact each n _ ih
  exact last _ (all n)

theorem loopSite_is {granted : List SourceSite} {outer : List SoloMember} {q : SPos} (s : SourceSite)
    (h : loopSite (sitePermitted prm src) prm src f granted outer q = some s) :
    s.fn = f.name ∧ s.first = q ∧ s.form ≠ .run ∧ s.outer = outer := by
  unfold loopSite at h
  split at h
  · rename_i pi _
    dsimp only at h
    split at h
    · cases h
      refine ⟨rfl, rfl, ?_, rfl⟩
      show loopForm pi.stmt ≠ .run
      unfold loopForm
      split <;> intro e <;> cases e
    · cases h
  · cases h

theorem sitesIn_good :
    ∀ (fuel : Nat) (granted : List SourceSite) (outer : List SoloMember) (b : SPos), Good prm src f granted →
      Encloses granted outer b → b.length % 2 = 0 → (∀ g ∈ granted, ¬ b <+: g.first) →
      Good prm src f (sitesIn (sitePermitted prm src) prm src f fuel granted outer b) ∧ Grown b granted (sitesIn (sitePermitted prm src) prm src f fuel granted outer b)
  | 0, granted, _, b, good, _, _, _ => ⟨good, .refl b granted⟩
  | fuel + 1, granted, outer, b, good, encloses, even, clear => by
    unfold sitesIn
    split
    · exact ⟨good, .refl b granted⟩
    · rename_i ss _
      obtain ⟨⟨_, scanned⟩, first⟩ := blockSites_scanned (prm := prm) (src := src) (f := f) (outer := outer)
        (len := ss.length) even
        ss.length granted 0 ⟨good, encloses, fun g hg pre => (clear g hg pre).elim,
          fun g hg _ _ pre => (clear g hg pre).elim⟩
      refine range_keeps (K := fun i gr => Walked prm src f outer b i gr ∧ Grown b granted gr)
        (Q := fun gr => Good prm src f gr ∧ Grown b granted gr) ?_ ⟨scanned.walked, first⟩
        fun _ h => ⟨h.1.good, h.2⟩
      intro i gr ⟨w, grown⟩
      refine range_keeps
        (K := fun k later => Inner prm src f gr
          (inside (loopSite (sitePermitted prm src) prm src f gr (within gr outer (b ++ [i])) (b ++ [i])) (within gr outer (b ++ [i]))
            (b ++ [i])) b i k later)
        (Q := fun later => Walked prm src f outer b (i + 1) later ∧ Grown b granted later) ?_
        (w.enter even (w.encloses_at even) loopSite_is) fun _ h => ⟨w.next h, grown.trans h.shape⟩
      intro k later h
      obtain ⟨good, more⟩ := sitesIn_good fuel later _ (b ++ [i] ++ [k]) h.good (h.encloses k)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        fun g hg => h.clear g hg k (Nat.le_refl k)
      exact h.next even good more

/-- The sites derived for one function. -/
def sitesFor (prm : RowParams) (src : Source) (f : SourceFn) : List SourceSite :=
  sitesIn (sitePermitted prm src) prm src f ((f.body.map (·.tokens.length)).sum + 1) [] [] []

theorem sitesFor_good (prm : RowParams) (src : Source) (f : SourceFn) : Good prm src f (sitesFor prm src f) :=
  (sitesIn_good _ [] [] [] ⟨by simp, by simp, by simp, .nil⟩ (by simp [Encloses]) rfl (by simp)).1

theorem mem_sitesOf {s : SourceSite} (h : s ∈ sitesOf prm src) :
    ∃ a : SourceFn, src.fn? a.name = some a ∧ s.fn = a.name ∧ s ∈ sitesFor prm src a := by
  unfold sitesOf at h
  obtain ⟨a, there, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, _, found⟩ := List.mem_filterMap.mp there
  have name : a.name = y.name := by
    have named := List.find?_some (p := fun z : SourceFn => z.name == y.name) found
    simpa using named
  exact ⟨a, by rw [name]; exact found, (sitesFor_good prm src a).name s h, h⟩

end SiteNesting

open SiteNesting

/-- A derived site begins at an index of a block. -/
theorem sitesOf_first {prm : RowParams} {src : Source} {s : SourceSite} (h : s ∈ sitesOf prm src) :
    SiteNesting.Placed s := by
  obtain ⟨a, _, _, here⟩ := mem_sitesOf h
  exact (sitesFor_good prm src a).placed s here

/-- A derived site records each other derived site of its function that begins in
the region of one of its members, and that one lies in this member. A run does not
lie in the statement it begins with. -/
theorem sitesOf_inner {prm : RowParams} {src : Source} {g s : SourceSite} (hg : g ∈ sitesOf prm src)
    (hs : s ∈ sitesOf prm src) (same : g.fn = s.fn) {m : SoloMember} (mem : m ∈ g.solo) (pre : m.region <+: s.first)
    (proper : s.form = .run → m.region ≠ s.first) :
    g.around s = true ∧ s.asInner prm src ∈ g.inner := by
  obtain ⟨a, found, name, hg⟩ := mem_sitesOf hg
  obtain ⟨a', found', name', hs⟩ := mem_sitesOf hs
  have one : a.name = a'.name := name.symm.trans (same.trans name')
  rw [one, found'] at found
  cases found
  exact (sitesFor_good prm src _).nested g hg s hs m mem pre proper

private theorem alike {R : SourceSite → SourceSite → Prop} (back : ∀ {a b}, R a b → R b a) :
    ∀ {l : List SourceSite}, l.Pairwise (fun a b => ¬ R a b) → ∀ {a b}, a ∈ l → b ∈ l → R a b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, far, a, b, ha, hb, rel => by
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp far
    rcases List.mem_cons.mp ha with one | ha
    · rcases List.mem_cons.mp hb with two | hb
      · exact one.trans two.symm
      · exact (head b hb (one ▸ rel)).elim
    · rcases List.mem_cons.mp hb with two | hb
      · exact (head a ha (two ▸ back rel)).elim
      · exact alike back tail ha hb rel

/-- A region is that of one member of one derived site of a function. -/
theorem sitesOf_region {prm : RowParams} {src : Source} {g s : SourceSite} (hg : g ∈ sitesOf prm src)
    (hs : s ∈ sitesOf prm src) (same : g.fn = s.fn) {m m' : SoloMember} (mem : m ∈ g.solo) (mem' : m' ∈ s.solo)
    (region : m.region = m'.region) : g = s ∧ m = m' := by
  have one : g = s := by
    obtain ⟨a, found, name, hg⟩ := mem_sitesOf hg
    obtain ⟨a', found', name', hs⟩ := mem_sitesOf hs
    have one : a.name = a'.name := name.symm.trans (same.trans name')
    rw [one, found'] at found
    cases found
    refine alike (R := fun g h => ∃ m ∈ g.solo, ∃ m' ∈ h.solo, m.region = m'.region)
      (fun ⟨m, hm, m', hm', eq⟩ => ⟨m', hm', m, hm, eq.symm⟩) ?_ hg hs ⟨m, mem, m', mem', region⟩
    exact (sitesFor_good prm src _).distinct.imp fun far ⟨m, hm, m', hm', eq⟩ => far m hm m' hm' eq
  subst one
  refine ⟨rfl, ?_⟩
  obtain ⟨c, j, at_, _⟩ := sitesOf_first hg
  rcases region_of at_ mem with ⟨run, is, _⟩ | ⟨loop, is, _⟩ <;>
    rcases region_of at_ mem' with ⟨run', is', _⟩ | ⟨loop', is', _⟩
  · rw [is, is', region]
  · exact (loop' run).elim
  · exact (loop run').elim
  · rw [is, is']

#print axioms sitesOf_inner
#print axioms sitesOf_region

end Kernel
