module

public import Whitefoot.SafetyProof.RowLocal
public import Whitefoot.DescribeProof.MemberScope
public import Whitefoot.DescribeProof.MemberSavedPrefix
public import Whitefoot.CallProof.TamePlaces

/-!
# The places a row names are ones its frame may name

`rowAt_reach` takes what is known at a point of the names and the values there
(`RowReaches.Supplied`). Here this is given for the places that fit the frame
(`RowPlaces.Fit`). A frame outside any member has every name in its own
activation. In a member, a name in scope is the member's own or one in scope
where the member starts (`MemberScope.Inner`), and the member's own binding holds
a reference to each of the latter (`InputLinks.outer_slot`).

One thing is not derived: a member that uses a reference variable declared
outside it reads the variable in the activation that has it, and the place it
then names is local to the member only where the member's own binding of that name
holds the same reference (`OuterAlike`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.FittingRows

open RowReaches RowPlaces MemberScope
open SourceJoins

/-- The name stands for a binding of the frame's own activation. -/
def Home (f : Frame SourcePt) (n : String) : Prop := homeIn f.point.inside f.act n = f.act

/-- A name stands for a binding of the frame's own activation, or for one the
member was given a reference to. -/
def Reachable (f : Frame SourcePt) (n : String) : Prop :=
  ∀ w, f.point.inside = some w → w.home f.act n = f.act ∨ (n, w.home f.act n) ∈ w.outer

/-- The whole bindings a row takes a value of: those it reads or consumes, and
those the values its point holds were read from in the row before. -/
def TakenAt (f : Frame SourcePt) (evs : List RowEvent) (p : Place) : Prop :=
  RowReaches.Took evs p ∨ ∃ e ∈ f.point.refs, p = Place.binding (homeIn f.point.inside f.act e.1) e.1

/-- A reference the frame takes from a variable of another activation is the one
its own binding of that name holds. Outside members no such variable is taken: a
reference leads to no variable that stores one. For a member it rests on two
facts: each variable that stores a reference is one `isReference` tells, so that
the launch gave the member its value; and no earlier sibling has bound it again
since. -/
def OuterAlike (u : Machine SourcePt) (f : Frame SourcePt) (took : Place → Prop) : Prop :=
  ∀ a n h, took ⟨.binding a n, []⟩ → a ≠ f.act → u.store.root? (.binding a n) = some h → h.places ≠ [] →
    u.store.root? (.binding f.act n) = some h

/-! ## Members -/

private theorem home_reached {inside : Option MemberAt} {act own : ActId} {w : MemberAt} {f : SourceFn} {R : SPos}
    {S : List String} (outer : w.outer = outerNames inside act S)
    (seen : w.seen = seenNames inside act (namesOutside f R S)) {n : String} (inner : Inner f R S n) :
    w.home own n = own ∨ (n, w.home own n) ∈ w.outer := by
  unfold MemberAt.home
  split
  · exact .inl rfl
  · cases look : w.seen.lookup n with
    | none => exact .inl rfl
    | some a =>
      have mem := StateProof.mem_of_lookup _ look
      rw [seen] at mem
      obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
      obtain ⟨name, act_⟩ := Prod.mk.inj eq
      subst name
      subst act_
      right
      rw [outer]
      exact List.mem_map.mpr ⟨_, inner hk, rfl⟩

/-- The region of a member, and that each name that is no binding outside it but
those in scope where it starts is one it can reach. -/
def Placed (c : SiteCode) (own : ActId) (w : MemberAt) : Prop :=
  ∃ f p S, c.base.source.fn? w.fn = some f ∧ MemberScope.Region f p w.region S ∧
    ∀ n, Inner f w.region S n → w.home own n = own ∨ (n, w.home own n) ∈ w.outer

theorem placed {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {t : Nat} {ty : SourceTyping}
    {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} (inputs : CalleeRows.Inputs c ty)
    (stays : MembersStayInRegion c.code) (run : RunTo c env ms t) (active : RunningFrame c env (ms t) s st g)
    {w : MemberAt} (inside : g.point.inside = some w) : Placed c.code g.act w := by
  obtain ⟨j, _, z, y, h, _, x, found, f, fn, made⟩ := CallProof.InputLinks.madeMember inputs run active inside
  have hx : x ∈ c.code.sites := List.mem_of_find?_eq_some found
  rcases made with ⟨form, p, at_, pi, info, rfl⟩ | ⟨form, pi, info, rfl⟩
  · exact ⟨f, p, pi.here, fn, run_region inputs.formed stays hx fn form at_ info,
      fun n inner => home_reached rfl rfl inner⟩
  · exact ⟨f, x.first, _, fn, loop_region inputs.formed stays hx fn form info,
      fun n inner => home_reached rfl rfl inner⟩

/-! ## Places that fit -/

variable {u : Machine SourcePt} {f : Frame SourcePt} {from_ : Place → Prop}

theorem fit_binding {home : String → Prop} {a : ActId} {n : String}
    (near : a = f.act ∨ ∃ k h, u.store.root? (.binding f.act k) = some h ∧ ∃ t ∈ h.places,
      t.covers (Place.binding a n) = true) (own : a = f.act → home n) :
    Fit u f home from_ (Place.binding a n) where
  near := by
    intro b k eq
    obtain ⟨act, _⟩ := Root.binding.inj eq
    rw [← act]
    rcases near with near | ⟨k, h, found, t, ht, covers⟩
    · exact .inl near
    · exact .inr (.inr ⟨u.store, List.mem_singleton.mpr rfl, k, h, found, t, ht, covers⟩)
  own := by
    intro k eq
    obtain ⟨act, name⟩ := Root.binding.inj eq
    rw [← name]
    exact own act
  noWord := fun o eq => by simp [Place.binding] at eq
  frozen := fun o eq => by simp [Place.binding] at eq

/-- A place that fits is where a member's row already has it. -/
theorem place_same {w : MemberAt} (inside : f.point.inside = some w) {p : Place} (fit : Fit u f (Home f) from_ p) :
    w.place f.act p = p := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a n =>
    unfold MemberAt.place
    dsimp only
    split
    · rename_i same
      subst same
      have home := fit.own n rfl
      unfold Home homeIn at home
      rw [inside] at home
      have home : w.home f.act n = f.act := home
      rw [home]
    · rfl
  | _ => rfl

/-! ## The names and the values at a point -/

/-- What the machine gives of the frame beside its point: the references in the
bindings of a member, those a member that is a call starts with, those the point
holds, and what the references in the frame's own bindings name. -/
structure Holds (c : SiteCode) (u : Machine SourcePt) (f : Frame SourcePt) (from_ : Place → Prop) : Prop where
  outer : ∀ w, f.point.inside = some w → ∀ x d, (x, d) ∈ w.outer →
    u.store.root? (.binding f.act ("%arg." ++ x)) = some (.ref (Place.binding d x))
  call : ∀ a, f.point.caller = some (.call a) → f.point.phase = 0 → ∀ g pi, c.base.source.fn? f.point.fn = some g →
    posInfo g f.point.pos = some pi → ∀ x, ("%arg." ++ x, Held.ref (Place.binding a x)) ∈ memberBindings a pi →
      u.store.root? (.binding f.act ("%arg." ++ x)) = some (.ref (Place.binding a x))
  saved : MemberInputs.SavedRefs u.store (homeIn f.point.inside f.act) f.point.refs
  taken : ∀ e ∈ f.point.refs, from_ (Place.binding (homeIn f.point.inside f.act e.1) e.1)
  grounds : Grounds u f (Home f) from_

private theorem ref_near {k n : String} {a : ActId}
    (found : u.store.root? (.binding f.act k) = some (.ref (Place.binding a n))) :
    ∃ k h, u.store.root? (.binding f.act k) = some h ∧ ∃ t ∈ h.places, t.covers (Place.binding a n) = true :=
  ⟨k, _, found, Place.binding a n, List.mem_cons_self, ov_covers_refl _⟩

private theorem every_name {N : String → Prop} (all : ∀ n, N n) (g : SourceFn) (pos : SPos) : PointNames N g pos :=
  ⟨fun _ _ _ _ => all _, fun _ _ _ => all _, fun _ _ => all _, fun _ _ _ => all _, fun _ _ _ _ _ _ => all _⟩

private theorem names_more {N M : String → Prop} (more : ∀ n, N n → M n) {g : SourceFn} {pos : SPos}
    (h : PointNames N g pos) : PointNames M g pos :=
  ⟨fun pi info e he => more _ (h.scope pi info e he), fun phase n hn => more _ (h.point phase n hn),
    fun x hx => more _ (h.here x hx), fun x k hx => more _ (h.block x k hx),
    fun pi info kind q x found => more _ (h.init pi info kind q x found)⟩

private theorem stands {g : SourceFn} {p : SPos} {pi : PosInfo} (info : posInfo g p = some pi) :
    ∃ t, stmtAt g.body p = some t := by
  unfold posInfo at info
  obtain ⟨t, at_, _⟩ := Option.map_eq_some_iff.mp info
  exact ⟨t, at_⟩

section Points

variable {c : SiteCode} {σ : StateSetting} {sp : SourceStateParams σ} {bound : List (String × Owned)}

/-- **At each point of an execution in order the names a row uses and the values
its point holds lead to places that fit its frame.** -/
theorem supplied (reads : StateReading c.base.source c.base.params sp bound) (formed : SitesFormed c)
    (good : c.Good f.point) (at_ : ∀ w, f.point.inside = some w → Placed c f.act w) (holds : Holds c u f from_) :
    Supplied c (Fit u f (Home f) from_) (Reachable f) f.point f.act := by
  have plain : f.point.inside = none → ∀ n, Reachable f n := fun none_ n w is => by
    rw [none_] at is
    cases is
  have of_source : ∀ {name : String} {g : SourceFn}, c.base.source.fn? name = some g → g ∈ c.base.source.fns :=
    fun found => List.mem_of_find?_eq_some found
  -- The names at a position below the region of the member the frame is.
  have within : ∀ w, f.point.inside = some w → ∀ g, c.base.source.fn? w.fn = some g → ∀ p, w.region <+: p →
      (∃ t, stmtAt g.body p = some t) → PointNames (Reachable f) g p := by
    intro w inside g fn p under ⟨t, there⟩
    obtain ⟨g', q, S, fn', region, reached⟩ := at_ w inside
    cases fn'.symm.trans fn
    refine names_more (fun n inner w' is => ?_) (region_names reads (of_source fn) region under there)
    cases inside.symm.trans is
    exact reached n inner
  -- A name the construct table makes for itself.
  have made : ∀ n, (∀ g ∈ c.base.source.fns, ∀ R S, Inner g R S n) → Reachable f n := by
    intro n inner w inside
    obtain ⟨g, _, _, fn, _, reached⟩ := at_ w inside
    exact reached n (inner g (of_source fn) _ _)
  have site_fn : ∀ {s : SourceSite}, c.siteAt f.point = some s → s.fn = f.point.fn ∧ s.first = f.point.pos := by
    intro s site
    have h := List.find?_some site
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have members : ∀ s, c.siteAt f.point = some s → ∀ g p pi, c.base.source.fn? s.fn = some g →
      s.form = .run ∧ p ∈ s.positions ∨ p = s.first → posInfo g p = some pi → PointNames (Reachable f) g p := by
    intro s site g p pi fn member info
    cases inside : f.point.inside with
    | none => exact every_name (plain inside) g p
    | some w =>
      obtain ⟨_, same, under⟩ := (launching site good).inside w inside
      refine within w inside g (by rw [← same, ← (site_fn site).1]; exact fn) p ?_ (stands info)
      rcases member with ⟨form, mem⟩ | rfl
      · exact run_under site good form inside mem
      · rw [(site_fn site).2]
        exact under
  exact {
    under := fun {p} s fit => fit.less (q := ⟨p.root, p.path ++ s⟩) (ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩)
    state := fun o => ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq), fun _ eq => (by cases eq),
      fun _ eq => (by cases eq)⟩
    constant := fun x => ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq), fun _ eq => (by cases eq),
      fun _ eq => (by cases eq)⟩
    homed := by
      intro n reached
      refine fit_binding ?_ fun own => own
      cases inside : f.point.inside with
      | none => exact .inl rfl
      | some w =>
        rcases reached w inside with own | outer
        · exact .inl own
        · exact .inr (ref_near (holds.outer w inside n _ outer))
    hidden := fun x pos => made _ fun g hg _ _ => inner_hidden reads hg x pos
    slot := fun i => made _ fun g hg _ _ => inner_slot reads hg i
    displaced := made _ fun g hg _ _ => inner_displaced reads hg
    point := by
      intro phase g pi fn info
      cases inside : f.point.inside with
      | none => exact every_name (plain inside) g _
      | some w =>
        have near : c.InMember w f.point := by
          unfold SiteCode.Good at good
          cases role : f.point.caller with
          | none => simp [SourcePt.inside, role] at inside
          | some r =>
            cases r with
            | call _ => simp [SourcePt.inside, role] at inside
            | member v =>
              simp only [SourcePt.inside, role, Option.some.injEq] at inside
              subst inside
              simp only [role] at good
              exact (good.2 (phase v role)).2
            | launch range refs v =>
              simp only [SourcePt.inside, role] at inside
              simp only [role] at good
              exact (good.2.2 w inside).1
        exact within w inside g (near.2.1.symm.trans fn) _ near.2.2 (stands info)
    members := members
    used := by
      intro s site form g fn n hn
      cases all : s.positions with
      | nil =>
        rw [all] at hn
        cases hn
      | cons p ps =>
        rw [all] at hn
        have mem : p ∈ s.positions := by rw [all]; exact List.mem_cons_self
        have run : c.inRun s.fn p = true := by
          refine List.any_eq_true.mpr ⟨s, List.mem_of_find?_eq_some site, ?_⟩
          simp [form, mem]
        obtain ⟨pi, info⟩ := run_stands formed _ _ _ fn run
        exact used_names (members s site g p pi fn (.inl ⟨form, mem⟩) info) info n hn
    cells := by
      intro s site x hx
      cases inside : f.point.inside with
      | none => exact plain inside _
      | some w =>
        obtain ⟨g, m, q, t, fn, hm, low, there, e, he, is⟩ := cells_scope hx
        obtain ⟨_, same, under⟩ := (launching site good).inside w inside
        have below : w.region <+: q := by
          refine List.IsPrefix.trans ?_ low
          unfold SourceSite.solo at hm
          split at hm
          · rename_i form
            obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hm
            exact run_under site good form inside mem
          · obtain rfl := List.mem_singleton.mp hm
            show w.region <+: s.first ++ [0]
            rw [(site_fn site).2]
            exact under.trans (List.prefix_append _ _)
        have names := within w inside g (by rw [← same, ← (site_fn site).1]; exact fn) q below ⟨t, there⟩
        rw [← is]
        cases info : posInfo g q with
        | none => simp [posInfo, there] at info
        | some pi =>
          have scope : pi.scope = scopeAt g q := by
            unfold posInfo at info
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
            rfl
          exact names.scope pi info e (by rw [scope]; exact he)
    saved := by
      intro e he
      exact holds.grounds.values (p := Place.binding (homeIn f.point.inside f.act e.1) e.1) rfl (holds.taken e he)
        (holds.saved e he)
    moved := by
      intro w role h within_ p hp
      have inside : f.point.inside = some w := by simp only [SourcePt.inside, role]
      have fit := within_ p hp
      show Fit u f (Home f) from_ (w.place f.act p)
      rw [place_same inside fit]
      exact fit
    back := by
      intro w role n bound _
      have inside : f.point.inside = some w := by simp only [SourcePt.inside, role]
      have kept : Home f n := by
        unfold Home homeIn
        rw [inside]
        show w.home f.act n = f.act
        unfold MemberAt.home MemberAt.keeps
        rw [List.contains_iff_mem.mpr bound, Bool.or_true]
        rfl
      refine ⟨fit_binding (.inl rfl) fun _ => kept, fit_binding ?_ fun _ => kept⟩
      unfold MemberAt.owner
      cases look : w.outer.lookup n with
      | none => exact .inl rfl
      | some d => exact .inr (ref_near (holds.outer w inside n d (StateProof.mem_of_lookup _ look)))
    call := by
      intro a role first g pi fn info x listed
      refine fit_binding (.inr (ref_near (holds.call a role first g pi fn info x listed))) fun _ => ?_
      unfold Home
      have none_ : f.point.inside = none := by simp only [SourcePt.inside, role]
      rw [none_]
      rfl }

/-- **The guard of an atomic statement outside any member reads at places that
fit its frame.** -/
theorem header_fits (fns : SourceNames.Fns c.base.source) (plain : f.point.caller = none) (vs : List Held) :
    TestReach (Fit u f (Home f) from_) ((c.headerAt f.point f.act).test vs) := by
  have home : ∀ n, Home f n := fun n => by
    unfold Home
    rw [show f.point.inside = none by simp only [SourcePt.inside, plain]]
    rfl
  refine headerAt_reach (N := fun _ => True) fns
    { under := fun {p} s fit => fit.less (q := ⟨p.root, p.path ++ s⟩) (ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩)
      own := ?_
      state := fun o => ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq), fun _ eq => (by cases eq),
        fun _ eq => (by cases eq)⟩
      constant := fun x => ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq), fun _ eq => (by cases eq),
        fun _ eq => (by cases eq)⟩
      hidden := fun _ _ => trivial
      slot := fun _ => trivial
      displaced := trivial }
    (fun g _ _ _ => every_name (fun _ => trivial) g _) (fun w is => by rw [plain] at is; cases is) vs
  intro n _
  exact fit_binding (.inl rfl) fun _ => home n

end Points

#print axioms placed
#print axioms supplied
#print axioms header_fits

end Kernel.FittingRows
