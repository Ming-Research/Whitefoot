module

public import Whitefoot.DescribeProof.MemberRunSlots

/-!
# Reading roots across a run installation

For an installation without a new running exchange, even a missing binding
is compared at its old physical slot. A nonbinding root is fixed by every
exchange and cannot hold a reference. These cases need no information about
the scope of the first statement.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameStep

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
  {f g : Frame SourcePt} {x : Strand SourcePt} {fs : Frames} {site : SourceSite}
  {fn : SourceFn} {es : Launch.Entries SourcePt} {next : SourcePt}

theorem RunTurn.sites (turn : RunTurn b env m u s f g x fs site fn es next) :
    b.code.sites.isEmpty = false := by
  have mem : site ∈ b.code.sites := List.mem_of_find?_eq_some turn.atSite
  cases eq : b.code.sites with
  | nil => rw [eq] at mem; cases mem
  | cons _ _ => rfl

theorem RunTurn.oldRoot (turn : RunTurn b env m u s f g x fs site fn es next)
    (reach : Reaches b env (Machine.start b) m) (h : Located b.code m) {q : Root}
    (bound : ∀ a n, q = .binding a n → Allocated m a) :
    u.store.root? q = m.store.root? q :=
  installedRoot h (from_ := .strand x.id) turn.step
    (Launch.orderedLaunch (Launch.reachedValid reach) turn.running turn.choice turn.step).1 bound

theorem RunTurn.noExchange (turn : RunTurn b env m u s f g x fs site fn es next)
    (reach : Reaches b env (Machine.start b) m) (h : Located b.code m)
    (same : u.running = m.running) {r : Root} (bound : ∀ a n, r = .binding a n → Allocated m a) :
    (u.asStatements b.code).store.root? r = (m.asStatements b.code).store.root? r := by
  obtain ⟨q, eq⟩ := runningPreimage m.running r
  have old : ∀ a n, q = .binding a n → Allocated m a := by
    rintro a n rfl
    by_cases live : a ∈ m.store.acts
    · exact h.inv.inv.acts _ live
    exact bound a n (eq.symm.trans (h.absent live n))
  exact viewedRoot turn.sites eq (by rw [same]; exact eq) (turn.oldRoot reach h old)
    (fun _ _ _ _ => by rw [same])

private theorem fixedRoot (xs : Members) {q : Root} (plain : ∀ a n, q ≠ .binding a n) :
    viewNames xs q = q := by
  have names := viewNames_rootMap xs
  cases q with
  | binding a n => exact False.elim (plain a n rfl)
  | state o => exact names.state o
  | constant x => exact names.constant x
  | frozen o => exact names.frozen o
  | word o => exact names.word o

theorem RunTurn.nonbinding (turn : RunTurn b env m u s f g x fs site fn es next)
    (reach : Reaches b env (Machine.start b) m) (h : Located b.code m)
    (rows : RowsStayLocalIn b env m) {r : Root} (plain : ∀ a n, r ≠ .binding a n) :
    (u.asStatements b.code).store.root? r = (m.asStatements b.code).store.root? r := by
  refine viewedRoot turn.sites (fixedRoot m.running plain) (fixedRoot u.running plain)
    (turn.oldRoot reach h fun a n eq => False.elim (plain a n eq)) ?_
  intro v get t mem
  obtain ⟨p, hp, _⟩ := MemberInputs.namedPlace mem
  obtain ⟨a, n, eq⟩ := (FrameReach.refs_reaches rows reach).plain r v get
    (fun empty => by rw [empty] at hp; cases hp)
  exact False.elim (plain a n eq)

variable {j : Nat} {e : SourcePt × Launch.Args} {w : MemberAt}

def childAct (m : Machine SourcePt) (g : Frame SourcePt) (j : Nat) : ActId :=
  (g.origin ++ [(m.counts g.origin).started + j], 0)

/-- If a target is in the family being exchanged, its name must still be
inherited. Other old targets are untouched, even on the same strand. -/
theorem RunTurn.target (turn : RunTurn b env m u s f g x fs site fn es next)
    (h : Located b.code m) (post : Located b.code u) (reach : Reaches b env (Machine.start b) m)
    (index : es[j]? = some e) (inside : e.1.inside = some w)
    (base : w.base = reaching g.point.inside g.act) (member : (childAct m g j, w) ∈ u.running)
    {t : Root} (bound : ∀ a n, t = .binding a n → Allocated m a)
    (inherited : ∀ a n, t = .binding a n → (a = w.base ∨ a = homeIn g.point.inside g.act n) →
      w.keeps n = false ∧ w.seen.lookup n = some (homeIn g.point.inside g.act n)) :
    viewNames u.running t = viewNames m.running t := by
  obtain ⟨before, after⟩ := turn.exchanges h post base member
  rw [after, before, Function.comp_apply, Function.comp_apply]
  apply congrArg
  cases t with
  | binding a n =>
    have launch := (Launch.orderedLaunch (Launch.reachedValid reach) turn.running turn.choice turn.step).1
    have fresh := launch.entry j e index
    have off : a ≠ childAct m g j := by
      intro eq
      subst a
      exact ((stepAt_rel h.inv.inv (src := .strand x.id) turn.step).numbered _ fresh.2.2.1).elim
        fresh.2.1 (fun no => no (bound _ n rfl))
    have home : w.home (childAct m g j) n = homeIn g.point.inside g.act n ∨
        w.home (childAct m g j) n = childAct m g j := by
      obtain ⟨_, _, p, _, pi, _, eq⟩ := turn.arguments index inside
      exact (MemberInputs.home (own := childAct m g j)
        (show w.seen = seenNames g.point.inside g.act (namesOutside fn p pi.here) by rw [eq]; rfl) n).elim Or.inr Or.inl
    by_cases hit : a = w.base ∨ a = homeIn g.point.inside g.act n
    · obtain ⟨keeps, seen⟩ := inherited a n rfl hit
      simp [MemberAt.exchange, swapOwner, MemberAt.home, keeps, seen]
    · have away : a ≠ w.base := fun eq => hit (.inl eq)
      have other : a ≠ homeIn g.point.inside g.act n := fun eq => hit (.inr eq)
      have ne : a ≠ w.home (childAct m g j) n :=
        fun eq => home.elim (fun old => other (eq.trans old)) (fun new => off (eq.trans new))
      simp only [MemberAt.exchange, swapOwner, ite_eq_right away, ite_eq_right ne, ite_eq_right other]
  | _ => rfl

/-- A binding at the reaching activation can be read from a different
physical slot. The slot test concerns the name itself. The last condition
concerns only references into this family carried by its value. -/
theorem RunTurn.baseRoot (turn : RunTurn b env m u s f g x fs site fn es next)
    (h : Located b.code m) (post : Located b.code u) (reach : Reaches b env (Machine.start b) m)
    (copies : Copies.All m) (allocated : TargetsAllocated m)
    (index : es[j]? = some e) (inside : e.1.inside = some w)
    (base : w.base = reaching g.point.inside g.act) (member : (childAct m g j, w) ∈ u.running)
    (n : String)
    (source : n ∈ g.point.refs.map Prod.fst ∨
      (w.seen.lookup n = some (homeIn g.point.inside g.act n) ∧ n ∉ w.bound) ∨
      ((∀ z, "%arg." ++ z ≠ n) ∧ m.store.root? (.binding (homeIn g.point.inside g.act n) n) = none))
    (targets : ∀ v, m.store.root? (.binding (homeIn g.point.inside g.act n) n) = some v →
      ∀ a name, .binding a name ∈ v.rootsNamed → (a = w.base ∨ a = homeIn g.point.inside g.act name) →
        w.keeps name = false ∧ w.seen.lookup name = some (homeIn g.point.inside g.act name)) :
    (u.asStatements b.code).store.root? (.binding w.base n) =
      (m.asStatements b.code).store.root? (.binding w.base n) := by
  obtain ⟨xs, ys, split⟩ := List.append_of_mem member
  have place := MemberSelections.home split (post.apart split) n
  simp only [MemberAt.place, Place.binding, ↓reduceIte] at place
  have before := turn.oldHome h n
  rw [← base] at before
  refine viewedRoot turn.sites before (congrArg Place.root place)
    (turn.slot reach h copies index inside n source) ?_
  intro v get t mem
  apply turn.target h post reach index inside base member
  · rintro a name rfl
    exact allocated _ v get a name mem
  · rintro a name rfl
    exact targets v get a name mem

theorem Located.mapsFamily {c : SiteCode} (h : Located c m) {a d base : ActId} {n name : String}
    (family : Family m base d) (eq : viewNames m.running (.binding d name) = .binding a n) :
    Family m base a := by
  suffices ∀ zs : Members, zs ⊆ m.running → ∀ b, Family m base b →
      viewNames zs (.binding b name) = .binding a n → Family m base a from
    this _ (List.Subset.refl _) d family eq
  intro zs
  induction zs with
  | nil =>
    intro _ b old same
    change Root.binding b name = .binding a n at same
    cases same
    exact old
  | cons z zs ih =>
    intro sub b old same
    have tail : zs ⊆ m.running := fun _ hz => sub (List.mem_cons_of_mem _ hz)
    obtain ⟨here, homes⟩ := h.family (sub List.mem_cons_self)
    simp only [viewNames, Function.comp_apply, MemberAt.exchange, swapOwner] at same
    split at same
    · rename_i hit
      have e := h.unique (hit ▸ old : Family m base z.2.base) here
      exact ih tail _ (e.symm ▸ homes name) same
    · split at same
      · rename_i hit
        have e := h.unique old (hit.symm ▸ homes name : Family m z.2.base b)
        have kept : Family m base z.2.base := by rw [e]; exact here
        exact ih tail _ kept same
      · exact ih tail _ old same

/-- An external slot can itself hold a reference. Check the physical
slot and all of its support against the family changing names. -/
theorem RunTurn.externalRoot (allocated : TargetsAllocated m) (turn : RunTurn b env m u s f g x fs site fn es next)
    (h : Located b.code m) (post : Located b.code u) (reach : Reaches b env (Machine.start b) m)
    (index : es[j]? = some e) (inside : e.1.inside = some w)
    (base : w.base = reaching g.point.inside g.act) (member : (childAct m g j, w) ∈ u.running)
    {a : ActId} (n : String) (bound : Allocated m a) (outside : ¬ Family m w.base a)
    (apart : ∀ q, viewNames m.running q = .binding a n →
      ∀ v, m.store.root? q = some v → ∀ d name, .binding d name ∈ v.rootsNamed → ¬ Family m w.base d) :
    (u.asStatements b.code).store.root? (.binding a n) =
      (m.asStatements b.code).store.root? (.binding a n) := by
  obtain ⟨q, eq⟩ := runningPreimage m.running (.binding a n)
  have old : ∀ d name, q = .binding d name → Allocated m d := by
    rintro d name rfl
    by_cases live : d ∈ m.store.acts
    · exact h.inv.inv.acts _ live
    have same := (Root.binding.inj ((h.absent live name).symm.trans eq)).1
    exact same.symm ▸ bound
  have stays : ∀ t, (∀ d name, t = Root.binding d name → ¬ Family m w.base d) →
      (∀ d name, t = Root.binding d name → Allocated m d) →
      viewNames u.running t = viewNames m.running t := by
    intro t away numbered
    refine turn.target h post reach index inside base member numbered ?_
    rintro d name rfl hit
    have hx := List.mem_of_find?_eq_some turn.running.lookup
    have top : g ∈ x.frames := by rw [turn.running.frames]; exact List.mem_cons_self
    have loc := locations (h.stack x hx) top
    exfalso
    apply away d name rfl
    rw [base]
    rcases hit with dbase | dhome
    · rw [dbase, base]
      exact ⟨x, hx, loc.1⟩
    · rw [dhome]
      exact ⟨x, hx, (loc.2 name).base⟩
  have stay : viewNames u.running q = viewNames m.running q := by
    refine stays q ?_ old
    rintro d name rfl family
    exact outside (h.mapsFamily family eq)
  refine viewedRoot turn.sites eq (stay.trans eq) (turn.oldRoot reach h old) ?_
  intro v get t mem
  apply stays
  · rintro d name rfl
    exact apart q eq v get d name mem
  · rintro d name rfl
    exact allocated q v get d name mem

#print axioms RunTurn.baseRoot
#print axioms RunTurn.externalRoot

#print axioms RunTurn.noExchange
#print axioms RunTurn.nonbinding
#print axioms RunTurn.target

end Kernel.DescribeProof.MemberStacks
