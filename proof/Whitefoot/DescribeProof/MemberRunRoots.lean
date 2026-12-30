import Whitefoot.DescribeProof.MemberRunSlots

/-!
# Reading roots across a run installation

For an installation without a new running exchange, even a missing binding
is compared at its old physical slot. A nonbinding root is fixed by every
exchange and cannot hold a reference. These cases need no information about
the scope of the first statement.
-/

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

#print axioms RunTurn.noExchange
#print axioms RunTurn.nonbinding
#print axioms RunTurn.target

end Kernel.DescribeProof.MemberStacks
