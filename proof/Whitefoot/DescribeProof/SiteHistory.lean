module

public import Whitefoot.DescribeProof.History
public import Whitefoot.ConcurrencyProof.PlacesAbove

/-!
# A member's end ends no reference of the activation that reached the site (part L8, #2024)

Each reference an execution's trace binds to a binding of an activation
selects bindings of activations above its origin, and so does its range's base
and each selecting key set (`bound_along`, from `Lineage.Kind` and `Lineage.Handed`). A member's
activation is of an origin below that of the activation that reached the site,
so the bindings that leave scope with it are none of those, and the trace
counts every reference of that activation as it did (`valid_end`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteHistory

open Lineage

/-- What an event binds to a binding of an activation is above its origin. -/
def BoundAbove (e : Event) : Prop :=
  ∀ r ts b, e.kind = .refBind r ts b → ∀ (a : ActId) (name : String), r = .binding a name →
    ∀ p ∈ ts ++ b.places, Local a.1 p

theorem kind_above {N : StrandId → Prop} {o : StrandId} {ids : List StrandId} {e : Event}
    (h : Lineage.Kind N o ids e.kind) : BoundAbove e := by
  intro r ts b kind a name eq p hp
  rw [kind] at h
  have h : ∀ (a : ActId) (name : String), r = .binding a name →
      (a.1 = o ∨ (∃ i, a.1 = o ++ [i]) ∧ N a.1) ∧ ∀ p ∈ ts ++ b.places, Local a.1 p := h
  exact (h a name eq).2 p hp

variable {C P : Type} [Code C P] {c : C} {env : Env} {m last : Machine P}

/-- Every reference the trace of an execution binds is above its holder's
origin. -/
theorem bound_along (rows : RowsStayLocalIn c env last) (reach : Reaches c env (Machine.start c) m) :
    Reaches c env m last → ∀ e ∈ m.trace.toList, BoundAbove e := by
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine P => Reaches c env m last → ∀ e ∈ m.trace.toList, BoundAbove e) ?_ ?_ reach
  · intro _ e he r ts b kind a name eq p hp a' name' root
    obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨x, v, us, arg, targets, k⟩⟩ := Machine.start_event he
    · rw [k] at kind
      cases kind
    · rw [k] at kind
      cases kind
    · rw [k] at kind
      cases kind
      have admits : (Code.entryStart (P := P) c).admits p.root := by
        refine (Code.entryStart_formed (P := P) c).refs _ arg p ?_
        rcases List.mem_append.mp hp with hp | hp
        · exact .inl (by show p ∈ v.targets.getD []; rw [targets]; exact hp)
        · exact .inr hp
      rw [(EntryStart.admits_binding admits root).1]
      exact List.nil_prefix
  · intro a b src before ih step rest e he
    obtain ⟨places, tended⟩ := (PlacesAbove.along rows before (.step _ _ _ _ step rest)).1
    obtain ⟨_, ids, made, _⟩ := PlacesAbove.one rows before places tended step rest
    rcases StrandOrder.mem_old_or_new (prefix_of_reaches before (.step _ _ _ _ step (.refl _))) he with h | h
    · exact ih (.step _ _ _ _ step rest) e h
    · rcases made.events h with ordinary | ⟨act, x, ts, support, bind, _, targets, _⟩
      · exact kind_above ordinary
      · intro r us base kind a name eq
        rw [bind] at kind
        cases kind
        cases eq
        exact targets

private theorem last_reversed {r : Root} {i : Nat} {ts : List Place} {b : RefSupport} : ∀ l : List Event,
    lastBind l.reverse.toArray r = some (i, ts, b) → ∃ e ∈ l, e.kind = .refBind r ts b
  | [], h => by simp [lastBind] at h
  | e :: l, h => by
    have whole : (e :: l).reverse.toArray = l.reverse.toArray.push e := by simp
    rw [whole, Creation.last_push] at h
    have older : lastBind l.reverse.toArray r = some (i, ts, b) → ∃ x ∈ e :: l, x.kind = .refBind r ts b :=
      fun h => by
        obtain ⟨x, hx, kind⟩ := last_reversed l h
        exact ⟨x, List.mem_cons_of_mem _ hx, kind⟩
    split at h
    · rename_i q us s kind
      split at h
      · rename_i same
        obtain rfl := beq_iff_eq.mp same
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨e, List.mem_cons_self, kind⟩
      · exact older h
    · exact older h

/-- The last reference a trace has for a root is one of its events. -/
theorem last_event {t : History} {r : Root} {i : Nat} {ts : List Place} {b : RefSupport}
    (h : lastBind t r = some (i, ts, b)) : ∃ e ∈ t.toList, e.kind = .refBind r ts b := by
  obtain ⟨e, he, kind⟩ := last_reversed (r := r) (i := i) (ts := ts) (b := b) t.toList.reverse (by simpa using h)
  exact ⟨e, List.mem_reverse.mp he, kind⟩

/-- The end of the scope of bindings of activations not above an activation's
origin leaves every reference it holds as valid as it was. -/
theorem valid_end {t : History} (bound : ∀ e ∈ t.toList, BoundAbove e) {e : Event} {roots : List Root}
    (kind : e.kind = .scopeEnd roots) {act : ActId}
    (apart : ∀ r ∈ roots, ∃ (a : ActId) (x : String), r = .binding a x ∧ ¬ a.1 <+: act.1) (name : String) :
    refValid (t.push e) (.binding act name) = refValid t (.binding act name) := by
  have quiet : OtherSteps.Unbinding e := fun _ _ _ h => by rw [kind] at h; cases h
  have same : lastBind (t.push e) (.binding act name) = lastBind t (.binding act name) :=
    OtherSteps.last_unbinding quiet
  rw [Bool.eq_iff_iff]
  refine ⟨valid_before same, fun valid => ?_⟩
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  obtain ⟨x, hx, bind⟩ := last_event last
  have above : ∀ p ∈ ts ++ base.places, Local act.1 p := bound x hx _ _ _ bind _ _ rfl
  have out : ∀ p ∈ ts ++ base.places, ∀ r ∈ roots, (p.root == r) = false := by
    intro p hp r hr
    obtain ⟨a, y, rfl, far⟩ := apart r hr
    exact beq_eq_false_iff_ne.mpr fun eq => far (above p hp a y eq)
  refine Creation.valid_push last valid e same (fun ev is => ?_)
    (Creation.completes_none fun o ends => by rw [kind] at ends; cases ends)
  have event : ev = .scopeEnd roots := by
    unfold invEvOf at is
    rw [kind] at is
    exact (Option.some.inj is).symm
  subst event
  refine ⟨?_, ?_, ?_⟩
  · refine List.any_eq_false.mpr fun p hp ends => ?_
    obtain ⟨r, hr, at_⟩ := List.any_eq_true.mp (show roots.any (machineRel.rootIs p) = true from ends)
    have no := out p (List.mem_append_left _ hp) r hr
    exact absurd (show (p.root == r) = true from at_) (by rw [no]; decide)
  · refine List.any_eq_false.mpr fun p hp ends => ?_
    obtain ⟨r, hr, at_⟩ := List.any_eq_true.mp (show roots.any (rangePathRel.rootIs p) = true from ends)
    have no := out p (List.mem_append_right _ hp) r hr
    exact absurd (show (p.root == r) = true from at_) (by rw [no]; decide)
  · refine Bool.eq_false_iff.mpr fun has => ?_
    obtain ⟨a, y, eq, far⟩ := apart _ (List.contains_iff_mem.mp has)
    cases eq
    exact far (List.prefix_refl _)

/-- The end of no binding changes nothing. -/
theorem valid_nothing {t : History} {e : Event} (kind : e.kind = .scopeEnd []) (r : Root) :
    refValid (t.push e) r = refValid t r := by
  have quiet : OtherSteps.Unbinding e := fun _ _ _ h => by rw [kind] at h; cases h
  have same : lastBind (t.push e) r = lastBind t r := OtherSteps.last_unbinding quiet
  rw [Bool.eq_iff_iff]
  refine ⟨valid_before same, fun valid => ?_⟩
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  refine Creation.valid_push last valid e same (fun ev is => ?_)
    (Creation.completes_none fun o ends => by rw [kind] at ends; cases ends)
  have event : ev = .scopeEnd [] := by
    unfold invEvOf at is
    rw [kind] at is
    exact (Option.some.inj is).symm
  subst event
  exact ⟨List.any_eq_false.mpr fun _ _ ends => (by cases ends),
    List.any_eq_false.mpr fun _ _ ends => (by cases ends), rfl⟩

/-- What the end of an activation records: nothing, or the end of bindings of
it. -/
theorem activationEnd_cases (m : Machine P) (act : ActId) :
    activationEnd m act = [] ∨ ∃ roots, activationEnd m act = [.scopeEnd roots] ∧
      ∀ r ∈ roots, ∃ x, r = Root.binding act x := by
  have named : ∀ r ∈ (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r),
      ∃ name, r = Root.binding act name := by
    intro r hr
    obtain ⟨⟨root, held⟩, _, eq⟩ := List.mem_filterMap.mp (List.mem_filter.mp hr).1
    cases root <;> simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, rfl⟩
  unfold activationEnd
  generalize (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = rs at named
  cases rs with
  | nil => exact .inl rfl
  | cons x xs => exact .inr ⟨x :: xs, rfl, named⟩

end SiteHistory
end DescribeProof
end Kernel
