module

public import Whitefoot.FrozenBorrow
public import Whitefoot.ConcurrencyProof.HandleOrder

/-! # The route of a borrowed operand at its row [EXEC-4]

What the source's reading of one operand gives the order proofs: the route is
anchored in the machine before the row, and each state on it was opened by a
statement that has not ended.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

open HandleOrder

variable {P : Type} {o : ObjId} {ls : List Link}

theorem Source.anchored {ctx : Context P} {es store p route}
    (source : Source ctx es store p route o) (res : Resources ctx.machine) :
    Anchored ctx.machine (route.links o) o :=
  ⟨source.chain.1, fun l hl =>
    ⟨(source.chain.2 l hl).1, live_of_root (source.allLive res l hl)⟩⟩

/-- A route starts at a handle in a binding or a state. -/
theorem Chain.outer {ls : List Link} {o : ObjId} (chain : Chain ls o) :
    ∃ l ∈ ls, (∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u := by
  induction chain with
  | first l root => exact ⟨l, List.mem_cons_self, root⟩
  | inner _ _ _ ih => exact ih.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem Protected.anchored {m : Machine P} {store h loan}
    (safe : Protected m store h loan) (res : Resources m) {idx : Nat} {dep : Dependency}
    (occ : loan.others[idx]? = some dep) :
    ∃ u, dep.place.root = .frozen u ∧ Anchored m dep.links u := by
  have mem := List.mem_of_getElem? occ
  obtain ⟨⟨u, root, chain⟩, _, _, _, look⟩ := safe.dependencies dep mem
  exact ⟨u, root, chain, fun l hl => ⟨(look l hl).2.1, live_of_root (safe.live res mem hl)⟩⟩

/-- New crossings retain the original occurrence and its binding
ordinal. The object selected there need not be the one read last. -/
def Route.inherited : Route → ObjId → Option (Loan × ObjId × Nat)
  | .direct _, _ => none
  | .borrowed _ loan bound, u => some (loan, u, bound)
  | .nested parent u _, _ => parent.inherited u

theorem Route.inherited_links {route : Route} {loan u bound}
    (via : route.inherited o = some (loan, u, bound)) :
    ∀ l ∈ loan.links, l ∈ route.links o := by
  induction route generalizing o with
  | direct => cases via
  | borrowed =>
    simp only [Route.inherited, Option.some.injEq, Prod.mk.injEq] at via
    obtain ⟨rfl, rfl, rfl⟩ := via
    exact fun _ mem => mem
  | nested _ _ _ ih => exact fun l mem => List.mem_cons_of_mem _ (ih via l mem)

theorem Route.inherited_safe {route : Route} {loan u bound}
    {m : Machine P} {s h} (via : route.inherited o = some (loan, u, bound))
    (safe : route.protectedAt m s h) : Protected m s h loan := by
  induction route generalizing o with
  | direct => cases via
  | borrowed =>
    simp only [Route.inherited, Option.some.injEq, Prod.mk.injEq] at via
    obtain ⟨rfl, rfl, rfl⟩ := via
    exact safe
  | nested _ _ _ ih => exact ih via safe

/-- Return the inherited route at the final prefix, including edits
after the last containing handle was read. -/
theorem Source.inherited {ctx : Context P} {es store p route loan u bound}
    (source : Source ctx es store p route o)
    (via : route.inherited o = some (loan, u, bound)) :
    loan.formedAt u ∧ loan.since ≤ bound ∧ Retained loan store (history ctx es) ∧
      Protected ctx.machine store (history ctx es) loan := by
  induction source with
  | direct => cases via
  | borrowed _ _ formed binding _ kept _ safe _ =>
    simp only [Route.inherited, Option.some.injEq, Prod.mk.injEq] at via
    obtain ⟨rfl, rfl, rfl⟩ := via
    exact ⟨formed, binding.2.2.2.1, kept, safe⟩
  | @nested es s p parent v r obj read _ safe kept intact _ _ ih =>
    have previous : parent.inherited v = some (loan, u, bound) := via
    obtain ⟨formed, le, old, _⟩ := ih previous
    have subset := Route.inherited_links (route := .nested parent v r) (o := obj) via
    refine ⟨formed, le, ?_, Route.inherited_safe previous safe⟩
    obtain ⟨rest, eq⟩ := read.earlier
    let tail := (.access r.access none :: rest : List RowEvent).map fun e =>
      ({ strand := ctx.strand.id, kind := e.toEvKind, origin := ctx.machine.originOf ctx.strand.id } : Event)
    have split : history ctx es = history ctx r.prior ++ tail.toArray := by
      rw [eq]
      apply Array.ext'
      simp only [history, Array.toList_append, List.map_append, List.append_assoc, tail]
    have extra : Intact loan.links tail := by
      rw [split, Array.toList_append, List.toList_toArray, ← Array.length_toList,
        List.drop_left] at intact
      exact fun l hl => intact l (subset l hl)
    rw [split]
    refine old.transfer extra ?_
    intro l hl
    exact Eq.trans (kept l (subset l hl)) (Eq.symm (old.lookup l hl))

/-- The opening recorded by the operand is an actual event before
the row. This says nothing about which strand currently reaches the
state. That requires the frame and holding facts. -/
structure OpenAtSource (m : Machine P) (u : ObjId) (since : Nat) (a : Opening) : Prop where
  earlier : a.index < since
  began : ∃ e, m.trace[a.index]? = some e ∧ e.strand = a.owner ∧ e.kind = .atomicBegin u
  unclosed : ∀ j e, a.index < j → m.trace[j]? = some e → e.strand = a.owner → e.kind ≠ .atomicEnd u

theorem scopeAtSource {ctx : Context P} {es : List RowEvent} {opening : Option Opening}
    {since : Nat} {l : Link} {u : ObjId}
    (scope : inScope ls opening since (history ctx es) = true)
    (mem : l ∈ ls) (state : l.place.root = .state u) :
    ∃ a, opening = some a ∧ OpenAtSource ctx.machine u since a := by
  unfold inScope at scope
  have check := List.all_eq_true.mp scope l mem
  simp only [state] at check
  cases opening with
  | none => cases check
  | some a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at check
    obtain ⟨⟨early, beginAt⟩, openNow⟩ := check
    obtain ⟨e, found, both⟩ := (Option.any_eq_true _ _).mp beginAt
    simp only [Bool.and_eq_true, beq_iff_eq] at both
    have pre : ctx.machine.trace.toList <+: (history ctx es).toList := by
      simp only [history, Array.toList_append]
      exact ⟨_, rfl⟩
    have old : a.index < ctx.machine.trace.size := by
      apply Nat.lt_of_not_ge
      intro after
      rw [← Array.length_toList] at after
      rw [← Array.getElem?_toList, history, Array.toList_append, List.getElem?_append_right after,
        List.toList_toArray] at found
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? found)
      have beginKind := both.2
      cases r <;> cases beginKind
    refine ⟨a, rfl, early, ⟨e, (getElem?_of_prefix pre old).symm.trans found, both⟩, ?_⟩
    intro j d later hd owner ends
    have entry : ((history ctx es).toList.drop (a.index+1))[j-(a.index+1)]? = some d := by
      rw [List.getElem?_drop, Nat.add_sub_of_le later, Array.getElem?_toList]
      exact at_longer pre hd
    have closed : ((history ctx es).toList.drop (a.index+1)).any
        (fun x => x.strand == a.owner && x.kind == .atomicEnd u) = true :=
      List.any_eq_true.mpr ⟨d, List.mem_of_getElem? entry, by simp [owner, ends]⟩
    exact Bool.noConfusion (openNow.symm.trans closed)

/-- Select the opening of this occurrence, even when the operand
also contains other occurrences of the same place. -/
theorem Protected.openings {ctx : Context P} {es : List RowEvent} {store loan}
    (safe : Protected ctx.machine store (history ctx es) loan) :
    (∀ l ∈ loan.links, ∀ u, l.place.root = .state u →
      ∃ a, loan.opening = some a ∧ OpenAtSource ctx.machine u loan.since a) ∧
    (∀ d ∈ loan.others, ∀ l ∈ d.links, ∀ u, l.place.root = .state u →
      ∃ a, d.opening = some a ∧ OpenAtSource ctx.machine u d.since a) :=
  ⟨fun _ mem _ state => scopeAtSource safe.scope mem state,
    fun d hd _ mem _ state => scopeAtSource (safe.dependencies d hd).2.2.1 mem state⟩

end Kernel.FrozenBorrow
