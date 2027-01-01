module

public import Whitefoot.ConcurrencyProof.MemberObjects

/-!
# Who holds a handle of a shared object, and where a strand stands under a member (#1958)

An object with a handle has a holder (`holder`). A strand's atomic statement
is on a shared object (`heldShared`). A step that shares a shared object or
begins a statement on it reads a place above one that holds its handle, and no
such place lies in a frozen value or a word (`selectsPlace`, `heldRoot`). A
strand whose id a member's prefixes is started below the member by members
(`underBelow`), reaches what the member reaches (`withinUnder`), and is
separated from what the member is separated from (`separatedBelow`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberHolders

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects

variable {C P : Type} [Code C P] {c : C} {env : Env} {u m n : Machine P} {src : StepSource}
  {s t w z d : StrandId} {k : MemberKey} {x y : Strand P} {o i : ObjId} {e : Event} {p q : Place}

/-! ## Holders -/

/-- An object with a handle has a holder, where every handle is counted. -/
theorem holder (reach : Reaches c env (Machine.start c) u) (counted : HandlesCountedIn u)
    (runs : u.ended = none) (live : u.liveAt o = true) (counts : HeldLive.Counted u o) :
    ∃ h, u.heldAt o h = true := by
  obtain ⟨ob, found, nz⟩ := counts
  obtain ⟨ob', found', alive⟩ := HandleOrder.there_of_live live
  cases Option.some.inj (found.symm.trans found')
  have count := counted o ob found alive
  have pos : 0 < handlesHeld u o := by omega
  unfold handlesHeld at pos
  by_cases store : 0 < (u.store.roots.flatMap fun x => x.2.handleList).count o
  · obtain ⟨⟨r, h⟩, stored, has⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp store)
    have get : u.store.get? ⟨r, []⟩ = Option.some h :=
      Store.root?_of_mem (reachableWellFormed C P c env u reach).2.1 stored
    obtain ⟨q, _, held⟩ := HandlePlaces.handle_place get has
    exact ⟨_, held⟩
  by_cases results : 0 < ((u.strands.filter fun st => u.joinsLater st.id).flatMap fun st =>
      st.result.toList.flatMap Held.handleList).count o
  · obtain ⟨st, mem, has⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp results)
    obtain ⟨mem, later⟩ := List.mem_filter.mp mem
    refine ⟨.result st.id, ?_⟩
    have look := strand?_of_nodup (strandIds_nodup reach) mem
    cases res : st.result with
    | none => simp [res] at has
    | some v =>
      have has : o ∈ v.handleList := by simpa [res] using has
      simp [Machine.heldAt, later, look, res, has]
  · have none : (if u.endedByHost then 0 else (returnedHandles u.ended).count o) = 0 := by
      simp [runs]
    rw [none] at pos
    have rest : 0 < (u.strands.filter fun st => st.holding.contains o || st.mode.begun o).length := by omega
    obtain ⟨st, mem⟩ := List.exists_mem_of_length_pos rest
    obtain ⟨mem, holds⟩ := List.mem_filter.mp mem
    refine ⟨.statement st.id, ?_⟩
    simp only [Machine.heldAt, strand?_of_nodup (strandIds_nodup reach) mem, Option.any_some]
    exact holds

/-- A place above one that holds a handle holds a value with it. -/
theorem whole (cov : p.covers q = true) (held : u.heldAt o (.place q) = true) :
    ∃ h, u.store.get? p = some h ∧ o ∈ h.handleList := by
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at cov
  obtain ⟨r, d, eq⟩ := cov
  have at_ : u.store.get? q = some (.owned (.handle o)) := of_decide_eq_true held
  have get : u.store.get? ⟨p.root, p.path ++ d⟩ = some (.owned (.handle o)) := by
    rw [eq, ← r]
    exact at_
  rw [StorePut.get?_append] at get
  cases stored : u.store.get? p with
  | none =>
    rw [stored] at get
    cases d <;> simp [StorePut.descend] at get
  | some v =>
    rw [stored] at get
    refine ⟨v, rfl, ?_⟩
    cases d with
    | nil =>
      have eq : v = .owned (.handle o) := by simpa [StorePut.descend] using get
      rw [eq]
      exact List.mem_singleton.mpr rfl
    | cons j d =>
      cases v with
      | ref _ _ => simp [StorePut.descend] at get
      | range _ _ _ => simp [StorePut.descend] at get
      | owned w =>
        simp only [StorePut.descend, Option.map_eq_some_iff] at get
        obtain ⟨v, inner, eq⟩ := get
        cases eq
        exact path_handles inner (List.mem_singleton.mpr rfl)

/-! ## Shared objects -/

/-- Object `o` has a record, and is shared. -/
def OfShared (u : Machine P) (o : ObjId) : Prop := ∃ ob, u.obj? o = some ob ∧ ob.kind = .shared

theorem sharedStep (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (shared : OfShared u o) : OfShared n o := by
  obtain ⟨ob, found, kind⟩ := shared
  have life := ((inv reach).step step).life o
  rw [found] at life
  cases later : n.obj? o with
  | none =>
    rw [later] at life
    exact (show False from life).elim
  | some ob' =>
    rw [later] at life
    exact ⟨ob', later, life.1.trans kind⟩

theorem sharedAlong (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) :
    OfShared u o → OfShared n o := by
  induction path with
  | refl => exact id
  | step a b d src first _ ih => exact fun shared => ih (reach.tail first) (sharedStep reach first shared)

/-- An object that is shared after a step was before it, or has no record. -/
theorem sharedBefore (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (shared : OfShared n o) (there : u.obj? o ≠ none) : OfShared u o := by
  obtain ⟨ob, found, kind⟩ := shared
  have life := ((inv reach).step step).life o
  rw [found] at life
  cases before : u.obj? o with
  | none => exact absurd before there
  | some ob' =>
    rw [before] at life
    exact ⟨ob', before, life.1.symm.trans kind⟩

/-- Every object an atomic statement is on, or has begun on, is shared. -/
theorem heldShared (rows : ∀ v : Machine P, Reaches c env (Machine.start c) v → RowsStayLocalIn c env v)
    (reach : Reaches c env (Machine.start c) u) : ∀ x ∈ u.strands, ∀ o, HeldLive.Holds x o → OfShared u o := by
  have begun {v : Machine P} (reach : Reaches c env (Machine.start c) v) {x : Strand P} (mem : x ∈ v.strands)
      {o : ObjId} (h : x.mode.begun o = true) : OfShared v o := by
    cases mode : x.mode with
    | atomic t h' seen next =>
      have named : o ∈ h'.held t := by
        rw [mode] at h
        exact List.contains_iff_mem.mp h
      obtain ⟨_, m₀, m₁, x₀, f, callers, store, evs, on, look, ran, _⟩ :=
        StepHistory.beganAt reach _ _ _ _ _ _
        (strand?_of_nodup (strandIds_nodup reach) mem) mode
      have id : x₀.id = x.id := StepWalk.found_id look
      have row := (rows v reach).1 m₀ x₀ _ _ _ _ _ (by rw [id]; exact ⟨on.before, m₁, on.step, on.after⟩)
        (List.mem_of_find?_eq_some look) ran.mode ran.owes ran.frames ran.row
      have root : m₀.liveRoot o (.state o) = true := (row.2.2.2.1 o named).2
      refine sharedAlong on.before (.step _ _ _ _ on.step on.after) ?_
      unfold Machine.liveRoot at root
      cases found : m₀.obj? o with
      | none => simp [found] at root
      | some ob =>
        refine ⟨ob, found, ?_⟩
        cases k : ob.kind <;> simp [found, k, ObjKind.root] at root ⊢
    | _ => simp [mode, Mode.begun] at h
  refine reaches_invariant (fun u : Machine P => ∀ x ∈ u.strands, ∀ o, HeldLive.Holds x o → OfShared u o)
    ?_ ?_ reach
  · intro x hx o held
    cases List.mem_singleton.mp hx
    rcases held with h | h
    · exact absurd (show o ∈ ([] : List ObjId) from h) List.not_mem_nil
    · exact Bool.noConfusion (show false = true from h)
  · intro a b src before ih step x hx o holds
    rcases holds with held | h
    · rcases HeldLive.stepRecords step with ⟨x₀, X, look, _, _, fol, all⟩ | same
      · rcases all x hx with was | rfl | born
        · exact sharedStep before step (ih x was o (.inl held))
        · exact sharedStep before step (ih x₀ (List.mem_of_find?_eq_some look) o (fol.held o held))
        · rw [born.holding] at held
          cases held
      · exact sharedStep before step (ih x (same ▸ hx) o (.inl held))
    · exact begun (before.tail step) hx h

theorem holds_shared {h : Held} (shared : OfShared u o) (has : o ∈ h.handleList) :
    u.holdsShared h = true := by
  obtain ⟨ob, found, kind⟩ := shared
  exact List.any_eq_true.mpr ⟨o, has, by simp [found, kind]⟩

/-- No place in a frozen value or a word holds a handle of a shared object. -/
theorem heldRoot (reach : Reaches c env (Machine.start c) u) (frozen : FrozenHoldsNoShared u)
    (shared : OfShared u o) {h : Held} (get : u.store.get? p = some h) (has : o ∈ h.handleList) :
    ¬ ∃ i, p.root = .frozen i ∨ p.root = .word i := by
  intro root
  obtain ⟨w, stored, contains⟩ := Store.handleAtRoot get has
  have none := frozen _ w (Store.root?_of_mem (reachableWellFormed C P c env u reach).2.1 stored) root
  rw [holds_shared shared contains] at none
  cases none

/-- A step that selects a handle of a shared object reads a place above one
that holds it. -/
theorem selectsPlace {kept : ObjId → Prop} {f : Frame P} {source : Place → Prop} (reach : Reaches c env (Machine.start c) u)
    (frozen : FrozenHoldsNoShared u) (shared : OfShared u o) (sel : SelectsHandle kept u.store y f source o) :
    ∃ p q, source p ∧ p.covers q = true ∧ u.heldAt o (.place q) = true := by
  cases sel with
  | selected from' _ get has _ =>
    obtain ⟨q, cov, held⟩ := HandlePlaces.handle_place get has
    exact ⟨_, q, from', cov, held⟩
  | frozen _ _ root get has | field _ _ root get has =>
    exact absurd ⟨_, .inl root⟩ (heldRoot reach frozen shared get has)

/-- An object that a step gives its record was created from the origin the
step runs in. -/
theorem born (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (absent : u.obj? o = none) (there : n.obj? o ≠ none) : o.1 = u.originOf src.concerns :=
  ((objectRootSteps C P c env env u u n src o reach (.refl _) step).2.2.1 absent there).1

/-- A strand that a step joins was started from the origin the step runs
in, and the strand of the step waited to join it. -/
theorem joined (state : Lineage.State c env u u) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (he : e ∈ stepEvents u n) (kind : e.kind = .join w) :
    ∃ x, u.strand? src.concerns = some x ∧ x.pending = [] ∧ x.mode.joins w = true ∧
      Child u (u.originOf src.concerns) w := by
  obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
  rcases StepUses.sources reach step with ⟨s, x, rfl, look, path⟩ | ⟨hs, _, es, tr, each⟩
  · obtain ⟨before, here, _⟩ := StepUses.eventAt path low hj
    have from' := here.src
    rw [kind] at from'
    cases from' with
    | idle _ _ join =>
      obtain ⟨owes, joins⟩ := join w rfl
      refine ⟨x, look, owes, joins, ?_⟩
      cases mode : x.mode with
      | joining ids cells next =>
        have mem : w ∈ ids := List.contains_iff_mem.mp (by simpa [mode, Mode.joins] using joins)
        have origin : u.originOf (StepSource.strand s).concerns = x.origin := by
          show u.originOf s = x.origin
          simp only [Machine.originOf, look]
        rw [origin]
        exact ((state.get look).joining _ _ _ mode).1 w mem
      | _ => simp [mode, Mode.joins] at joins
  · rw [StepCounts.stepEvents_append tr] at he
    exact absurd kind ((each e he).2.2 w)

/-! ## Strands under a member -/

/-- Every strand whose id a member's prefixes is a member. -/
theorem membersUnder (state : Lineage.State c env m m) (mem : (z, k) ∈ m.members) (taken : k.taken = true) :
    ∀ w x, z <+: w → m.strand? w = some x → x.member = true := by
  intro w x pre look
  cases h : x.member with
  | true => rfl
  | false =>
    obtain ⟨st, hz, is⟩ := state.taken z k ⟨mem, taken⟩
    obtain ⟨st', hz', no⟩ := state.contexts x (lookupSelf look) h z ⟨st, hz⟩ (by rw [foundId look]; exact pre)
    rw [Option.some.inj (hz.symm.trans hz'), no] at is
    cases is

/-- A strand whose id that of `z` prefixes is under `z`. -/
theorem underBelow (log : Log m) (present : Present m z)
    (inner : ∀ w x, z <+: w → m.strand? w = some x → x.member = true) :
    ∀ (n : Nat) (w : StrandId) (x : Strand P), w.length < n → m.strand? w = some x → z <+: w → Under m z w
  | 0, _, _, short => by omega
  | n + 1, w, x, short => by
    intro look pre
    by_cases eq : z = w
    · rw [← eq]
      exact .self
    · have is := inner w x pre look
      obtain ⟨o, j, id, own⟩ := log.parent look is
      have sub : z <+: x.starter := by
        rcases lastChild (id ▸ pre) with sub | same
        · exact own.longest z present sub
        · exact absurd (same.trans id.symm) eq
      obtain ⟨_, ne, less⟩ := log.apart look is
      obtain ⟨k, e, b⟩ := log.begun w x look ne
      obtain ⟨y, hy⟩ : Present m x.starter := b.starter is ▸ log.known k e b.here
      exact .member look is (underBelow log present inner n x.starter y (by omega) hy sub)

/-- A strand below `z` that has not completed reaches what `z` was started
within, where none of the strands between holds an object. -/
theorem withinUnder (log : Log u) (tree : Invariants.Tree u)
    (empty : ∀ w x, z <+: w → u.strand? w = some x → x.holding = []) (under : Under u z w) :
    ∀ x, u.strand? w = some x → x.completed = false →
      ∃ st, u.strand? z = some st ∧ x.reach.holding = st.within := by
  have through {x : Strand P} (none : x.holding = []) : x.reach.holding = x.within := by
    simp [Strand.reach, none]
  induction under with
  | self => exact fun x look _ => ⟨x, look, through (empty _ x (Lineage.self z) look)⟩
  | @member t y hy is below ih =>
    intro x look active
    have same : x = y := Option.some.inj (look.symm.trans hy)
    rw [same] at active ⊢
    obtain ⟨p, link⟩ := (tree y (List.mem_of_find?_eq_some hy)).2 is active
    obtain ⟨st, hz, eq⟩ := ih p link.look link.active
    exact ⟨st, hz, (through (empty t y ((Under.member hy is below).pre log) hy)).trans (link.within.trans eq)⟩

/-- What separates a member from a strand separates each strand under the
member from it. -/
theorem separatedBelow (inner : ∀ w x, z <+: w → m.strand? w = some x → x.member = true) (pre : z <+: w)
    (h : Separated m z t) : Separated m w t := by
  rcases h with ⟨d, ne, context, sep⟩ | ⟨v, v', siblings, below, below'⟩
  · refine .inl ⟨d, ne, context, fun iff => sep ⟨fun a => iff.mp (Lineage.chain a pre), fun b => ?_⟩⟩
    rcases List.prefix_or_prefix_of_prefix (iff.mpr b) pre with h | h
    · exact h
    · obtain ⟨y, hy, no⟩ := context
      rw [inner d y h hy] at no
      cases no
  · exact .inr ⟨v, v', siblings, Lineage.chain below pre, below'⟩

end MemberHolders
end Kernel
