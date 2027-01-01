module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.ConcurrencyProof.MemberHandles

/-!
# Frozen objects reached from a place

A loop head's summary `R.**` stands for the places under its anchor and for
those in the frozen values a chain of handles leads to from there [REF-1,
SHARE-1]. `Place.enters` decides it with a bound on the chain's length;
`EnteredFrom` is the same without one, and the bound loses no chain, since a chain
that meets no object twice meets no more objects than the store has roots.
-/

@[expose] public section


namespace Kernel

/-- The value at a place holds a handle of an object. -/
def HandleIn (st : Store) (p : Place) (o : ObjId) : Prop :=
  ∃ v, st.get? p = some (.owned v) ∧ o ∈ v.handles

/-- A chain of handles from the value at a place to an object, past the frozen
values of the objects listed. -/
inductive Leads (st : Store) : Place → List ObjId → ObjId → Prop
  | last {p : Place} {o : ObjId} (h : HandleIn st p o) : Leads st p [] o
  | past {p : Place} {x o : ObjId} {xs : List ObjId} (h : HandleIn st p x)
    (rest : Leads st ⟨.frozen x, []⟩ xs o) : Leads st p (x :: xs) o

/-- A place in the value of a frozen object that a chain of handles leads to
from the value at `p`. -/
def EnteredFrom (st : Store) (p q : Place) : Prop :=
  ∃ xs o, q.root = .frozen o ∧ Leads st p xs o

namespace Leads

variable {st : Store} {p : Place} {o : ObjId}

theorem found {xs : List ObjId} (h : Leads st p xs o) : ∀ n, xs.length < n → leadsTo st n p o = true := by
  induction h with
  | last h =>
    intro n lt
    obtain ⟨v, get, mem⟩ := h
    cases n with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ n =>
      simp only [leadsTo, get]
      exact List.any_eq_true.mpr ⟨_, mem, by simp⟩
  | past h _ ih =>
    intro n lt
    obtain ⟨v, get, mem⟩ := h
    cases n with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ n =>
      simp only [leadsTo, get]
      exact List.any_eq_true.mpr ⟨_, mem, by rw [ih n (Nat.lt_of_succ_lt_succ lt), Bool.or_true]⟩

theorem of_found : ∀ (n : Nat) {p : Place}, leadsTo st n p o = true → ∃ xs, Leads st p xs o
  | 0, _, h => by simp [leadsTo] at h
  | n + 1, p, h => by
    unfold leadsTo at h
    split at h
    · rename_i v get
      obtain ⟨x, mem, found⟩ := List.any_eq_true.mp h
      rcases Bool.or_eq_true_iff.mp found with eq | rest
      · have eq := beq_iff_eq.mp eq
        subst eq
        exact ⟨[], .last ⟨v, get, mem⟩⟩
      · obtain ⟨xs, chain⟩ := of_found n rest
        exact ⟨x :: xs, .past ⟨v, get, mem⟩ chain⟩
    · cases h

/-- What follows an object on a chain is a chain from its value. -/
theorem after {x : ObjId} {bs : List ObjId} : ∀ (as : List ObjId) {p : Place},
    Leads st p (as ++ x :: bs) o → Leads st ⟨.frozen x, []⟩ bs o
  | [], _, h => by cases h with | past _ rest => exact rest
  | _ :: as, _, h => by cases h with | past _ rest => exact after as rest

/-- A chain can be cut to one that meets no object twice. -/
theorem short {xs : List ObjId} (h : Leads st p xs o) : ∃ ys, ys.Nodup ∧ Leads st p ys o := by
  induction h with
  | last h => exact ⟨[], List.Pairwise.nil, .last h⟩
  | @past p x o xs h _ ih =>
    obtain ⟨ys, nodup, chain⟩ := ih
    by_cases mem : x ∈ ys
    · obtain ⟨as, bs, rfl⟩ := List.append_of_mem mem
      exact ⟨x :: bs, (List.nodup_append.mp nodup).2.1, .past h (chain.after as)⟩
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨mem, nodup⟩, .past h chain⟩

/-- A chain goes past objects whose values the store holds. -/
theorem stored {xs : List ObjId} (h : Leads st p xs o) :
    ∀ x ∈ xs, Root.frozen x ∈ st.roots.map Prod.fst := by
  induction h with
  | last _ => exact fun _ mem => absurd mem List.not_mem_nil
  | @past p x o xs _ rest ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have held : ∃ z, HandleIn st ⟨.frozen y, []⟩ z := by cases rest <;> exact ⟨_, ‹_›⟩
      obtain ⟨_, v, get, _⟩ := held
      have root : st.root? (.frozen y) = some (.owned v) := get
      exact List.mem_map.mpr ⟨_, ov_root?_mem root, rfl⟩
    · exact ih y mem

theorem iff_found : leadsTo st (st.roots.length + 1) p o = true ↔ ∃ xs, Leads st p xs o := by
  refine ⟨of_found _, fun ⟨xs, h⟩ => ?_⟩
  obtain ⟨ys, nodup, chain⟩ := h.short
  refine chain.found _ (Nat.lt_succ_of_le ?_)
  have distinct : (ys.map Root.frozen).Nodup :=
    ov_nodup_map_on _ _ (fun _ _ _ _ eq => by injection eq) nodup
  have le := distinct.length_le_of_subset (l₂ := st.roots.map Prod.fst) (by
    intro r mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact chain.stored x hx)
  simpa using le

/-- A chain to an object goes on with one from its value. -/
theorem append {x : ObjId} {xs ys : List ObjId} (h : Leads st p xs x) (rest : Leads st ⟨.frozen x, []⟩ ys o) :
    Leads st p (xs ++ x :: ys) o := by
  induction h with
  | last h => exact .past h rest
  | past h _ ih => exact .past h (ih rest)

/-- A chain ends at an object some stored handle names. -/
theorem held {xs : List ObjId} (h : Leads st p xs o) : ∃ q, HandleIn st q o := by
  induction h with
  | last h => exact ⟨_, h⟩
  | past _ _ ih => exact ih

/-- A chain is one in another store, from a place whose value holds the same
handles there, where the frozen values the chain can reach are kept. -/
theorem carry {st' : Store} {xs : List ObjId} (h : Leads st p xs o) {p' : Place}
    (start : ∀ x, HandleIn st p x → HandleIn st' p' x)
    (kept : ∀ x v, st.root? (.frozen x) = some (.owned v) → (∃ ys, Leads st p ys x) →
      st'.root? (.frozen x) = some (.owned v)) : Leads st' p' xs o := by
  induction h generalizing p' with
  | last h => exact .last (start _ h)
  | past h _ ih =>
    refine .past (start _ h) (ih (fun y ⟨v, get, mem⟩ => ⟨v, kept _ v get ⟨[], .last h⟩, mem⟩) ?_)
    intro y v root ⟨ys, chain⟩
    exact kept y v root ⟨_, .past h chain⟩

end Leads

section
variable {st : Store} {p q r : Place} {o : ObjId}

/-- A handle in a part of a place's value is one in the place's. -/
theorem HandleIn.above (h : HandleIn st q o) (cover : p.covers q = true) : HandleIn st p o := by
  obtain ⟨v, get, mem⟩ := h
  obtain ⟨root, rest, path⟩ := ov_covers_iff.mp cover
  obtain ⟨w, stored, at'⟩ := rel_get?_owned get
  have top : ∃ u, w.at? p.path = some u ∧ u.at? rest = some v := by
    rw [← path, ov_at?_append] at at'
    cases e : w.at? p.path with
    | none => rw [e] at at'; cases at'
    | some u => rw [e] at at'; exact ⟨u, rfl, at'⟩
  obtain ⟨u, here, below⟩ := top
  refine ⟨u, ?_, path_handles below mem⟩
  rw [root] at stored
  have whole : st.get? ⟨p.root, []⟩ = some (.owned w) := stored
  have := ov_get_path whole p.path
  rw [here] at this
  simpa [Place.below] using this

theorem Leads.above {xs : List ObjId} (h : Leads st q xs o) (cover : p.covers q = true) : Leads st p xs o := by
  cases h with
  | last h => exact .last (h.above cover)
  | past h rest => exact .past (h.above cover) rest

theorem entered_iff : p.enters st q = true ↔ EnteredFrom st p q := by
  unfold Place.enters EnteredFrom
  generalize q.root = r
  cases r with
  | frozen o =>
    rw [show (leadsTo st (st.roots.length + 1) p o = true) = _ from propext Leads.iff_found]
    exact ⟨fun ⟨xs, h⟩ => ⟨xs, o, rfl, h⟩, fun ⟨xs, _, eq, h⟩ => by cases eq; exact ⟨xs, h⟩⟩
  | _ =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    obtain ⟨_, _, eq, _⟩ := h
    cases eq

theorem EnteredFrom.frozen (h : EnteredFrom st p q) : q.root.isFrozen = true := by
  obtain ⟨_, _, eq, _⟩ := h
  rw [eq]
  rfl

theorem EnteredFrom.above (h : EnteredFrom st q r) (cover : p.covers q = true) : EnteredFrom st p r := by
  obtain ⟨xs, o, eq, chain⟩ := h
  exact ⟨xs, o, eq, chain.above cover⟩

theorem EnteredFrom.under (h : EnteredFrom st p q) (cover : q.covers r = true) : EnteredFrom st p r := by
  obtain ⟨xs, o, eq, chain⟩ := h
  exact ⟨xs, o, (ov_covers_iff.mp cover).1.trans eq, chain⟩

/-- What is reached from inside the value of an object a place's handle names
is reached from the place. -/
theorem EnteredFrom.through {x : ObjId} (h : HandleIn st p x) (rest : EnteredFrom st ⟨.frozen x, []⟩ q) :
    EnteredFrom st p q := by
  obtain ⟨xs, o, eq, chain⟩ := rest
  exact ⟨x :: xs, o, eq, .past h chain⟩

/-- What is reached from a place a chain of handles leads to is reached from
where the chain starts. -/
theorem EnteredFrom.trans (h : EnteredFrom st p q) (rest : EnteredFrom st q r) : EnteredFrom st p r := by
  obtain ⟨xs, x, at_, chain⟩ := h
  have whole : Place.covers ⟨.frozen x, []⟩ q = true := ov_covers_iff.mpr ⟨at_, List.nil_prefix⟩
  obtain ⟨ys, o, eq, tail⟩ := rest.above whole
  exact ⟨_, o, eq, chain.append tail⟩

/-- Two stores with the same handles at every place reach the same frozen
values. -/
theorem enters_congr {st' : Store} (same : ∀ p o, HandleIn st p o ↔ HandleIn st' p o) :
    Place.enters st = Place.enters st' := by
  have one : ∀ {s s' : Store}, (∀ p o, HandleIn s p o → HandleIn s' p o) →
      ∀ {p : Place} {xs : List ObjId} {o : ObjId}, Leads s p xs o → Leads s' p xs o := by
    intro s s' le p xs o h
    induction h with
    | last h => exact .last (le _ _ h)
    | past h _ ih => exact .past (le _ _ h) ih
  funext p q
  refine Bool.eq_iff_iff.mpr (entered_iff.trans (Iff.trans ?_ entered_iff.symm))
  exact ⟨fun ⟨xs, o, eq, h⟩ => ⟨xs, o, eq, one (fun p o => (same p o).mp) h⟩,
    fun ⟨xs, o, eq, h⟩ => ⟨xs, o, eq, one (fun p o => (same p o).mpr) h⟩⟩

/-- What is reached from a place that holds the same in two stores is reached in
both, where they have the same frozen values. -/
theorem enters_same {u : Store} (here : u.get? p = st.get? p)
    (frozen : ∀ x, u.root? (.frozen x) = st.root? (.frozen x)) : p.enters u q = p.enters st q := by
  refine Bool.eq_iff_iff.mpr (entered_iff.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ entered_iff.symm))
  · obtain ⟨xs, o, eq, chain⟩ := h
    exact ⟨xs, o, eq, chain.carry (fun _ ⟨v, get, mem⟩ => ⟨v, here.symm.trans get, mem⟩)
      fun x _ root _ => (frozen x).symm.trans root⟩
  · obtain ⟨xs, o, eq, chain⟩ := h
    exact ⟨xs, o, eq, chain.carry (fun _ ⟨v, get, mem⟩ => ⟨v, here.trans get, mem⟩)
      fun x _ root _ => (frozen x).trans root⟩

/-- A chain is one in another store with the same handles at its start and the
frozen values it can reach. -/
theorem EnteredFrom.carry {st' : Store} {p' : Place} (h : EnteredFrom st p q)
    (start : ∀ x, HandleIn st p x → HandleIn st' p' x)
    (kept : ∀ x v, st.root? (.frozen x) = some (.owned v) → (∃ ys, Leads st p ys x) →
      st'.root? (.frozen x) = some (.owned v)) : EnteredFrom st' p' q := by
  obtain ⟨xs, o, eq, chain⟩ := h
  exact ⟨xs, o, eq, chain.carry start kept⟩

/-- Store `u` has the frozen values store `s` has handles of. It may lack one
no stored handle names, as after the end of the object's life, and may have
one more, as after a creation. -/
def HandlesKept (s u : Store) : Prop :=
  ∀ p x, HandleIn s p x → u.root? (.frozen x) = s.root? (.frozen x)

theorem HandlesKept.of_all {s u : Store} (same : ∀ x, u.root? (.frozen x) = s.root? (.frozen x)) : HandlesKept s u :=
  fun _ x _ => same x

/-- What is reached from a place that holds the same in another store with the
frozen values the first has handles of is reached there. -/
theorem enters_kept {u : Store} (here : u.get? p = st.get? p) (kept : HandlesKept st u) (h : p.enters st q = true) :
    p.enters u q = true := by
  refine entered_iff.mpr ((entered_iff.mp h).carry (fun _ ⟨v, get, mem⟩ => ⟨v, here.trans get, mem⟩) ?_)
  intro x _ root ⟨_, chain⟩
  obtain ⟨q', held⟩ := chain.held
  exact (kept q' x held).trans root

end

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}

/-- A place in a frozen value reached from what a selection reaches. -/
def EnteredO (st : Store) (o : Option Sel) (q : Place) : Prop := ∃ p ∈ ovReach o, EnteredFrom st p q

theorem EnteredO.frozen {o : Option Sel} {q : Place} (h : EnteredO st o q) : q.root.isFrozen = true := by
  obtain ⟨_, _, h⟩ := h
  exact h.frozen

/-- What a selection reaches is still reached in a store that agrees at the
roots the selection lies in and at each frozen value the first store has
handles of. -/
theorem EnteredO.carried {u : Store} {o : Option Sel} {q : Place}
    (same : ∀ p ∈ ovReach o, u.root? p.root = st.root? p.root) (kept : HandlesKept st u) (h : EnteredO st o q) :
    EnteredO u o q := by
  obtain ⟨p, hp, entered⟩ := h
  have eq : u.get? p = st.get? p := by simp only [Store.get?, same p hp]
  exact ⟨p, hp, entered_iff.mp (enters_kept eq kept (entered_iff.mpr entered))⟩

/-- The same in a store that agrees at every frozen value. -/
theorem EnteredO.kept {u : Store} {o : Option Sel} {q : Place}
    (same : ∀ p ∈ ovReach o, u.root? p.root = st.root? p.root)
    (frozen : ∀ x, u.root? (.frozen x) = st.root? (.frozen x)) (h : EnteredO st o q) : EnteredO u o q :=
  h.carried same (.of_all frozen)

/-- What a step other than a referent step selects lies under what the
selection it steps from reaches, or in a frozen value reached from there. -/
theorem enter_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {x q : Place}
    (hx : x ∈ ovReach (ovStep tc val st o s)) (cover : x.covers q = true) :
    (∃ p ∈ ovReach o, p.covers q = true) ∨ EnteredO st o q := by
  by_cases hc : s = .content
  · subst hc
    cases o with
    | none => exact absurd hx ov_reach_none
    | some sel =>
      rw [ov_step_some] at hx
      rcases ov_content_shape (tc := tc) (val := val) (st := st) sel with e | ⟨p, k, rfl, held, e⟩ <;> rw [e] at hx
      · exact absurd hx ov_reach_none
      · rw [ov_reach_one.mp hx] at cover
        exact .inr ⟨p, ov_reach_one.mpr rfl, [], k, (ov_covers_iff.mp cover).1,
          .last ⟨_, held, by simp [Owned.handles]⟩⟩
  · obtain ⟨y, hy, above⟩ := ov_step_covers o s (.inl hs) x hx (.inr hc)
    exact .inl ⟨y, hy, ov_covers_trans above cover⟩

/-- What is reached from after such a step is reached from before it. -/
theorem EnteredO.back {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : Place}
    (h : EnteredO st (ovStep tc val st o s) q) : EnteredO st o q := by
  obtain ⟨x, hx, inner⟩ := h
  by_cases hc : s = .content
  · subst hc
    cases o with
    | none => exact absurd hx ov_reach_none
    | some sel =>
      rw [ov_step_some] at hx
      rcases ov_content_shape (tc := tc) (val := val) (st := st) sel with e | ⟨p, k, rfl, held, e⟩ <;> rw [e] at hx
      · exact absurd hx ov_reach_none
      · rw [ov_reach_one.mp hx] at inner
        exact ⟨p, ov_reach_one.mpr rfl, inner.through ⟨_, held, by simp [Owned.handles]⟩⟩
  · obtain ⟨y, hy, above⟩ := ov_step_covers o s (.inl hs) x hx (.inr hc)
    exact ⟨y, hy, inner.above above⟩

end

end Kernel
