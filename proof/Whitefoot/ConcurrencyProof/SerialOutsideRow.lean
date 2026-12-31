module

public import Whitefoot.ConcurrencyProof.SerialBelow
public import Whitefoot.ConcurrencyProof.FrameReads

/-!
# A row outside every open site

A row accesses bindings on its strand's side of each context, and the state
of the object its statement holds (`row_held`). A strand that a context tells
apart from an open site's starter so accesses nothing in the site's region
(`Covers.untouched`), and the row runs alike from the stores of the two levels
(`outsideRow`).
-/

@[expose] public section


namespace Kernel.SerialSites

/-- An object whose state a row accesses is one its strand reaches. -/
theorem row_held {P : Type} {r : StrandReach} {row : Row P} {s t : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r row s [] = .ok t evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, ∀ i, a.place.root = .state i → i ∈ r.holding := by
  refine execRow_induction r row s t evs ctl ok
    (fun _ acc => ∀ a ∈ RowEvent.accesses acc, ∀ i, a.place.root = .state i → i ∈ r.holding) ?_ ?_
  · intro a ha
    simp [RowEvent.accesses] at ha
  · intro row' s acc a added next t _ adv _ before a' mem i root
    have add : RowEvent.accesses (acc ++ added) = RowEvent.accesses acc ++ [a] := by
      rw [← adv.one_access]
      simp [RowEvent.accesses]
    rw [add] at mem
    rcases List.mem_append.mp mem with old | last
    · exact before a' old i root
    · rw [List.mem_singleton.mp last] at root
      have holds : ∀ hs, a.defined s hs = true → i ∈ hs := by
        intro hs defined
        have admitted := (Bool.and_eq_true_iff.mp defined).2
        unfold Access.admitted at admitted
        rw [root] at admitted
        exact List.contains_iff_mem.mp admitted
      have written : i ∈ r.writeHolding → i ∈ r.holding := by
        intro h
        unfold StrandReach.writeHolding at h
        split at h
        · cases h
        · exact List.mem_of_mem_take h
      cases adv with
      | read _ defined _ => exact holds _ defined
      | consume _ defined _ _ => exact written (holds _ defined)
      | write _ defined _ => exact written (holds _ defined)
      | claim _ defined _ _ _ => exact written (holds _ defined)

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain}
  {m n u : Machine P} {o : LevelSite P} {os : List (LevelSite P)} {L : Nat} {st x y : Strand P}

/-- Nothing another strand reaches is in the region, where a context tells
the two apart. -/
theorem Covers.untouched (ord : Ordinary.State u u) (g : Covers o u st) (gy : u.strand? y.id = some y)
    (ly : y.completed = false) (apart : ¬ Ordinary.Same u st.id y.id) {p : Place}
    (side : Ordinary.Local u y.id p) (held : ∀ i, p.root = .state i → i ∈ y.reach.holding) :
    ¬ o.region p.root := by
  intro inside
  cases root : p.root with
  | binding a name =>
    rw [root] at inside
    exact apart ((g.acts a inside).trans (side a name root).symm)
  | state i =>
    rw [root] at inside
    rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨j, eq, has⟩
    · cases eq
    · cases eq
      obtain ⟨r, hr, sr, owns⟩ := (ord.support st (List.mem_of_find?_eq_some g.look) g.live).2 i has
      obtain ⟨r', hr', sr', owns'⟩ :=
        (ord.support y (List.mem_of_find?_eq_some gy) ly).2 i (held i root)
      have one := ord.exclusive r hr r' hr' i owns owns'
      rw [one] at sr
      exact apart (sr.trans sr'.symm)
  | constant i =>
    rw [root] at inside
    rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq
  | frozen i =>
    rw [root] at inside
    rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq
  | word i =>
    rw [root] at inside
    rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq

/-- A live strand outside every open site is no member of a site that
differs. -/
theorem Between.outside (h : Between c env J T L m n u os) (gx : u.strand? x.id = some x)
    (lx : x.completed = false) (out : ∀ o ∈ os, ∀ z ∈ o.ids, ¬ z <+: x.id) :
    u.levelMember L x.id = false := by
  cases l : u.levelMember L x.id with
  | false => rfl
  | true =>
    obtain ⟨k, taken, level⟩ := level_member.mp l
    obtain ⟨o, ho, listed, _⟩ := h.under gx lx taken level (h.state.get gx).owner.under
    exact absurd (Lineage.self _) (out o ho x.id listed)

/-- Where the two levels agree on what is in no region, they agree at a place
there. -/
theorem outside_reads (holds : m.LevelAt L n os) {p : Place} (off : ∀ o ∈ os, ¬ o.region p.root) :
    FrameReads.Reads n.store m.store p := by
  refine FrameReads.reads_of_root (holds.roots _ off).symm ?_
  cases root : p.root with
  | binding a name =>
    rw [root] at off
    show n.store.acts.contains a = m.store.acts.contains a
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact (holds.acts a off).symm
  | _ => rfl

end

end Kernel.SerialSites

namespace Kernel

open SerialSites in
theorem outsideRow : OutsideRow := by
  intro C P Q _ c env J T L m n n' os s st f fs above evs ctl faithful pair sites holds out live early look active
    idle mode frames exec step
  have b : Between c env J T L m n n os :=
    ⟨everywhere faithful _, pair.outside, live, .refl n, pair.outside.reaches, sites, holds⟩
  obtain rfl : st.id = s := Lineage.foundId look
  have none := b.outside look active fun o ho => (out o ho).2
  have same := b.plain none fun o ho e => (out o ho).1 e.symm
  rw [look] at same
  obtain ⟨st', look', bare⟩ : ∃ st', m.strand? st.id = some st' ∧ st'.bare = st.bare := by
    cases found : m.strand? st.id with
    | none =>
      rw [found] at same
      cases same
    | some st' =>
      rw [found] at same
      exact ⟨st', rfl, Option.some.inj same⟩
  have ord := b.ordinary
  have mem := List.mem_of_find?_eq_some look
  have ok := ord.strands st mem
  have frame := ok.frames f (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨_, _, facts⟩ := b.all n' (b.reach.tail (s := .strand st.id) step)
  have sources := facts.faithful.stayLocal.1 n st f fs above evs ctl ⟨b.reach, n', step, .refl _⟩ mem mode idle
    frames exec
  have named := Ordinary.RowLocal.ofSources sources ord.refs (by rw [frame.act]; exact frame.same) ok.copies
  have away : ∀ a ∈ RowEvent.accesses evs, ∀ o ∈ os, ¬ o.region a.place.root := by
    intro a ha o ho
    obtain ⟨st₀, w, _⟩ := b.waiter ho
    obtain ⟨z, ctx, apart⟩ := outside_apart b.all b.path live w look active
      (fun js cells next joining => by rw [mode] at joining; cases joining) (out o ho).1 (out o ho).2
      (by rwa [Machine.originOf, look] at early)
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp ha
    have listed : a.place ∈ RowEvent.places evs := by
      cases e with
      | refBind => cases eq
      | access a' v =>
        cases eq
        exact List.mem_flatMap.mpr ⟨_, he, List.mem_cons_self⟩
    exact (w.covers b.all b.reach live).untouched ord look active (fun side => apart (side z ctx))
      (named.places a.place listed) (row_held exec a ha)
  obtain ⟨below, run, actsA, actsB, keep⟩ :=
    FrameReads.rowAlike _ exec fun a ha => outside_reads holds (away a ha)
  have still : ∀ {w : Machine P} {t : Store} {env' : Env}, Reaches c env' (Machine.start c) w →
      execRow st.reach (Code.rowAt c f.point f.act) w.store [] = .ok t evs ctl →
      ∀ o ∈ os, ∀ x, o.region x → t.root? x = w.store.root? x := by
    intro w t env' reach run o ho x hx
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨_, _, changed⟩ := FrameStep.execRow_frame _ _ _ _ _ _ run
      (FrameStep.inv_reaches reach (FrameStep.inv_start c)).bound
    obtain ⟨_, _, ⟨a, v, he, _, rfl, _⟩, over⟩ := (changed x).changes (q := ⟨x, []⟩) rfl ne
    refine away a (List.mem_filterMap.mpr ⟨_, he, rfl⟩) o ho ?_
    rw [JoinFrozen.overlaps_root over]
    exact hx
  refine ⟨st', below, look', bare, ?_, fun x off => ?_, fun o ho x hx => ⟨?_, ?_⟩, actsA, actsB⟩
  · rw [(Agree.ofBare bare).reach]
    exact run
  · exact (keep ⟨x, []⟩ (outside_reads holds off)).get.symm
  · exact still b.reach exec o ho x hx
  · exact still pair.inside.reaches run o ho x hx

end Kernel
