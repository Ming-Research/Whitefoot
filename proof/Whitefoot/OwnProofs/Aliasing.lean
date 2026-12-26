import Whitefoot.OwnProofs.Narrowing

/-!
# Part L4, block F, part 4 (#1147). The writes of a live call

The places selected by the original call stay fixed, and what its activation
may write only narrows below them (`Narrowing.lean`), from the call to the
row that writes.
-/

namespace Kernel
namespace CallScope

open Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m u : Machine P}
  {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {fn : Nat}
  {chosen : Place → Prop} {b : Body Ty} {w : Call}

omit [DecidableEq Ty] in
theorem reaches_of_above {s : StrandId} {d : Nat} (path : ReachesAbove R.code R.env s d m u) :
    Reaches R.code R.env m u := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step _ _ ih => exact .step _ _ _ src step ih

private theorem duration (hb : R.prog[w.fn]? = some b) (live : Live w R chosen b m)
    (path : ReachesAbove R.code R.env w.strand w.depth m u)
    (start : Reaches R.code R.env (Machine.start R.code) m) (h : R.Reached u) :
    Live w R chosen b u := by
  induction path with
  | refl => exact live
  | step m m' n src step deep rest ih =>
    have here : R.Reached m := h.earlier start (reaches_of_above (.step _ _ _ src step deep rest))
    have deep : Deep w m'.strands := fun y hy => .inl (deep y hy)
    refine ih ?_ (start.tail step) h
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some m' := step
      obtain ⟨u, eff, hu⟩ := stepBy_next byStep
      unfold stepBy at byStep
      simp only [hu] at byStep
      split at byStep
      · cases byStep
        exact strandStep (u := u) here live hb hu deep
      · cases byStep
    | host s => exact (StrandsShape.no_production (reached_strands here.1 here.2.2.1) step).elim
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, hst, _⟩ := stepAt_terminate step
      unfold Live
      rw [hs, hst]
      exact live

/-! ## The two ends of the duration -/

private theorem initial {m₀ : Machine P} {st₀ : Strand P} {g₀ : Frame P}
    {args : List (String × Held)} {entry resume : P} {dests : List Place}
    (reach : R.Reached m₀) (run : RunningFrame R.code R.env m₀ w.strand st₀ g₀)
    (row : R.result m₀ st₀ g₀ = .ok t evs (.call entry args dests resume))
    (hs : m.strand? w.strand = some st) (hf : st.frames.head? = some f)
    (len : st.frames.length = w.depth + 1) (point : R.nodeOf f.point = some (w.fn, 0))
    (hb : R.prog[w.fn]? = some b) (names : args.map Prod.fst = b.boundNames)
    (store : m.store = bindArgs t w.act args) (act : f.act = w.act)
    (fresh : w.act = (g₀.origin, (m₀.counts g₀.origin).acts))
    (stacks : m.strands = setL m₀.strands st)
    (older : ∀ rest, st.frames = f :: rest → ∀ g ∈ rest, g.act ≠ f.act)
    (selected : ∀ r ∈ b.row, r.cat = .writes →
      ∀ q ∈ heldRowPlaces r.path (m.store.root? (.binding w.act (entryName r.path.param))), chosen q) :
    Live w R chosen b m := by
  constructor
  · intro e he hw x slot h root q hq
    rcases slot with rfl | ⟨i, _, _, rfl⟩
    · refine ⟨q, selected e he hw q ?_, ov_covers_refl q⟩
      rw [root]
      exact held_places hq
    · obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := reach.1
      have missing := ReleaseOwners.no_argument (R := R) (args := args) formed point
        (by simp [hb, names]) i
      have eq : (bindArgs t w.act args).root? (.binding w.act (tempName "arg" i)) =
          t.root? (.binding w.act (tempName "arg" i)) :=
        bind_fold_other args (t.beginActivation w.act) missing
      rw [store, eq] at root
      have inv := FrameStep.inv_reaches run.1 (FrameStep.inv_start R.code)
      obtain ⟨bound, acts, _⟩ := FrameStep.execRow_frame _ _ _ _ _ _ row inv.bound
      have mem := bound w.act (tempName "arg" i) (by rw [root]; rfl)
      rw [acts] at mem
      have lt := (inv.acts w.act mem).1
      rw [fresh] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · refine ⟨⟨st, hs, ?_⟩, ?_⟩
    · cases shape : st.frames with
      | nil => simp [shape] at hf
      | cons a rest =>
        simp only [shape, List.head?_cons, Option.some.injEq] at hf
        subst a
        exact ⟨[], f, rest, rfl, by simpa [shape] using len, by simp [Away],
          by rw [Away, ← act]; exact older rest shape, act, 0, point⟩
    · intro y hy
      rw [stacks] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      split
      · exact fun ne => (ne (strandAt_some hs).2).elim
      · intro _ a ha eq
        have lt := StackOrder.counted reach hz ha
        rw [eq, fresh] at lt
        exact Nat.lt_irrefl _ lt

/-- A place a call writes at: one of its written paths selects it in the store
`store` its calling row leaves, and a `writes` entry of the callee `b` writes it
below the reference the call passes. A path that takes the length of selected
entries of a map selects a word that no row writes [TYPE-2], and the second
part leaves it out. -/
abbrev CallWritten (tc : TypeCells Ty) (val : Valuation) (store : Store) (act : ActId) (args : List (String × Held))
    (writes : List (RPlace Ty)) (b : Body Ty) (p : Place) : Prop :=
  ∃ path ∈ writes, p ∈ selPlaces tc val store act path ∧ ∃ r ∈ b.row, r.cat = .writes ∧
    ∃ h, (entryName r.path.param, h) ∈ args ∧ p ∈ heldRowPlaces r.path (some h)

/-- A call that begins is live at the machine its step leaves, with the places
it writes at (`CallWritten`). -/
theorem begun {m₀ m₁ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P} {fn' j' : Nat} {store₀ : Store}
    {evs₀ : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (run₀ : RunningFrame R.code R.env m₀ s st₀ g₀) (point₀ : R.nodeOf g₀.point = some (fn', j'))
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (hb' : R.prog[fn']? = some b') (hn' : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (step : stepBy R.code R.env m₀ s = some m₁)
    (after : R.Reached m₁) :
    ∃ (st₁ : Strand P) (f₁ : Frame P) (b : Body Ty) (pos : 0 < f₁.act.2), m₁.strand? s = some st₁ ∧
      st₁.frames.head? = some f₁ ∧ R.prog[callee]? = some b ∧
      f₁.act = (g₀.origin, (m₀.counts g₀.origin).acts) ∧
      Live ⟨s, st₀.frames.length, f₁.act, callee, .inl pos⟩ R
        (CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b) b m₁ := by
  obtain ⟨st₁, f₁, b, hs, hf, size, point, hb, names, bound, fresh, stacks, selected⟩ :=
    entry_places_selected after.1 run₀ point₀ row hb' hn' last called step
  have pos : 0 < f₁.act.2 := by
    rw [fresh]
    exact (FrameStep.inv_reaches run₀.1 (FrameStep.inv_start R.code)).first _
  have before : R.Reached m₀ := after.before (src := .strand s) run₀.1 step
  refine ⟨st₁, f₁, b, pos, hs, hf, hb, fresh, ?_⟩
  refine initial (w := ⟨s, st₀.frames.length, f₁.act, callee, .inl pos⟩) before run₀ row hs hf size point hb names bound
    rfl fresh stacks ?_ ?_
  · intro rest shape g hg same
    have pw := StackOrder.activationOrder after (List.mem_of_find?_eq_some hs)
    rw [shape] at pw
    have lt := ((List.pairwise_cons.mp pw).1 g hg).2
    rw [same] at lt
    exact Nat.lt_irrefl _ lt
  · intro r he wr q hq
    obtain ⟨p, hp, eq⟩ := selected r he wr
    have mem : q ∈ selPlaces R.tc (R.val m₀ g₀) m₁.store f₁.act r.path.place := selPlaces_entry hq
    rw [eq] at mem
    obtain ⟨cb, hcb, _, _, distinct, passes⟩ := call_selects after.1 run₀ point₀ row hb' hn' last called
    obtain rfl := Option.some.inj (hb.symm.trans hcb)
    obtain ⟨h, _, given, _⟩ := passes r he wr
    have root : m₁.store.root? (.binding f₁.act (entryName r.path.param)) = some h := by
      rw [bound]
      exact bindArgs_root distinct given
    refine ⟨p, hp, mem, r, he, wr, h, given, ?_⟩
    rw [← root]
    exact hq

omit [DecidableEq Ty] in
private theorem finish {j : Nat} (live : Live w R chosen b m)
    (run : RunningFrame R.code R.env m w.strand st f) (point : R.nodeOf f.point = some (fn, j))
    (len : st.frames.length = w.depth + 1) :
    fn = w.fn ∧ Within chosen b f.act m.store := by
  obtain ⟨y, hy, above, a, below, shape, size, _, _, eq, k, here⟩ := live.2.1
  have hs : strandAt m.strands w.strand = some st := run.2.2.1
  rw [hs] at hy
  cases Option.some.inj hy
  rw [shape, List.length_append, List.length_cons] at len
  have empty : above = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨rest, fr⟩ := run.2.2.2.2.2
  rw [empty, List.nil_append, fr] at shape
  have same := (List.cons.inj shape).1
  rw [← same, point] at here
  exact ⟨(Prod.mk.inj (Option.some.inj here)).1, by rw [same, eq]; exact live.1⟩

end CallScope

open CallScope in
/-- OWN-9 and EFF-5. Each external write of the callee is covered by
a declared path selected in the store and valuation of the original call. -/
theorem callAliasing : CallAliasing := by
  intro C P Ty _ _ R m₀ m₁ m s st₀ st g₀ f fn' j' fn j store₀ evs₀ entry resume args dests
    b' node' e callee writes run₀ point₀ row hb' hn' last called step path hr run len
    store evs ctl res a ha hw ho
  have reach := Realized.reached_of_premises hr.1
  have started : Reaches R.code R.env (Machine.start R.code) m₁ := run₀.1.tail (s := .strand s) step
  have after : R.Reached m₁ := reach.earlier started (reaches_of_above path)
  obtain ⟨st₁, f₁, b, pos, _, _, hb, _, start⟩ := begun run₀ point₀ row hb' hn' last called step after
  let w : Call := ⟨s, st₀.frames.length, f₁.act, callee, .inl pos⟩
  have live := duration (w := w) hb start path started reach
  obtain ⟨same, within⟩ := finish live run hr.2.2 len
  have body : R.prog[fn]? = some b := by rw [same]; exact hb
  refine writes_under_call hr body ?_ res ha hw ho
  intro r he wr q hq
  obtain ⟨p, ⟨written, mem, hp, _⟩, covers⟩ := within.entry he wr hq
  exact ⟨written, mem, p, hp, covers⟩

end Kernel
