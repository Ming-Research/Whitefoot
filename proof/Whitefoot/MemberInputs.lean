import Whitefoot.MemberSelections
import Whitefoot.ConcurrencyProof.FrameReach

/-!
# Sources of the names carried into a member

A saved read names a slot of its parent. Private arguments instead hold
references to slots, including reference variables. Both use the parent's
home at launch. A later hand-back may change the contents of that home.
-/

namespace Kernel.MemberInputs

def Saved (s : Store) (home : String → ActId) (xs : List (String × Held)) : Prop :=
  ∀ x ∈ xs, s.root? (.binding (home x.1) x.1) = some x.2

theorem read {r : StrandReach} (plain : r.redirect = []) {s t : Store} {before after : List RowEvent}
    {home : String → ActId} {names : List String} {seen : List (String × Held)}
    {next : List (String × Held) → SourcePt} {dest : SourcePt}
    (prior : Saved s home seen)
    (ran : execRow r (readRefs home names seen fun refs => .finish (.goto (next refs))) s before =
      .ok t after (.goto dest)) :
    t = s ∧ ∃ refs, dest = next refs ∧ refs.map Prod.fst = seen.map Prod.fst ++ names ∧ Saved t home refs := by
  induction names generalizing seen before with
  | nil =>
    simp only [readRefs, execRow] at ran
    cases ran
    exact ⟨rfl, seen, rfl, (List.append_nil _).symm, prior⟩
  | cons n names ih =>
    simp only [readRefs, execRow, plain] at ran
    split at ran
    · rename_i h _ got
      have saved : Saved s home (seen ++ [(n,h)]) := by
        intro x hx
        rcases List.mem_append.mp hx with old | new
        · exact prior x old
        · obtain rfl := List.mem_singleton.mp new
          exact got
      obtain ⟨eq, refs, hdest, ns, kept⟩ := ih saved ran
      exact ⟨eq, refs, hdest, by simp [ns], kept⟩
    · cases ran

theorem prepare {s t : Store} {before after : List RowEvent} {r : StrandReach}
    {prm : RowParams} {src : Source} {site : SourceSite} {f : SourceFn} {pt dest : SourcePt} {a : ActId}
    (plain : r.redirect = []) (fn : src.fn? site.fn = some f) (form : site.form = .run)
    (prepare : site.ready f pt = false)
    (ran : execRow r (siteRow prm src site pt a) s before = .ok t after (.goto dest)) :
    t = s ∧ ∃ refs, dest = {pt with caller := some (.launch none refs pt.inside)} ∧
      refs.map Prod.fst = usedRefs f site.positions ∧ Saved t (homeIn pt.inside a) refs := by
  simp only [siteRow, fn, form, prepare, Bool.false_eq_true, ↓reduceIte] at ran
  exact read plain (by intro x hx; cases hx) ran

theorem Saved.kept {s t : Store} {home : String → ActId} {refs : List (String × Held)}
    (h : Saved s home refs)
    (same : ∀ n ∈ refs.map Prod.fst, t.root? (.binding (home n) n) = s.root? (.binding (home n) n)) :
    Saved t home refs := fun x hx => (same x.1 (List.mem_map_of_mem hx)).trans (h x hx)

theorem Saved.launch {s : Store} {home : String → ActId} {refs : List (String × Held)}
    (h : Saved s home refs) (pt : SourcePt) (bounds : Option (Int × Int)) (inside : Option MemberAt) :
    Saved s home ({pt with caller := some (.launch bounds refs inside)} : SourcePt).refs :=
  fun x hx => h x (List.mem_filter.mp hx).1

/-- Trace one link of a private input to its physical slot. -/
theorem input {w : MemberAt} {inside : Option MemberAt} {act : ActId} {ns : List String}
    (outer : w.outer = outerNames inside act ns) {x : String × Held} (hx : x ∈ w.inputs) :
    ∃ n ∈ ns, x = ("%arg." ++ n, Held.ref (Place.binding (homeIn inside act n) n)) := by
  simp only [MemberAt.inputs, outer, outerNames, List.map_map, List.mem_map] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  exact ⟨n, hn, rfl⟩

private theorem inherited {inside : Option MemberAt} {act : ActId} {ns : List String} {n : String}
    {a : ActId} (look : (seenNames inside act ns).lookup n = some a) : a = homeIn inside act n := by
  induction ns with
  | nil => cases look
  | cons x xs ih =>
    by_cases eq : n = x
    · subst x
      simpa [seenNames, List.lookup, homeIn] using look.symm
    · exact ih (by simpa [seenNames, List.lookup, eq, Ne.symm eq] using look)

theorem home {w : MemberAt} {inside : Option MemberAt} {act own : ActId} {ns : List String}
    (seen : w.seen = seenNames inside act ns) (n : String) :
    w.home own n = own ∨ w.home own n = homeIn inside act n := by
  unfold MemberAt.home
  rw [seen]
  split
  · exact .inl rfl
  · cases h : (seenNames inside act ns).lookup n with
    | none => exact .inl rfl
    | some a => exact .inr (inherited h)

def Numbered (m : Machine SourcePt) (v : Held) : Prop :=
  ∀ a n, .binding a n ∈ v.rootsNamed → FrameStep.Allocated m a

theorem namedPlace {v : Held} {r : Root} (h : r ∈ v.rootsNamed) : ∃ p ∈ v.places, p.root = r := by
  cases v with
  | owned => cases h
  | ref p ks =>
    change r ∈ p.root :: ks.map (·.root) at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
  | range b es ks =>
    change r ∈ b.toPlace.root :: (es.map (·.root) ++ ks.map (·.root)) at h
    change ∃ p ∈ es ++ b.toPlace :: ks, p.root = r
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨q, List.mem_append_left _ hq, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨q, List.mem_append_right _ (List.mem_cons_of_mem _ hq), rfl⟩

variable {C : Type} [Code C SourcePt] {c : C} {env : Env} {m t : Machine SourcePt} {src : StepSource}

theorem initial (formed : (Code.entryStart (P := SourcePt) c).Formed) {r : Root} {v : Held}
    (read : (Machine.start c : Machine SourcePt).store.root? r = some v) : Numbered (Machine.start c) v := by
  intro a n h
  rcases Machine.start_root?_some read with entry | ⟨_, _, _, _, rfl⟩
  · cases entry with
    | arg hx =>
      obtain ⟨p, hp, eq⟩ := namedPlace h
      have allowed := formed.refs _ hx p (List.mem_append.mp hp)
      rw [eq] at allowed
      obtain ⟨rfl, mem⟩ := allowed
      exact (FrameStep.inv_start (P := SourcePt) c).acts _ (EntryStart.caller_mem_acts mem)
    | caller | object => cases h
  · cases h

theorem Numbered.step {v : Held} (h : Numbered m v) (inv : FrameStep.Inv m)
    (step : stepAt c env m src = some t) : Numbered t v :=
  fun a n mem => FrameReach.allocated_grows inv step (h a n mem)

theorem Numbered.fresh {v : Held} (h : Numbered m v) (inv : FrameStep.Inv m)
    (step : stepAt c env m src = some t) {a : ActId} (now : a ∈ t.store.acts) (new : a ∉ m.store.acts)
    (n : String) : .binding a n ∉ v.rootsNamed :=
  fun mem => ((FrameStep.stepAt_rel inv step).numbered a now).elim new (fun no => no (h a n mem))

#print axioms prepare
#print axioms input
#print axioms home
#print axioms initial
#print axioms Numbered.fresh

end Kernel.MemberInputs
