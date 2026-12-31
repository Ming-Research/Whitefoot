module

public import Whitefoot.CallStatements
public import Whitefoot.ConcurrencyProof.ReplaySides
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # What a host step writes (HOST-3)

A production writes the places the call named, as the waiting strand reaches
them, and makes no other access; a termination makes none.
-/

@[expose] public section


namespace Kernel
namespace HostWrites

variable {P : Type} {m n u : Machine P} {s : StrandId} {W : Place → Prop}

/-- The events appended from `m` to `n` are strand `s`'s, and each access
among them writes a place of `W`. -/
def Only (s : StrandId) (W : Place → Prop) (m n : Machine P) : Prop :=
  ∃ new : List Event, n.trace.toList = m.trace.toList ++ new ∧
    ∀ e ∈ new, ∀ a : Access, e.kind = .access a → e.strand = s ∧ a.kind = .write ∧ W a.place

theorem Only.emit (h : Only s W m n) {ks : List EvKind}
    (all : ∀ a : Access, EvKind.access a ∈ ks → a.kind = .write ∧ W a.place) : Only s W m (n.emit s ks) := by
  obtain ⟨new, tr, only⟩ := h
  unfold Machine.emit
  split
  · refine ⟨new ++ ks.map fun k => { strand := s, kind := k, origin := n.originOf s }, ?_, ?_⟩
    · show (n.trace ++ (ks.map fun k => ({ strand := s, kind := k, origin := n.originOf s } : Event)).toArray).toList = _
      rw [FrameStep.trace_toList_append, tr, List.append_assoc]
    · intro e he a kind
      rcases List.mem_append.mp he with he | he
      · exact only e he a kind
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        have eq : k = .access a := kind
        exact ⟨rfl, all a (eq ▸ hk)⟩
  · exact ⟨new, tr, only⟩

theorem Only.write (h : Only s W m n) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite n s hs p v = .ok u) (inside : W p) : Only s W m u := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    refine Only.emit (n := { n with store := _ }) (by exact h) fun a mem => ?_
    rcases ReplaySides.ofWrite_kinds _ mem with eq | ⟨_, _, _, eq⟩
    · cases eq
      exact ⟨rfl, inside⟩
    · cases eq
  · cases ok

theorem Only.writes {hs : List ObjId} : ∀ {pairs : List (Place × Held)} {n : Machine P}, Only s W m n →
    writePairs n s hs pairs = .ok u → (∀ x ∈ pairs, W x.1) → Only s W m u
  | [], _, h, ok, _ => by
    simp only [writePairs] at ok
    cases ok
    exact h
  | (p, v) :: rest, _, h, ok, all => by
    simp only [writePairs] at ok
    split at ok
    · rename_i first
      exact Only.writes (h.write first (all _ List.mem_cons_self)) ok fun x hx => all x (List.mem_cons_of_mem _ hx)
    · cases ok

end HostWrites

open HostWrites in
theorem hostCallWithinRow : HostCallWithinRow := by
  intro P env m m' s step e he a kind
  rcases step with step | step
  · unfold produceStep at step
    split at step
    · cases step
    rename_i st look
    split at step
    · rename_i k dest writes next mode
      split at step
      · dsimp only at step
        split at step
        · rename_i b made
          unfold produce at made
          generalize hpairs : writePairs _ _ _ _ = result at made
          cases result with
          | error => contradiction
          | ok u =>
            change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
            cases made
            cases step
            have start : Only s (fun p => ∃ w ∈ writes, p = st.reached w) m m :=
              ⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩
            obtain ⟨new, tr, only⟩ := (start.emit (by simp)).writes hpairs fun x hx => by
              obtain ⟨w, hw, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
              exact ⟨w, hw, eq.symm⟩
            have tr' := Machine.markHost_append tr
            have he : e ∈ (u.markHost m.trace.size).trace.toList.drop m.trace.size := he
            rw [tr', ← Array.length_toList, List.drop_left] at he
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            obtain ⟨strand, write, w, hw, place⟩ := only e₀ he₀ a kind
            exact ⟨write, st, List.mem_of_find?_eq_some look, (ReplaySteps.foundId look).trans strand.symm,
              k, dest, writes, next, mode, w, hw, place⟩
        · cases step
      · cases step
    · cases step
  · unfold terminateStep at step
    split at step
    · split at step
      · cases step
        exfalso
        dsimp only [commit] at he
        split at he
        · rw [Array.toList_push, ← Array.length_toList, List.drop_left] at he
          rw [List.mem_singleton.mp he] at kind
          cases kind
        · rw [← Array.length_toList, List.drop_length] at he
          cases he
      · cases step
    · cases step

end Kernel
