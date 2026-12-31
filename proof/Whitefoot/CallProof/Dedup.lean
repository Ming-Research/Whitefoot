module

public import Whitefoot.CallStatements

/-! The transfer of retained results in EFF-3's call replacement. -/

@[expose] public section


namespace Kernel.CallProof

variable {P : Type}

/-- The retained results in the caller's store before the copy starts. -/
def Retained (st : Strand P) (store : Store) : List Place → List Owned → Prop
  | [], [] => True
  | p :: ps, v :: vs =>
    ({ kind := .read, place := st.reached p } : Access).defined store st.reach.holding = true ∧
      store.get? (st.reached p) = some (.owned v) ∧ Retained st store ps vs
  | _, _ => False

def resultRead (st : Strand P) (p : Place) : RowEvent :=
  .access { kind := .read, place := st.reached p } none

private theorem collect (st : Strand P) (store : Store) (ps : List Place) (vs : List Owned)
    (kept : Retained st store ps vs) (k : List Held → Row P) (acc : List RowEvent) :
    execRow st.reach (readResults ps k) store acc =
      execRow st.reach (k (vs.map Held.owned)) store (acc ++ ps.map (resultRead st)) := by
  induction ps generalizing vs k acc with
  | nil =>
    cases vs with
    | nil => simp [readResults]
    | cons => exact False.elim kept
  | cons p ps ih =>
    cases vs with
    | nil => exact False.elim kept
    | cons v vs =>
      obtain ⟨hd, hv, rest⟩ := kept
      unfold Strand.reached at hd hv
      simp only [readResults, execRow, hd, hv, List.map_cons]
      rw [ih vs rest]
      simp [resultRead, Strand.reached]

private theorem write_results (st : Strand P) (s : StrandId) (dst : List Place)
    (vs : List Held) (m n : Machine P)
    (ok : writePairs m s st.writes ((dst.map st.reached).zip vs) = .ok n)
    (next : P) (acc : List RowEvent) :
    ∃ ws, execRow st.reach (writeAll (dst.zip vs) (.finish (.goto next))) m.store acc =
      .ok n.store (acc ++ ws) (.goto next) := by
  induction dst generalizing vs m acc with
  | nil =>
    simp [writePairs] at ok
    subst n
    exact ⟨[], by simp [writeAll, execRow]⟩
  | cons p ps ih =>
    cases vs with
    | nil =>
      simp [writePairs] at ok
      subst n
      exact ⟨[], by simp [writeAll, execRow]⟩
    | cons v vs =>
      simp only [List.map_cons, List.zip_cons_cons, writePairs] at ok
      cases h : lifecycleWrite m s st.writes (st.reached p) v with
      | error e => simp [h] at ok
      | ok m' =>
        rw [h] at ok
        let a : Access := { kind := .write, place := st.reached p }
        let events := RowEvent.ofWrite a a.place v
        obtain ⟨ws, hw⟩ := ih vs m' ok (acc ++ events)
        refine ⟨events ++ ws, ?_⟩
        simp only [lifecycleWrite] at h
        split at h
        · rename_i store hd hp
          cases h
          have hs (x : Machine P) (ks : List EvKind) : (x.emit s ks).store = x.store := by
            unfold Machine.emit
            split <;> rfl
          rw [hs] at hw
          unfold Strand.reached Strand.writes at hd
          unfold Strand.reached at hp
          simp only [List.zip_cons_cons, writeAll, execRow, hd, hp, ← List.append_assoc]
          exact hw
        · contradiction

/-- The replacement reads from the original store, then has the store of
the return's writes. Its extra reads precede all write events. -/
theorem copyRow_return (st : Strand P) (s : StrandId) (src dst : List Place)
    (vs : List Owned) (m n : Machine P) (next : P)
    (len : src.length = dst.length) (kept : Retained st m.store src vs)
    (ok : writePairs m s st.writes ((dst.map st.reached).zip (vs.map Held.owned)) = .ok n) :
    ∃ ws, execRow st.reach (copyRow src dst next) m.store [] =
      .ok n.store (src.map (resultRead st) ++ ws) (.goto next) := by
  rw [copyRow, ← len, List.take_length, collect st m.store src vs kept, List.nil_append]
  exact write_results st s dst _ m n ok next _

/-- At the second call, copying the retained values gives the store of
returning those values and goes on where that call would resume. -/
theorem deduped_return {T C : Type} [Code C P] {c c' : C} {r : Realization T P}
    {fn : String} {i j : Nat} (dedup : DedupedAt c c' r fn i j)
    {p q : P} (hi : r.site p = some (fn, i)) (hj : r.site q = some (fn, j))
    {act : ActId} {a : StrandReach} {u u' v' : Store} {es fs : List RowEvent}
    {st : Strand P} {s : StrandId} {m n : Machine P} {vs : List Owned}
    {x y : Control P} {first second : CallEnd P}
    (hx : execRow a (Code.rowAt c p act) u [] = .ok u' es x)
    (hy : execRow st.reach (Code.rowAt c q act) m.store [] = .ok v' fs y)
    (ex : callEnd x = some first) (ey : callEnd y = some second)
    (kept : Retained st m.store first.dests vs)
    (ok : writePairs m s st.writes ((second.dests.map st.reached).zip (vs.map Held.owned)) = .ok n) :
    ∃ ws, execRow st.reach (Code.rowAt c' q act) m.store [] =
      .ok n.store (first.dests.map (resultRead st) ++ ws) (.goto second.next) := by
  obtain ⟨src, dst, resume, len, row, left, right⟩ := dedup.2.2.2.2 q act hj
  obtain ⟨f, hf, rfl⟩ := (left p hi).exec hx
  obtain ⟨g, hg, rfl, rfl⟩ := right.exec hy
  rw [ex] at hf
  rw [ey] at hg
  cases hf
  cases hg
  rw [row]
  exact copyRow_return st s _ _ vs m n _ len kept ok

end Kernel.CallProof
