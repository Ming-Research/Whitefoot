module

public import Whitefoot.CopyNames
public import Whitefoot.ConcurrencyProof.TraceKinds

/-!
# The references a machine's operations record

`RefsOpen m n` says that `n`, which an operation makes of `m`, has recorded
only references that select no place of a member's copy or of a temporary where
`m` has (`EvKind.Open`). Each operation the step function composes is so where
the values it writes are (`Held.Plain`).
`ConcurrencyProof/CopiesUnnamed.lean` carries that along an execution.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {P : Type}

/-- `n` has recorded no reference to a copy or a temporary where `m` has not. -/
def RefsOpen (m n : Machine P) : Prop := KindsAll EvKind.Open m → KindsAll EvKind.Open n

namespace RefsOpen

variable {m n u : Machine P} {y : StrandId} {hs : List ObjId} {p : Place} {v : Held} {ps : List Pending}

theorem same (eq : n.trace = m.trace) : RefsOpen m n := KindsAll.of_trace eq

theorem trans (h : RefsOpen m n) (h' : RefsOpen n u) : RefsOpen m u := fun old => h' (h old)

theorem emit {ks : List EvKind} (open_ : ∀ k ∈ ks, k.Open) : RefsOpen m (m.emit y ks) := KindsAll.emit open_

theorem none_ : ∀ k ∈ ([] : List EvKind), k.Open := fun _ h => by cases h

theorem more {k : EvKind} {ks : List EvKind} (h : k.Open) (rest : ∀ x ∈ ks, x.Open) : ∀ x ∈ k :: ks, x.Open := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact rest x hx

/-- An event of a kind that binds no reference. -/
theorem one {k : EvKind} (h : k.Open) : RefsOpen m (m.emit y [k]) := emit (more h none_)

theorem ends {act : ActId} : ∀ k ∈ activationEnd m act, k.Open := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  exact True.intro

theorem maps {A : Type} {f : A → EvKind} {l : List A} (h : ∀ a, (f a).Open) : ∀ k ∈ l.map f, k.Open := by
  intro k hk
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
  exact h a

theorem flat {A : Type} {f : A → List EvKind} {l : List A} (h : ∀ a ∈ l, ∀ k ∈ f a, k.Open) :
    ∀ k ∈ l.flatMap f, k.Open := by
  intro k hk
  obtain ⟨a, ha, hk⟩ := List.mem_flatMap.mp hk
  exact h a ha k hk

/-- One event more. -/
theorem pushed {e : Event} (eq : n.trace = m.trace.push e) (h : e.kind.Open) : RefsOpen m n := by
  intro old x hx
  rw [eq, Array.toList_push] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact old x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact h

/-- The parameters of an activation bound to plain values. -/
theorem binds {act : ActId} {args : List (String × Held)} (plain : ∀ a ∈ args, a.2.Plain) :
    ∀ k ∈ bindEvents act args, k.Open := by
  intro k hk
  obtain ⟨⟨x, w⟩, mem, eq⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, targets, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact (plain (x, w) mem).bound targets _

theorem ofWrite (ok : lifecycleWrite m y hs p v = .ok n) (plain : v.Plain) : RefsOpen m n := by
  unfold lifecycleWrite at ok
  dsimp only at ok
  split at ok
  · rename_i t _ _
    cases ok
    exact (same (n := { m with store := t }) rfl).trans (emit (plain.written _ _))
  · cases ok

theorem ofPairs : ∀ {ws : List (Place × Held)} {m : Machine P}, writePairs m y hs ws = .ok n →
    (∀ w, (∃ p, (p, w) ∈ ws) → w.Plain) → RefsOpen m n
  | [], _, ok, _ => by
    rw [writePairs] at ok
    cases ok
    exact same rfl
  | (p, v) :: ws, m, ok, plain => by
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact (ofWrite hw (plain v ⟨p, List.mem_cons_self⟩)).trans
        (ofPairs ok fun w ⟨q, hq⟩ => plain w ⟨q, List.mem_cons_of_mem _ hq⟩)
    · cases ok

theorem ofCreate {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    (ok : Kernel.create m y hs o k w v p = .ok n) : RefsOpen m n := by
  unfold Kernel.create at ok
  dsimp only at ok
  refine trans ?_ (ofWrite ok (owned_plain _))
  exact fun old => KindsAll.emit (more True.intro (more True.intro none_)) (KindsAll.of_trace rfl old)

theorem ofShare {o : ObjId} (ok : Kernel.share m y hs o p = .ok n) : RefsOpen m n := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · refine trans ?_ (ofWrite ok (owned_plain _))
      exact fun old => KindsAll.emit (more True.intro none_) (KindsAll.of_trace rfl old)
    · cases ok
  · cases ok

theorem ofBegin {o : ObjId} (ok : beginStatement m y o = .ok n) : RefsOpen m n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact fun old => KindsAll.emit (more True.intro none_) (KindsAll.of_trace rfl old)
    · cases ok
  · cases ok

theorem ofBegins {os : List ObjId} (ok : beginStatements m y os = .ok n) : RefsOpen m n :=
  beginStatements_keeps (R := RefsOpen m) (fun _ kept one => kept.trans (ofBegin one)) (same rfl) ok

theorem ofEnd {o : ObjId} {r : Option Place} (ok : endHandle m y o r = .ok (n, ps)) : RefsOpen m n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;>
      · cases ok
        exact fun old => KindsAll.emit (more True.intro none_) (KindsAll.of_trace rfl old)

theorem ofEnds : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → RefsOpen m n
  | [], _, _, ok => by
    cases ok
    exact same rfl
  | o :: os, m, ps, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact (ofEnd first).trans (ofEnds rest)

theorem ofComplete : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → RefsOpen m n
  | [], _, _, ok => by
    cases ok
    exact same rfl
  | o :: os, m, ps, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact ((one (by exact True.intro)).trans (ofEnd first)).trans (ofComplete rest)

theorem ofClose {h d : Place} (ok : Kernel.close m y hs h d = .ok (n, ps)) : RefsOpen m n := by
  simp only [Kernel.close] at ok
  split at ok
  · refine trans ?_ (ofEnd ok)
    exact fun old => KindsAll.emit (more True.intro (more True.intro none_)) (KindsAll.of_trace rfl old)
  all_goals cases ok

theorem ofRelease {walk : Owned → List ObjId} (ok : Kernel.release walk m y p = .ok (n, ps)) : RefsOpen m n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have first : RefsOpen m (({ m with store := t } : Machine P).emit y
        [.access { kind := .consume, place := p }]) :=
      fun old => KindsAll.emit (more True.intro none_) (KindsAll.of_trace rfl old)
    split at ok
    · cases ok
      exact first
    · cases ok
      exact first
    · refine trans ?_ (ofEnds ok)
      split
      · exact first
      · exact first.trans (one True.intro)
  · cases ok

theorem ofLife {o : ObjId} {r : Option Place} (ok : endOfLife m y o r = .ok (n, ps)) : RefsOpen m n := by
  unfold endOfLife at ok
  split at ok
  · cases ok
  · rename_i ob _
    split at ok
    · cases ok
    · dsimp only at ok
      have first : RefsOpen m ((m.setObj o { ob with live := false }).emit y [.endOfLife o r.isSome]) :=
        fun old => KindsAll.emit (more True.intro none_) (KindsAll.of_trace rfl old)
      split at ok
      · split at ok
        · cases ok
          exact first
        · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · split at ok
            · cases ok
            · cases ok
              refine first.trans fun old => ?_
              exact KindsAll.emit (more True.intro (more True.intro none_)) (KindsAll.of_trace rfl old)

theorem ofReduce {r : StrandReach} {acts : List ActId} {c : CellPart}
    (ok : reduceCell m y r acts c = .ok n) : RefsOpen m n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact trans (emit (more (by exact True.intro) (maps fun _ => by exact True.intro))) (ofWrite ok (owned_plain _))
    · cases ok
  · split at ok
    · exact trans (emit (maps fun _ => by exact True.intro)) (ofWrite ok (owned_plain _))
    · cases ok
      exact emit (maps fun _ => True.intro)

theorem ofReduces {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat}
    (ok : reduceCells m y r acts i cells = .ok n) : RefsOpen m n :=
  reduceCells_keeps (R := RefsOpen m) ok
    (fun _ reads => emit fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      exact True.intro)
    (fun _ _ _ _ before first => before.trans (ofReduce first))

theorem ofResults {r : StrandReach} : ∀ {ids : List StrandId} {m : Machine P}, joinResults m y r ids = .ok n →
    (∀ st ∈ m.strands, ∀ h, st.result = some h → h.Plain) → RefsOpen m n
  | [], _, ok, _ => by
    cases ok
    exact same rfl
  | i :: is, m, ok, plain => by
    rw [joinResults] at ok
    split at ok
    · rename_i x look
      split at ok
      · rename_i d v _ hv
        split at ok
        · rename_i b hw
          refine (ofWrite hw (plain x (List.mem_of_find?_eq_some look) v hv)).trans (ofResults ok ?_)
          rw [lifecycleWrite_strands hw]
          exact plain
        · cases ok
      · cases ok
      · exact ofResults ok plain
    · exact ofResults ok plain

end RefsOpen

end Kernel
