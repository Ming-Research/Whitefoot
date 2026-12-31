module

public import Whitefoot.Interpreter

/-!
# What every event of a machine's trace is

`KindsAll K m` says that the kind of every event `m` has recorded meets `K`.
Appending events that meet it, counting claims and marking events as the
host's keep it.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {P : Type} {K : EvKind → Prop} {m n : Machine P}

/-- Whether every event a machine has recorded is of a kind that meets `K`. -/
def KindsAll (K : EvKind → Prop) (m : Machine P) : Prop := ∀ e ∈ m.trace.toList, K e.kind

namespace KindsAll

theorem of_trace (eq : n.trace = m.trace) (h : KindsAll K m) : KindsAll K n := by
  intro e he
  rw [eq] at he
  exact h e he

private theorem trace_append (b : Array Event) (l : List Event) : (b ++ l.toArray).toList = b.toList ++ l := by
  simp

theorem emit {y : StrandId} {ks : List EvKind} (hs : ∀ k ∈ ks, K k) (h : KindsAll K m) :
    KindsAll K (m.emit y ks) := by
  have eq : (m.emit y ks).trace = m.trace ∨ (m.emit y ks).trace =
      m.trace ++ (ks.map fun k => ({ strand := y, kind := k, origin := m.originOf y } : Event)).toArray := by
    unfold Machine.emit
    split
    · exact .inr rfl
    · exact .inl rfl
  rcases eq with eq | eq
  · exact h.of_trace eq
  · intro e he
    rw [eq, trace_append] at he
    rcases List.mem_append.mp he with old | new
    · exact h e old
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp new
      exact hs k hk

theorem claims (h : KindsAll K m) (accs : List Access) : KindsAll K (m.noteClaims accs) := by
  induction accs generalizing m with
  | nil => exact h
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> (try split) <;> exact h

theorem mark (h : KindsAll K m) (n : Nat) : KindsAll K (m.markHost n) := by
  intro e he
  simp only [Machine.markHost, Array.toList_append, Array.toList_map, Array.toList_extract,
    List.extract_eq_take_drop] at he
  rcases List.mem_append.mp he with old | new
  · exact h e (List.mem_of_mem_drop (List.mem_of_mem_take old))
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
    exact h d (List.mem_of_mem_drop (List.mem_of_mem_take hd))

end KindsAll

end Kernel
