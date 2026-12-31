module

public import Whitefoot.DescribeProof.Returns.WindowPairs

/-! # Comparing successful partial writes in operation-table order -/

@[expose] public section


namespace Kernel.DescribeProof.Returns.WindowPair

open WinFacts

variable {I : ChapterInput} {t td : Ty} {s sd : WinShape} {a b d e i z : Owned}
  {x y : WinResult}

theorem place_back {el : Ty} (pair : WindowPair I t s a b)
    (left : winPlaceBack.eval Layouts.machine [t, el] [a, z] = some x)
    (right : winPlaceBack.eval Layouts.machine [t, el] [b, z] = some y) :
    ∃ p q, x.windows = [p] ∧ y.windows = [q] ∧ PartialOutputs a q p := by
  obtain ⟨_, _, _, _, p, args, va, _, put, hx⟩ := placeBack_eval left
  obtain ⟨_, _, _, _, q, args', vb, _, stored, hy⟩ := placeBack_eval right
  cases args
  cases args'
  exact ⟨p, q, hx, hy, pair.append_tail va vb put stored⟩

theorem take_back (pair : WindowPair I t s a b)
    (left : winTakeBack.eval Layouts.machine [t] [a] = some x)
    (right : winTakeBack.eval Layouts.machine [t] [b] = some y) :
    ∃ p q, x.windows = [p] ∧ y.windows = [q] ∧ PartialOutputs a q p := by
  obtain ⟨_, _, _, _, p, args, va, _, put, hx⟩ := takeBack_eval left
  obtain ⟨_, _, _, _, q, args', vb, _, stored, hy⟩ := takeBack_eval right
  cases args
  cases args'
  refine ⟨p, q, hx, hy, pair.write va vb put stored ?_⟩
  intro size
  exact ⟨by rw [List.length_dropLast, List.length_dropLast, size], dropLast_origins size,
    dropLast_origins size.symm⟩

theorem clear (pair : WindowPair I t s a b)
    (left : winClear.eval Layouts.machine [t] [a] = some x)
    (right : winClear.eval Layouts.machine [t] [b] = some y) :
    x.windows = y.windows := by
  obtain ⟨_, _, _, _, args, va, put, hx⟩ := clear_eval left
  obtain ⟨_, _, _, _, args', vb, stored, hy⟩ := clear_eval right
  cases args
  cases args'
  rw [hx, hy, pair.same_elements va vb put stored]

theorem insert_at {idx el : Ty} (pair : WindowPair I t s a b) (filled : FilledReads t a b)
    (left : winInsertAt.eval Layouts.machine [t, idx, el] [a, i, z] = some x)
    (right : winInsertAt.eval Layouts.machine [t, idx, el] [b, i, z] = some y) :
    x.windows = y.windows := by
  obtain ⟨_, _, _, _, _, _, _, args, va, atA, _, _, put, hx⟩ := insertAt_eval left
  obtain ⟨_, _, _, _, _, _, _, args', vb, atB, _, _, stored, hy⟩ := insertAt_eval right
  cases args
  cases args'
  cases Option.some.inj (atA.symm.trans atB)
  rw [pair.elements filled va vb] at put
  rw [hx, hy, pair.same_elements va vb put stored]

theorem remove_at {idx : Ty} (pair : WindowPair I t s a b) (filled : FilledReads t a b)
    (left : winRemoveAt.eval Layouts.machine [t, idx] [a, i] = some x)
    (right : winRemoveAt.eval Layouts.machine [t, idx] [b, i] = some y) :
    x.windows = y.windows := by
  obtain ⟨_, _, _, _, _, _, _, args, va, atA, _, put, hx⟩ := removeAt_eval left
  obtain ⟨_, _, _, _, _, _, _, args', vb, atB, _, stored, hy⟩ := removeAt_eval right
  cases args
  cases args'
  cases Option.some.inj (atA.symm.trans atB)
  rw [pair.elements filled va vb] at put
  rw [hx, hy, pair.same_elements va vb put stored]

theorem append (src : WindowPair I t s a b) (dst : WindowPair I td sd d e)
    (filled : FilledReads t a b)
    (left : winAppend.eval Layouts.machine [td, t] [d, a] = some x)
    (right : winAppend.eval Layouts.machine [td, t] [e, b] = some y) :
    ∃ p q r, x.windows = [p, r] ∧ y.windows = [q, r] ∧ PartialOutputs d q p := by
  obtain ⟨_, _, _, _, _, _, p, r, args, vd, va, _, putD, putS, hx⟩ := append_eval left
  obtain ⟨_, _, _, _, _, _, q, _, args', ve, vb, _, storeD, storeS, hy⟩ := append_eval right
  cases args
  cases args'
  rw [src.elements filled va vb] at putD
  rw [← src.same_elements va vb putS storeS] at hy
  exact ⟨p, q, r, hx, hy, dst.append_tail vd ve putD storeD⟩

/-- Operand two is output one. Only the source has a filled selection. -/
theorem split_off (src : WindowPair I t s a b) (dst : WindowPair I td sd d e)
    (filled : FilledReads t a b)
    (left : winSplitOff.eval Layouts.machine [t, Ty.u64, td] [a, i, d] = some x)
    (right : winSplitOff.eval Layouts.machine [t, Ty.u64, td] [b, i, e] = some y) :
    ∃ r p q, x.windows = [r, p] ∧ y.windows = [r, q] ∧ PartialOutputs d q p := by
  obtain ⟨_, _, _, _, _, _, _, _, r, p, args, va, atA, vd, _, _, putS, putD, hx⟩ := splitOff_eval left
  obtain ⟨_, _, _, _, _, _, _, _, _, q, args', vb, atB, ve, _, _, storeS, storeD, hy⟩ := splitOff_eval right
  cases args
  cases args'
  cases Option.some.inj (atA.symm.trans atB)
  rw [src.elements filled va vb] at putS putD
  rw [← src.same_elements va vb putS storeS] at hy
  exact ⟨r, p, q, hx, hy, dst.append_tail vd ve putD storeD⟩

end Kernel.DescribeProof.Returns.WindowPair
