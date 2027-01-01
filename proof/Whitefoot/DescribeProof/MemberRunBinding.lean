module

public import Whitefoot.DescribeProof.MemberRunEntry

/-!
# The step that supplied a stored reference

Follow the slot itself. The row that changed it may have passed the
value to a control, even when no source binding event names the slot.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ReadyArrivalsProof FrameReach

variable {c : Started SiteCode} {env : Env} {m u : Machine SourcePt} {src : StepSource}
  {v : Held} {a : ActId} {n : String}

def SuppliedBy (c : Started SiteCode) (m : Machine SourcePt) (src : StepSource)
    (a : ActId) (v : Held) : Prop :=
  ∃ x f fs, m.strand? src.concerns = some x ∧ x.pending = [] ∧ x.frames = f :: fs ∧
    (a = f.act ∨ ¬ FrameStep.Allocated m a ∨ ∀ p ∈ v.places, LocalTo [m.store] a [] p) ∧
    Named m x f.act v ∧ FrameReach.FromRow c m x v

theorem suppliedBy (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some u) (rows : RowsStayLocalIn c env u)
    (get : u.store.root? (.binding a n) = some v) (has : v.places ≠ []) :
    m.store.root? (.binding a n) = some v ∨ SuppliedBy c m src a v := by
  have h := struct_reaches reach
  rcases takenWithRows h.inv h.nd h.org step with
    ⟨_, eq⟩ | ⟨x, X, added, gone, B, look, _, more⟩
  · rw [eq] at get
    exact .inl get
  have refs := refs_reaches (MemberRestriction.localRows (.step _ _ _ src step (.refl _)) rows) reach
  have feeds := (more (supplied rows refs reach step (.refl _) x look)).1
  rcases feeds _ v get has with old |
      ⟨d, ks, A, b, i, top, clear, root, dest, named, row⟩
  · exact .inl old
  obtain ⟨rfl, rfl⟩ := Root.binding.inj root
  cases fr : x.frames with
  | nil => simp [FrameReach.keys, fr] at top
  | cons f fs =>
    simp only [FrameReach.keys, fr, List.map_cons, List.cons.injEq] at top
    have eq : f.act = d := congrArg Prod.fst top.1
    subst d
    exact .inr ⟨x, f, fs, look, clear, fr, dest, named, row.fromRow⟩

theorem lastBinding (has : v.places ≠ []) :
    ∀ {prior : ReadOrigins.History} {t : Machine SourcePt},
    Execution c env (t :: prior) → RowsStayLocalIn c env t →
    t.store.root? (.binding a n) = some v →
    (Machine.start c : Machine SourcePt).store.root? (.binding a n) = some v ∨
      ∃ u m before src, u :: m :: before <:+ t :: prior ∧ stepAt c env m src = some u ∧
        m.store.root? (.binding a n) ≠ some v ∧ u.store.root? (.binding a n) = some v ∧
        SuppliedBy c m src a v
  | [], t, ex, _, get => by
    change t = Machine.start c at ex
    exact .inl (ex ▸ get)
  | m :: before, t, ex, rows, get => by
    obtain ⟨⟨src, step⟩, earlier⟩ := execution_tail ex
    by_cases same : m.store.root? (.binding a n) = some v
    · have old := MemberRestriction.localRows (.step _ _ _ src step (.refl _)) rows
      rcases lastBinding has (prior := before) (t := m) earlier old same with initial |
          ⟨u, z, rest, from_, sub, made⟩
      · exact .inl initial
      exact .inr ⟨u, z, rest, from_, sub.trans (List.suffix_cons _ _), made⟩
    exact .inr ⟨t, m, before, src, List.suffix_refl _, step, same, get,
      (suppliedBy (newest_reached earlier) step rows get has).resolve_left same⟩

#print axioms suppliedBy
#print axioms lastBinding

end Kernel.DescribeProof.MemberStacks
