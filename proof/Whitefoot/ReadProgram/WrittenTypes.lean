module

public import Whitefoot.ReadProgram.DeclarationRows
public import Whitefoot.StateCallLengths

@[expose] public section


namespace Kernel.ReadProgram

private theorem path_read {T : Type} [TypeSys T] {params : List (BoundaryParam T)} {row : EffRow}
    (ok : eff1Check params row = none) {e : Entry} (mem : e ∈ row) {p : BoundaryParam T}
    (atRoot : params.find? (·.name == e.root) = some p) : firstUnsupplied p.type e.steps 0 = none := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have inRange := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1
  unfold eff1Check at ok
  dsimp only at ok
  have entry := List.filterMap_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.head?_eq_none_iff.mp ok)).1).1 i inRange
  simp only [hi,atRoot,Option.bind_some] at entry
  split at entry
  · contradiction
  split at entry
  · contradiction
  cases h : firstUnsupplied p.type e.steps 0 with
  | none => rfl
  | some k => simp [Entry.unsupplied,h] at entry

private theorem traverse (b : Built) (base : Ty) (ss : List RStep) (i : Nat) :
    letI := b.typeSys
    firstUnsupplied base ss i = none → ∃ t, ss.foldlM (l3Step b.inv) base = some t := by
  letI := b.typeSys
  induction ss generalizing base i with
  | nil => exact fun _ => ⟨_,rfl⟩
  | cons s ss ih =>
    intro h
    rw [firstUnsupplied] at h
    split at h
    · rename_i t get
      change l3Step b.inv base s = some t at get
      rw [List.foldlM_cons,get]
      exact ih t _ h
    · contradiction

theorem written_read (b : Built) {params : List (BoundaryParam Ty)} {row : EffRow}
    {rs : List (String × Ty)} (ok : letI := b.typeSys; eff1Check params row = none)
    (agree : ∀ x ∈ (params.filter fun p => p.mode != .owned).map (·.name),
      rs.lookup x = (params.find? (·.name == x)).map (·.type)) :
    ∃ ts, writtenTypes b.inv rs row = some ts := by
  letI := b.typeSys
  have each (e : Entry) (mem : e ∈ row) :
      ∃ t, ((rs.lookup e.root).bind fun t => e.steps.foldlM (l3Step b.inv) t) = some t := by
    have named := (eff1Check_entry ok mem).1
    rw [agree _ named]
    cases eq : params.find? (·.name == e.root) with
    | none =>
      obtain ⟨p,hit,name⟩ := List.mem_map.mp named
      have ne := List.find?_eq_none.mp eq p (List.mem_filter.mp hit).1
      simp [name] at ne
    | some p => exact traverse b p.type e.steps 0 (path_read ok mem eq)
  unfold writtenTypes
  have sub : row.filter (·.cat == .writes) ⊆ row := fun _ h => (List.mem_filter.mp h).1
  generalize row.filter (·.cat == .writes) = es at sub ⊢
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨x,h⟩ := each e (sub List.mem_cons_self)
    obtain ⟨xs,k⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    rw [List.mapM_cons,h,k]
    exact ⟨_,rfl⟩

theorem all_referents (ps : List (BoundaryParam Ty)) (x : String) :
    (ps.map fun p => (p.name,p.type)).lookup x = (ps.find? (·.name == x)).map (·.type) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases eq : x = p.name
    · simp [eq]
    · simp [List.lookup_cons,show (x == p.name) = false by simp [eq],Ne.symm eq,ih]

end Kernel.ReadProgram
