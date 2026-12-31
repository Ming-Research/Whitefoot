module

public import Whitefoot.KeyCursor

/-! # Consuming the bytes of a reached key -/

@[expose] public section


namespace Kernel.RowProgress
variable {T I P : Type} [Journal T] {tc : TypeCells T} {input : Input T}
  {K : List Held → (I → Row P) → Prop}

/-- From every cursor whose answers begin with those the row has used, the
row goes on through the rest of them. -/
def Ready (tc : TypeCells T) (input : Input T) (K : List Held → (I → Row P) → Prop)
    (s : WalkState T) (used : List Held) (ev : I → Row P) : Prop :=
  ∀ xs prior, Cursor tc input s xs prior → input.values = used ++ xs → Follows K xs ev

theorem rules : Rules tc input.actor (Ready tc input K) where
  read _ _ _ _ _ _ _ ne next _ _ cur all := .read fun v rest eq => by
    subst_vars
    obtain ⟨fit,c⟩ := cur.next ne
    exact next v fit _ _ c (by rw [all,List.append_assoc]; rfl)
  consume _ _ _ _ _ _ _ _ ne next _ _ cur all := .consume fun v rest eq => by
    subst_vars
    obtain ⟨fit,c⟩ := cur.next ne
    exact next v fit _ _ c (by rw [all,List.append_assoc]; rfl)
  write _ _ _ _ _ h _ _ cur all := .write (h _ _ cur all)
  outside _ _ _ ne _ _ _ _ := .outside ne
  key site t ss used base ps ds k found listed next xs prior cur all := by
    obtain ⟨size,same⟩ := cur.before all
    obtain ⟨flat,ok,advance⟩ := cur.block (site := site) (tail := t) rfl listed rfl size
      (by rw [same]; exact found)
    apply bytes ps k ok
    intro taken left split length accept key ran
    obtain ⟨after,c⟩ := advance taken left split length accept
    exact next key taken length ran left after c (by rw [all,split,List.append_assoc])

end Kernel.RowProgress
