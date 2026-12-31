module

public import Whitefoot.SiteViewsFormed

/-! # Tracking an ordinary source contribution into a member view [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

/-- The constructors used by a place or substituted row. A binding
declaration is a separate contribution even when it names the same root. -/
inductive OrdinaryContribution (c : MemberCtx) (p : SPos) : FootAccess SitePlace → Prop
  | plain (u : Use) : OrdinaryContribution c p { use := u, place := none }
  | access (u : Use) (q : ResolvedPlace) : OrdinaryContribution c p (c.access p u q)
  | called (u : Use) (q : ResolvedPlace) (i : Nat) (fn param : String) :
      OrdinaryContribution c p { c.access p u q with use := .callWrite i fn param }

variable {c : MemberCtx} {p : SPos} {a : FootAccess SitePlace}

theorem OrdinaryContribution.nondefining (h : OrdinaryContribution c p a) : a.defines = false := by
  cases h <;> rfl

theorem OrdinaryContribution.target (c : MemberCtx) (p : SPos) (entry : Bool) (u : Use) (t : Tree) :
    EachAccess (OrdinaryContribution c p) (c.placeAccess p entry u t) := by
  unfold MemberCtx.placeAccess
  split
  · exact EachAccess.nil
  refine EachAccess.flatMap fun q _ => ?_
  cases q with
  | some q => exact EachAccess.one (.access u q)
  | none => exact EachAccess.append (EachAccess.one (.plain u)) (EachAccess.one (.plain .read))

theorem OrdinaryContribution.call (c : MemberCtx) (p : SPos) (entry : Bool) (fn : String)
    (args : List (String × Tree)) :
    EachAccess (OrdinaryContribution c p) (c.calleeRow p entry fn args) := by
  unfold MemberCtx.calleeRow
  split
  · exact EachAccess.one (.plain .write)
  refine EachAccess.flatMap fun e _ => EachAccess.map fun q => ?_
  cases q with
  | none => exact .plain _
  | some q =>
    dsimp only
    split
    · split
      · exact .called _ q _ _ _
      · exact .access _ q
    · exact .access _ q

private theorem tell_write (x : MemberCtx.Accumulation) (u : FootAccess SitePlace) :
    (x.tell u).place = u.place ∧ (x.tell u).own = u.own ∧ (x.tell u).defines = u.defines ∧
      (x.tell u).use.writes = u.use.writes := by
  unfold MemberCtx.Accumulation.tell
  split
  · rename_i use
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · split
      · rw [use]
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only
        split <;> rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i use
    split
    · rw [use]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fold_write (xs : List MemberCtx.Accumulation) (l : List (FootAccess SitePlace))
    (mem : a ∈ l) :
    ∃ b ∈ xs.foldl (fun entries x => entries.map x.tell) l,
      b.place = a.place ∧ b.own = a.own ∧ b.defines = a.defines ∧ b.use.writes = a.use.writes := by
  induction xs generalizing l a with
  | nil => exact ⟨a, mem, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb, place, own, defn, mode⟩ :=
      ih (a := x.tell a) (l.map x.tell) (List.mem_map.mpr ⟨a, mem, rfl⟩)
    obtain ⟨eq, same, kept, writes⟩ := tell_write x a
    exact ⟨b, hb, place.trans eq, own.trans same, defn.trans kept, mode.trans writes⟩

theorem OrdinaryContribution.in_view (h : OrdinaryContribution c p a)
    (pos : p ∈ c.member.positions c.f) {t : Tree} (stmt : c.stmt? p = some t)
    (raw : a ∈ c.plainAccesses p t) (own : a.own = false) (writes : a.use.writes = true) :
    ∃ b ∈ c.view.accesses, b.place = a.place ∧ b.own = false ∧ b.defines = false ∧ b.use.writes = true := by
  obtain ⟨b, mem, place, ext, flag, mode⟩ := fold_write (c.accumulates p t) _ raw
  refine ⟨b, List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, pos, ?_⟩), place,
    ext.trans own, flag.trans h.nondefining, mode.trans writes⟩
  rw [MemberCtx.statementAccesses, stmt]
  exact List.mem_append_left _ mem

#print axioms OrdinaryContribution.in_view

end Kernel.CallProof
