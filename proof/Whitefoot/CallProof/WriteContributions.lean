module

public import Whitefoot.CellStatements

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
    {i : Nat} (mem : l[i]? = some a) :
    ∃ b, (xs.foldl (fun entries x => entries.map x.tell) l)[i]? = some b ∧
      b.place = a.place ∧ b.own = a.own ∧ b.defines = a.defines ∧ b.use.writes = a.use.writes := by
  induction xs generalizing l a with
  | nil => exact ⟨a, mem, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb, place, own, defn, mode⟩ :=
      ih (a := x.tell a) (l.map x.tell) (by rw [List.getElem?_map, mem]; rfl)
    obtain ⟨eq, same, kept, writes⟩ := tell_write x a
    exact ⟨b, hb, place.trans eq, own.trans same, defn.trans kept, mode.trans writes⟩

/-- An indexed statement and raw contribution determine the offset
in the final member, including misuses on preceding statements. -/
theorem statement_entry_at {before after : List SPos} {t : Tree} {i : Nat}
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some t) (raw : (c.plainAccesses p t)[i]? = some a) :
    ∃ b, c.view.accesses[(before.flatMap c.statementAccesses).length + i]? = some b ∧
      b.place = a.place ∧ b.own = a.own ∧ b.defines = a.defines ∧ b.use.writes = a.use.writes := by
  obtain ⟨b, listed, facts⟩ := fold_write (c.accumulates p t) _ raw
  refine ⟨b, ?_, facts⟩
  change (c.accesses ++ c.unseen)[_]? = _
  rw [MemberCtx.accesses, positions, List.flatMap_append, List.flatMap_cons, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.append_assoc, MemberCtx.statementAccesses, stmt]
  simp only [List.append_assoc]
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp listed).1]

theorem OrdinaryContribution.linked (c : MemberCtx) (p : SPos) (entry : Bool) (n : Tree) :
    EachAccess (OrdinaryContribution c p) (c.linkedRow p entry n) := by
  unfold MemberCtx.linkedRow
  split
  · exact EachAccess.one (.plain .write)
  refine EachAccess.append (EachAccess.flatMap fun _ _ => EachAccess.map fun q => ?_)
    (EachAccess.map fun _ => .plain .read)
  cases q with
  | none => exact .plain _
  | some q => exact .access _ q

theorem OrdinaryContribution.in_view (h : OrdinaryContribution c p a)
    (pos : p ∈ c.member.positions c.f) {t : Tree} (stmt : c.stmt? p = some t)
    (raw : a ∈ c.plainAccesses p t) (own : a.own = false) (writes : a.use.writes = true) :
    ∃ b ∈ c.view.accesses, b.place = a.place ∧ b.own = false ∧ b.defines = false ∧ b.use.writes = true := by
  obtain ⟨_, at_⟩ := List.getElem?_of_mem raw
  obtain ⟨b, listed, place, ext, flag, mode⟩ := fold_write (c.accumulates p t) _ at_
  have mem := List.mem_of_getElem? listed
  refine ⟨b, List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, pos, ?_⟩), place,
    ext.trans own, flag.trans h.nondefining, mode.trans writes⟩
  rw [MemberCtx.statementAccesses, stmt]
  exact List.mem_append_left _ mem

/-- A declaration strictly within a member is its own. This statement
only locates the declaration and makes no claim about repeated execution. -/
theorem external_declaration {m : SoloMember} {f : SourceFn} {r : String}
    (pos : p ∈ m.positions f) (bound : r ∈ declaredBy f p)
    (external : (declaredInside m f).contains r = false) : p = m.region := by
  refine Classical.byContradiction fun ne => ?_
  have inner : r ∈ declaredInside m f := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨p, pos, List.mem_append_left _ ?_⟩
    simpa [ne] using bound
  simp [inner] at external

/-- The position in the concrete launch view is determined by the
source member index, the preceding statements and the raw ordinal. -/
theorem launch_entry_at {base : SourceCodeK} {pt : SourcePt} {s : SourceSite}
    {f : SourceFn} {m : SoloMember} {i : Nat} {before after : List SPos} {t : Tree} {h : Nat}
    (here : (siteCodeOf base).siteAt pt = some s) (fn : base.source.fn? s.fn = some f)
    (atIndex : s.solo[if s.form = .run then i else 0]? = some m)
    (ctx : c = s.ctx base.params base.source f m)
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some t) (raw : (c.plainAccesses p t)[h]? = some a) :
    ∃ b, (((siteCodeOf base).launchView pt).member i).accesses[
      (before.flatMap c.statementAccesses).length + h]? = some b ∧
      b.place = a.place ∧ b.own = a.own ∧ b.defines = a.defines ∧ b.use.writes = a.use.writes := by
  obtain ⟨x, made, eq⟩ := launchView_memberOf here fn (i := i) atIndex
  have same : x.1 = c.view := by rw [ctx]; exact memberOf_view made
  rw [eq, same]
  exact statement_entry_at positions stmt raw

#print axioms launch_entry_at
#print axioms external_declaration
#print axioms OrdinaryContribution.in_view

end Kernel.CallProof
