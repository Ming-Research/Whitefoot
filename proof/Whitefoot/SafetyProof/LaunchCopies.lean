module

public import Whitefoot.SafetyProof.LaunchValues

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- Read the number out of the first redirect itself. A duplicate cell
later in the list cannot supply the copy. -/
theorem copyHit (L : MemberLaunch code env ms p j st g es cs q y k)
    (copies : ∀ i cl, cs[i]? = some cl →
      (ms (j+1)).store.root? (copyPlace (y,0) i).root = cl.initialCopy)
    (place : Place) (c : CellPlaces) (dst : Place)
    (first : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers place) = some (c,dst)) :
    ∃ i cl, cs[i]? = some cl ∧ c = cl.places ∧ dst = copyPlace (y,0) i ∧
      (ms (j+1)).store.root? dst.root = cl.family.initialCopy := by
  have mem := List.mem_of_find?_eq_some first
  unfold newCopies at mem
  obtain ⟨⟨i, cl⟩, listed, same⟩ := List.mem_map.mp mem
  obtain ⟨n, bound, eq⟩ := List.mem_iff_getElem.mp listed
  have lt : n < cs.length := by simpa using bound
  rw [List.getElem_zip, List.getElem_range] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  have atCell := List.getElem?_eq_getElem lt
  refine ⟨n, cs[n], atCell, rfl, rfl, ?_⟩
  rw [copies n _ atCell, Cell.initialCopy, (L.binding_cell (List.getElem_mem lt)).2]

theorem childAccess (L : MemberLaunch code env ms p j st g es cs q y k) :
    ∃ child, (ms (j+1)).strand? y = some child ∧ child.starter = st.id ∧
      child.reach.holding = st.reach.holding ∧ child.writes = st.reach.writeHolding ∧
      (st.reach.readOnly = true → child.writes = []) ∧
      ∀ place, child.reached place =
        match (newCopies cs (y,0)).find? (fun (c, _) => c.covers place) with
        | some (c, dst) => ⟨dst.root, dst.path ++ (c.below place).getD []⟩
        | none => st.reached place := by
  have ok := Launch.reachedValid L.begins.begins.running.1
  obtain ⟨_, _, _, ready⟩ := L.running
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have look := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem L.index)
  rw [L.id]
  obtain ⟨holding, writes, ro⟩ := childRights st.id g.origin cs st.reach
    (((ms j).counts g.origin).started + k.index) (es[k.index]'L.index)
  exact ⟨_, look, rfl, holding, writes, ro, childLookup _ _ _ _ _ _⟩

/-- After a miss the starter's ordered redirects decide the place. An
older copy can already have contributions. Keep its current contents. -/
theorem copyMiss (L : MemberLaunch code env ms p j st g es cs q y k) (place : Place)
    (miss : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers place) = none)
    (live : (ms j).store.rootExists (st.reached place).root = true) :
    ∃ child, (ms (j+1)).strand? y = some child ∧ child.reached place = st.reached place ∧
      (ms (j+1)).store.get? (child.reached place) = (ms j).store.get? (st.reached place) := by
  obtain ⟨child, look, _, _, _, _, reached⟩ := childAccess L
  have eq := reached place
  rw [miss] at eq
  refine ⟨child, look, eq, ?_⟩
  rw [eq]
  obtain ⟨_, _, _, ready⟩ := L.running
  have row := ready.row
  obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := code.code) row
  change execRow st.reach (Code.rowAt code.code g.point g.act) (ms j).store [] = _ at row
  rw [finish] at row
  change RowResult.ok (ms j).store [] (.overlap es cs q) = _ at row
  cases row
  have ok := Launch.reachedValid L.begins.begins.running.1
  have agree := L.installed.agrees (st.reached place) fun i _ name =>
    ready.apart ok live (Nat.le_add_right _ i) name
  exact (agree.2 _ (ov_covers_refl _)).symm

#print axioms copyHit
#print axioms childAccess
#print axioms copyMiss

end Kernel.MemberEntry
