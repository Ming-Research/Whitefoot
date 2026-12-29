import Whitefoot.ConcurrencyProof.JoinCopies
import Whitefoot.SafetyProof.SourceValues
import Whitefoot.SafetyProof.MemberFirstRow
import Whitefoot.SafetyProof.MemberBinder

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
  {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  {w : Witness R} {run : RunTo (R.started src start received) env ms p}
  {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}

/-- Recover the selected child and its inherited rights before specializing
to a counted launch. The saved endpoints determine the only possible counter
at every cut where that binding has not been replaced or consumed. -/
theorem firstIteration (values : BirthValues w src start received run L)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q) :
    ∃ child : Strand SourcePt, ∃ f : Frame SourcePt,
      (ms (j+1)).strand? y = some child ∧ child.frames.head? = some f ∧
      f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧
      child.reach.holding = st.reach.holding ∧ child.writes = st.reach.writeHolding ∧
      ∀ site, (R.code src).siteAt g.point = some site → site.form ≠ .run →
        ∃ fn pi lo hi refs inside,
          (R.code src).base.source.fn? site.fn = some fn ∧ posInfo fn site.first = some pi ∧
          g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
          lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2^64 ∧
          ∀ h counter, DescribeProof.RootTypes.Counts fn site.first h → h.counted = some counter →
            let root := Root.binding f.act counter.root
            ∀ row s events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
              (ms (j+1)).store row s events →
              (∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) →
              ∀ z, s.root? root = some (.owned (.int 64 false z)) ↔ z = lo + k.index := by
  obtain ⟨child, look, _, holding, writes, _, _⟩ := childAccess L
  have eq := Option.some.inj (look.symm.trans values.child)
  subst child
  let f := Launch.childFrame g.origin (((ms j).counts g.origin).started + k.index) (es[k.index]'L.index)
  obtain ⟨point, act⟩ := firstFrame (f := f) L batch values.child rfl
  refine ⟨_, f, values.child, rfl, point, act, holding, writes, ?_⟩
  intro site atSite loop
  obtain ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,get,bounds⟩ := values.iteration site atSite loop
  refine ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,?_⟩
  intro h counter counts counted
  dsimp only
  intro row s events path kept z
  rw [untouchedRoot path kept]
  change (ms (j+1)).store.root? (.binding f.act counter.root) = _ ↔ _
  rw [act, countedRoot counts counted pos, get]
  simp [eq_comm]

#print axioms firstIteration

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  (L : MemberLaunch code env ms p j st g es cs q y k)
  (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
  (lookup : (ms (j+1)).strand? y = some child)
  {row : Row SourcePt} {s : Store} {events : List RowEvent}
  (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
  (dest : Place)
  (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)

include L batch lookup path kept in
theorem firstHit {c : CellPlaces} {dst : Place}
    (hit : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = some (c,dst)) :
    ∃ i cl, cs[i]? = some cl ∧ c = cl.places ∧ dst = copyPlace (y,0) i ∧
      (child.reached dest).root = dst.root ∧
      (∀ n, (child.reached dest).root = (copyPlace (y,0) n).root → n = i) ∧
      s.get? (child.reached dest) = StorePut.descend cl.family.initialCopy ((c.below dest).getD []) := by
  have copies : ∀ i cl, cs[i]? = some cl →
      (ms (j+1)).store.root? (copyPlace (y,0) i).root = cl.initialCopy := by
    intro i cl found
    rw [L.id]
    exact batch.batch.copies k.index _ (List.getElem?_eq_getElem L.index) i cl found
  obtain ⟨i,cl,found,cell,number,initial⟩ := copyHit L copies dest c dst hit
  obtain ⟨other,atChild,_,_,_,_,route⟩ := childAccess L
  have same := Option.some.inj (atChild.symm.trans lookup)
  subst other
  have addr := route dest
  rw [hit] at addr
  have root : (child.reached dest).root = dst.root := by rw [addr]
  refine ⟨i,cl,found,cell,number,root,?_,?_⟩
  · intro n eq
    exact Segments.copyRoot_inj (eq.symm.trans (root.trans (congrArg Place.root number)))
  · have value : (ms (j+1)).store.get? dst = cl.family.initialCopy := by
      subst dst
      exact initial
    rw [keptSince .entry path (Nat.zero_le _) _ kept, addr, StorePut.get?_append, value]

include L lookup path kept in
theorem firstMiss (miss : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = none)
    (live : (ms j).store.rootExists (st.reached dest).root = true) :
    child.reached dest = st.reached dest ∧
    s.get? (child.reached dest) = (ms j).store.get? (st.reached dest) := by
  obtain ⟨other,atChild,addr,initial⟩ := copyMiss L dest miss live
  have same := Option.some.inj (atChild.symm.trans lookup)
  subst other
  exact ⟨addr, (keptSince .entry path (Nat.zero_le _) _ kept).trans initial⟩

include L lookup in
/-- A hit reaches a private binding. Only a miss needs the starter's
permission, for the same kind of access and with both flags intact. -/
theorem firstAdmission (access : Access)
    (allowed : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers access.place) = none →
      ({access with place := st.reached access.place} : Access).admitted
        (if access.kind == .read then st.reach.holding else st.writes) = true) :
    ({access with place := child.reached access.place} : Access).admitted
      (if access.kind == .read then child.reach.holding else child.writes) = true := by
  obtain ⟨other,found,_,holding,writes,_,route⟩ := childAccess L
  have same := Option.some.inj (found.symm.trans lookup)
  subst other
  have addr := route access.place
  cases hit : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers access.place) with
  | none =>
    rw [hit] at addr
    rw [addr, holding, writes]
    exact allowed hit
  | some pair =>
    obtain ⟨cell,dst⟩ := pair
    rw [hit] at addr
    have mem := List.mem_of_find?_eq_some hit
    unfold newCopies at mem
    obtain ⟨⟨i,cl⟩,_,eq⟩ := List.mem_map.mp mem
    have number : copyPlace (y,0) i = dst := (Prod.mk.inj eq).2
    rw [addr, ← number]
    rfl

#print axioms firstAdmission
#print axioms firstHit
#print axioms firstMiss

end Kernel.MemberEntry
