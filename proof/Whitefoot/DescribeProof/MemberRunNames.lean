import Whitefoot.DescribeProof.MemberRunTurn

/-!
# The exchange changed by a run

A call entry can leave the operand activation with the starter. Skip those
entries when identifying the first exchange. All other new frames have the
same reaching activation, so removing that family gives exactly the old
list with that family removed.
-/

namespace Kernel.DescribeProof.MemberStacks

def exceptBase (a : ActId) (xs : Members) : Members := xs.filter fun x => x.2.base != a

private theorem exceptAppend (a : ActId) (xs ys : Members) :
    exceptBase a (xs ++ ys) = exceptBase a xs ++ exceptBase a ys := List.filter_append _ _

private theorem columnNames (a : ActId) (fs tail : Frames)
    (base : ∀ f ∈ fs, ∀ w, f.point.inside = some w → w.base = a) :
    exceptBase a (runningMembers (fs ++ tail)) = exceptBase a (runningMembers tail) ∧
    (runningMembers (fs ++ tail) = runningMembers tail ∨
      ∃ f ∈ fs, ∃ w, f.point.inside = some w ∧ (f.act, w) ∈ runningMembers (fs ++ tail)) := by
  induction fs with
  | nil => exact ⟨rfl, .inl rfl⟩
  | cons f fs ih =>
    obtain ⟨same, front⟩ := ih fun g hg => base g (List.mem_cons_of_mem _ hg)
    cases inside : f.point.inside with
    | none =>
      simp only [List.cons_append, runningMembers, inside]
      refine ⟨same, front.imp_right ?_⟩
      rintro ⟨g, hg, rest⟩
      exact ⟨g, List.mem_cons_of_mem _ hg, rest⟩
    | some w =>
      have eq := base f List.mem_cons_self w inside
      refine ⟨?_, .inr ⟨f, List.mem_cons_self, w, inside, ?_⟩⟩
      · simpa [exceptBase, runningMembers, inside, eq, List.filter_filter] using same
      · rw [List.cons_append, runningMembers, inside]
        exact List.mem_cons_self

private theorem replaceNames {m u : Machine SourcePt} {x y : Strand SourcePt}
    (nd : (m.strands.map (·.id)).Nodup) (found : m.strand? x.id = some x)
    (id : y.id = x.id) (strands : u.strands = (m.setStrand y).strands)
    (a : ActId) (same : exceptBase a (runningMembers y.frames) = exceptBase a (runningMembers x.frames)) :
    exceptBase a u.running = exceptBase a m.running ∧
    (runningMembers y.frames = runningMembers x.frames → u.running = m.running) := by
  have go : ∀ ss : List (Strand SourcePt), ss ⊆ m.strands →
      let old := ss.flatMap fun z => runningMembers z.frames
      let new := (ss.map fun z => if z.id == y.id then y else z).flatMap fun z => runningMembers z.frames
      exceptBase a new = exceptBase a old ∧ (runningMembers y.frames = runningMembers x.frames → new = old) := by
    intro ss
    induction ss with
    | nil => exact fun _ => ⟨rfl, fun _ => rfl⟩
    | cons z zs ih =>
      intro sub
      obtain ⟨keep, all⟩ := ih fun _ hz => sub (List.mem_cons_of_mem _ hz)
      simp only [List.map_cons, List.flatMap_cons, exceptAppend]
      by_cases eq : z.id = y.id
      · have here := strand?_of_nodup nd (sub List.mem_cons_self)
        rw [eq, id, found] at here
        have zx := Option.some.inj here
        subst z
        simp only [id, beq_self_eq_true, ↓reduceIte]
        exact ⟨by rw [same, keep], fun e => by rw [e, all e]⟩
      · simp only [beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [keep], fun e => by rw [all e]⟩
  unfold Machine.running
  rw [strands]
  exact go _ (List.Subset.refl _)

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
  {f g : Frame SourcePt} {x : Strand SourcePt} {fs : Frames} {site : SourceSite}
  {fn : SourceFn} {es : Launch.Entries SourcePt} {next : SourcePt}

/-- The new exchange, if any, comes with its argument list and child index. -/
theorem RunTurn.names (turn : RunTurn b env m u s f g x fs site fn es next) (h : Located b.code m) :
    let a := reaching g.point.inside g.act
    exceptBase a u.running = exceptBase a m.running ∧
    (u.running = m.running ∨ ∃ (j : Nat) (e : SourcePt × Launch.Args) (w : MemberAt), es[j]? = some e ∧ e.1.inside = some w ∧ w.base = a ∧
      ((g.origin ++ [(m.counts g.origin).started + j], 0), w) ∈ u.running) := by
  let a := reaching g.point.inside g.act
  let col := Launch.column (Launch.childFrame g.origin) (m.counts g.origin).started es
  let tail := {g with point := next} :: fs
  let y := {Launch.tick x with frames := col ++ tail}
  have left := Launch.orderedExact turn.running turn.choice turn.step
  have strands : u.strands = (m.setStrand y).strands := by
    rw [left.strands, List.append_nil]
    rfl
  have base : ∀ z ∈ col, ∀ w, z.point.inside = some w → w.base = a := by
    intro z hz w inside
    obtain ⟨j, e, he, rfl⟩ := Launch.columnMem hz
    obtain ⟨p, _, made⟩ := SourceCopies.mapM_ok_mem turn.entries e (List.mem_of_getElem? he)
    change e.1.inside = some w at inside
    rcases (RunLaunches.entry_of made).role with ⟨call, _⟩ | ⟨v, member, _, _, eq⟩
    · rw [call] at inside
      cases inside
    · rw [member] at inside
      have vw : v = w := Option.some.inj inside
      exact vw ▸ eq
  have back : runningMembers tail = runningMembers x.frames := by
    rw [turn.running.frames]
    simp only [tail, runningMembers, turn.continuation]
  obtain ⟨same, front⟩ := columnNames a col tail base
  rw [back] at same front
  obtain ⟨kept, all⟩ := replaceNames h.inv.nd turn.running.lookup (y := y) rfl strands a same
  refine ⟨kept, front.imp (fun eq => all eq) ?_⟩
  rintro ⟨z, hz, w, inside, mem⟩
  have eq := base z hz w inside
  have post := left.parentAt (List.mem_of_find?_eq_some turn.running.lookup) rfl
  have running : (z.act, w) ∈ u.running :=
    List.mem_flatMap.mpr ⟨y, List.mem_of_find?_eq_some post, mem⟩
  obtain ⟨j, e, he, rfl⟩ := Launch.columnMem hz
  exact ⟨j, e, w, he, inside, eq, running⟩

#print axioms RunTurn.names

end Kernel.DescribeProof.MemberStacks
