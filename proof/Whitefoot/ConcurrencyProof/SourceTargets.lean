module

public import Whitefoot.ConcurrencyProof.SourceDomains
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.CellStatements

/-! # Source targets before and during a join

A pending join obtains its cells from an actual row. This also constrains
every layer installed in a child, even if the child has since returned. -/

@[expose] public section


namespace Kernel.SourceDomains

open JoinProtection

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt}

def Pending (m : Machine SourcePt) : Prop :=
  ∀ s st, m.strand? s = some st → ∀ ids cells next,
    st.mode = .joining ids cells next → OnePlaceCells cells

private theorem pending (reach : Reaches c env (Machine.start c) m) : Pending m := by
  refine reaches_invariant Pending ?_ ?_ reach
  · intro s x look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  intro a b src past ih step s x look ids cells next mode
  rcases SerialJoins.records past step look with
    same | ⟨y, _, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
  · exact ih s x same ids cells next mode
  · rcases entered ids cells next mode with ⟨_, eq⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, row, how⟩
    · exact ih s y old ids cells next (eq.symm.trans mode)
    rcases how with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · simp [OnePlaceCells]
    exact (declarations (c := c) row).1
  · exact (never ids cells next mode).elim
  · cases run.symm.trans mode

private theorem layers (reach : Reaches c env (Machine.start c) m) :
    ∀ z ∈ m.strands, ∀ e ∈ z.redirect, e.1.elements = none := by
  refine reaches_invariant (fun a => ∀ z ∈ a.strands, ∀ e ∈ z.redirect, e.1.elements = none) ?_ ?_ reach
  · intro z hz
    cases List.mem_singleton.mp hz
    simp
  intro a b src past ih step z hz
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, now, fol, all⟩ | same
  · have prior := ih x (List.mem_of_find?_eq_some get)
    rcases all z hz with was | rfl | born
    · exact ih z was
    · rw [fol.same.redirect]
      exact prior
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · simp [empty]
    rw [ReplayPlaces.redirectOf, fol.same.redirect] at shape
    rw [shape]
    intro e mem
    rcases List.mem_append.mp mem with here | old
    · obtain ⟨i, hi, rfl⟩ := (inLayer (z := z.id) (cells := cells)).mp here
      exact pending (past.tail step) _ X now ids cells next mode _ (List.getElem_mem hi)
    exact prior e old
  · rw [same] at hz
    exact ih z hz

theorem reached_path (reach : Reaches c env (Machine.start c) m)
    {st : Strand SourcePt} (mem : st ∈ m.strands) {q : Place} (whole : q.path = []) :
    (st.reached q).path = [] := by
  unfold Strand.reached
  rw [Lineage.reachRedirect]
  unfold Place.redirectBy
  split
  · rename_i cl dest hit
    have here := List.mem_of_find?_eq_some hit
    have one : cl.elements = none := layers reach st mem _ here
    have empty : dest.path = [] := ((CallProof.copy_origins reach st mem).valid.copies _ here).2
    simp [CellPlaces.below, one, whole, empty]
    split <;> rfl
  · exact whole

/-- No successful join is required. A matching waiting strand reaches
the same root even if a different member has finished in the meantime. -/
theorem entry {a : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt}
    {t : Store} {evs : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt} {x : CellPart} {T : Owned → Prop}
    (past : PassesThrough c env m a) (mem : st ∈ a.strands)
    (row : execRow st.reach (Code.rowAt c f.point f.act) a.store [] = .ok t evs (.overlap ms cells next))
    (part : x.In cells) : x.EntryTypeAtJoin c env m st cells next T := by
  have one := (declarations (c := c) row).1
  have whole : x.cell.path = [] := by
    obtain ⟨_, cl, found, rfl⟩ := (CellPart.in_one one).mp part
    obtain ⟨_, _, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
    have listedCl := List.mem_of_getElem? found
    rw [listed] at listedCl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp listedCl
    rfl
  have path := reached_path past.1 mem whole
  intro u y ids _ _ _ same _ v _
  have empty : (y.reached x.cell).path = [] := by
    unfold Strand.reached
    rw [same]
    exact path
  simp [Store.takesAt, Store.selectsEntry, empty]

theorem distinct {b : MemberSite SourcePt} (names : CopiesUnnamedIn c env m)
    (occ : b.Occurs c env m) :
    b.cells.Pairwise (fun x y => (b.starter.reached x.cell).overlaps (b.starter.reached y.cell) = false) := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  obtain ⟨site, _, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have different : b.cells.Pairwise (fun x y => x.cell.root ≠ y.cell.root) := by
    rw [listed, SourceSite.launchCells]
    apply List.pairwise_map.mpr
    have nd := site.cells_distinct c.code.base.params c.code.base.source
    unfold List.Nodup at nd
    exact (List.pairwise_map.mp nd).imp fun ne eq => ne (Root.binding.inj eq).2
  have valid := (CallProof.copy_origins occ.1 b.starter (List.mem_of_find?_eq_some occ.2.1)).valid
  rw [← Lineage.reachRedirect] at valid
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  have ne := List.pairwise_iff_getElem.mp different i j hi hj lt
  have left := Ordinary.originalCell names occ _ (List.getElem_mem hi)
  have right := Ordinary.originalCell names occ _ (List.getElem_mem hj)
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Place.overlaps, Bool.or_eq_true] at hit
  rcases hit with h | h
  · exact ne (ov_covers_iff.mp (original valid left right h)).1.symm
  · exact ne (ov_covers_iff.mp (original valid right left h)).1

/-- The typing fact needed from the source state before a launch. Only
operation declarations require a live operand. -/
def OperandsTyped (c : Started SiteCode) (env : Env) (m : Machine SourcePt) : Prop :=
  ∀ a st f ms cells next, PassesThrough c env m a → AtSite c a st f ms cells next →
    ∀ site, c.code.siteAt f.point = some site →
    ∀ d ∈ site.cells c.code.base.params c.code.base.source, ∀ o ty, d.how = .op o ty →
      ∃ v, a.store.get? (st.reached (Place.binding
        ((f.point.inside.map fun w => w.home f.act d.root).getD f.act) d.root)) = some (.owned v) ∧
          Varied.CellTy.Values ty v

theorem lawfulIn (typed : OperandsTyped c env m) : CellsLawfulIn c Varied.sourceDomain env m := by
  intro a st f callers t evs ms cells next x past mem mode idle frames row part
  refine ⟨lawful (c := c) row part, .inl ?_, entry (f := f) past mem row part⟩
  have atSite : AtSite c a st f ms cells next :=
    ⟨strand?_of_nodup (strandIds_nodup past.1) mem, idle, mode, ⟨callers, frames⟩, t, evs, row⟩
  obtain ⟨site, found, _, listed, finish⟩ := SiteCode.launch_row (c := c.code) row
  have before : t = a.store := by
    change execRow st.reach (Code.rowAt c.code f.point f.act) a.store [] = _ at row
    rw [finish, execRow] at row
    cases row
    rfl
  rw [before]
  obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one (declarations (c := c) row).1).mp part
  have inside := List.mem_of_getElem? at_
  rw [listed] at inside
  obtain ⟨d, decl, rfl⟩ := List.mem_map.mp inside
  have family := SourceSite.cells_family decl
  cases how : d.how with
  | mark v =>
    rw [how, CellBy.family?] at family
    dsimp only [Cell.part]
    rw [← Option.some.inj family]
    exact True.intro
  | op o ty =>
    obtain ⟨v, get, val⟩ := typed a st f ms cells next past atSite site found d decl o ty how
    rw [how] at family
    let target : Cell :=
      { cell := Place.binding ((f.point.inside.map fun w => w.home f.act d.root).getD f.act) d.root
        family := d.family }
    change d.family.Holds (Varied.sourceDomain (target.part i)) (a.store.get? (st.reached target.cell))
    rw [(Varied.sourceDomain_op (x := target.part i) family).1]
    change a.store.get? (st.reached target.cell) = _ at get
    rw [get]
    cases d.family with
    | op => exact val
    | mark => exact True.intro

#print axioms lawfulIn
#print axioms entry
#print axioms distinct

end Kernel.SourceDomains
