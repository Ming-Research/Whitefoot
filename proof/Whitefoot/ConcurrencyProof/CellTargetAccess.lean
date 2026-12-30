import Whitefoot.ConcurrencyProof.CellRows
import Whitefoot.CallProof.CopyOrigins
import Whitefoot.StateProof.Selections
import Whitefoot.ConcurrencyProof.OneCell
import Whitefoot.SourceCellHandles
import Whitefoot.CalleeStatements

/-! # Locality and permissions for a reduction at a whole binding [WAIT-2]

The starter names the original binding. A hit in its redirect list suffices
for locality even if the activation naming the binding is further out.
A mark needs a live destination but no old value.
-/

namespace Kernel.CellTargetAccess

variable {st : Strand SourcePt} {x : CellPart} {before s : Store}
  {act home : ActId} {name : String}

/-- Recover the declaration at the actual part index, including the
binding used by the launch, without rebuilding the list of sites. -/
theorem selected {code : SiteCode} {r : StrandReach} {pt : SourcePt} {t : Store}
    {es : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt}
    (row : execRow r (Code.rowAt code pt act) s [] = .ok t es (.overlap ms cells next))
    (part : x.In cells) :
    ∃ site d, code.siteAt pt = some site ∧
      (site.cells code.base.params code.base.source)[x.index]? = some d ∧
      x.cell = .binding (homeIn pt.inside act d.root) d.root ∧ x.sub = [] ∧
      d.family = x.family ∧ d.how.family? = some x.family := by
  obtain ⟨site, found, _, listed, _⟩ := SiteCode.launch_row row
  subst cells
  have one : OnePlaceCells (site.launchCells code.base.params code.base.source pt act) := by
    intro cl mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp part
  rw [SourceSite.launchCells, List.getElem?_map] at at_
  obtain ⟨d, decl, rfl⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨site, d, found, decl, rfl, rfl, rfl, SourceSite.cells_family (List.mem_of_getElem? decl)⟩

/-- The reader judges a candidate in isolation, so its use index here
is zero even if the selected declaration has a later launch index. -/
private theorem accepted {prm : RowParams} {src : Source} {serves : Serves}
    {ms : List MemberCtx} {name g param : String} {how : CellBy}
    (chosen : cellHow prm src serves ms name = some how)
    (call : Use.callWrite 0 g param ∈ (ms.map (·.withCells [name])).flatMap
      (fun c => c.view.accesses.map (·.use))) :
    (siteJudges prm src [] []).Accepts g param := by
  unfold cellHow at chosen
  dsimp only at chosen
  split at chosen
  · rename_i _ acc
    exact cellAcc_accepts acc call
  · split at chosen
    · split at chosen
      · rename_i yes
        have only := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).1 _ call
        simp [Use.cell?] at only
      · cases chosen
    · cases chosen
  · cases chosen

theorem calledBody {prm : RowParams} {src : Source} {site : SourceSite} {d : SiteCell}
    {f : SourceFn} {m : SoloMember} {a : FootAccess SitePlace} {g param : String}
    (listed : d ∈ site.cells prm src) (found : src.fn? site.fn = some f)
    (member : m ∈ site.solo)
    (access : a ∈ ((MemberCtx.of prm src f site.outer m).withCells [d.root]).view.accesses)
    (call : a.use = .callWrite 0 g param) :
    ∃ callee, src.fn? g = some callee ∧ param ∈ callee.refParams ∧
      ∀ b ∈ (MemberCtx.body prm src callee param).view.accesses, b.place ≠ none ∧
        (b.use.cell? ≠ none → b.use.accumulates = true) ∧
        ∀ i h y, b.use = .callWrite i h y → (siteJudges prm src [] []).Accepts h y := by
  obtain ⟨_, atFn, chosen⟩ := SourceCellHandles.choice listed
  cases atFn.symm.trans found
  apply Judges.Accepts.body (J := siteJudges prm src [] []) rfl
  apply accepted chosen
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr
    ⟨_, List.mem_map.mpr ⟨m, member, rfl⟩, rfl⟩, List.mem_map.mpr ⟨a, access, call⟩⟩

/-- A member can name an outer binding through its saved argument. Only a
miss needs this argument, and a local binding needs none. -/
theorem localBinding
    (saved : home ≠ act → ∃ arg, before.root? (.binding act arg) =
      some (.ref (.binding home name) [])) :
    LocalTo [before] act st.reach.redirect (st.reached (.binding home name)) := by
  unfold Strand.reached Place.redirectBy
  split
  · rename_i cl dest found
    intro _ _ _
    exact .inr (.inl ⟨(cl, dest), List.mem_of_find?_eq_some found, StateProof.covers_append dest _⟩)
  · intro a n eq
    change Root.binding home name = .binding a n at eq
    cases eq
    by_cases own : home = act
    · exact .inl own
    obtain ⟨arg, here⟩ := saved own
    exact .inr (.inr ⟨before, List.mem_singleton_self _, arg, _, here, .binding home name,
      List.mem_cons_self, ov_covers_refl _⟩)

private theorem reachedBinding {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (mem : st ∈ m.strands)
    (whole : (st.reached (.binding home name)).path = []) :
    ∃ a n, st.reached (.binding home name) = .binding a n := by
  unfold Strand.reached at whole ⊢
  rw [Lineage.reachRedirect] at whole ⊢
  unfold Place.redirectBy at whole ⊢
  split
  · rename_i cl dest found
    obtain ⟨y, i, _, copy, _⟩ :=
      (CallProof.copy_origins reach st mem).owner (cl, dest) (List.mem_of_find?_eq_some found)
    refine ⟨(y.id, 0), copyName i, ?_⟩
    rw [found] at whole
    change dest.path ++ (cl.below (.binding home name)).getD [] = [] at whole
    change dest = copyPlace (y.id, 0) i at copy
    rw [whole, copy]
    rfl
  · exact ⟨home, name, rfl⟩

theorem permissions {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (mem : st ∈ m.strands)
    (original : x.cell = .binding home name)
    (whole : (st.reached x.cell).path = [])
    (saved : home ≠ act → ∃ arg, before.root? (.binding act arg) =
      some (.ref (.binding home name) []))
    (live : s.rootExists (st.reached x.cell).root = true)
    (read : ∀ e op, x.family = .op e op → ∃ v, s.get? (st.reached x.cell) = some (.owned v)) :
    ∀ a ∈ x.reductionAccesses st.reach,
      LocalTo [before] act st.reach.redirect a.place ∧
      a.defined s (if a.writes then st.writes else st.reach.holding) = true := by
  have here : LocalTo [before] act st.reach.redirect (st.reached x.cell) := by
    rw [original]
    exact localBinding saved
  obtain ⟨b, n, eq⟩ := reachedBinding reach mem (original ▸ whole :
    (st.reached (.binding home name)).path = [])
  rw [← original] at eq
  rw [eq] at live
  change s.acts.contains b = true at live
  intro a ha
  have shape : a.place = st.reached x.cell ∧
      (a.kind = .write ∨ ∃ e op, x.family = .op e op) := by
    unfold CellPart.reductionAccesses at ha
    cases fam : x.family with
    | mark v =>
      simp only [fam, List.mem_singleton] at ha
      subst a
      exact ⟨rfl, .inl rfl⟩
    | op e op =>
      rw [fam] at ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact ⟨rfl, .inr ⟨e, op, rfl⟩⟩
      · cases List.mem_singleton.mp tail
        exact ⟨rfl, .inl rfl⟩
  refine ⟨shape.1.symm ▸ here, ?_⟩
  rw [Varied.whole_defined _ _ (shape.1.trans eq), live]
  rcases shape.2 with write | ⟨e, op, fam⟩
  · rw [write]
    rfl
  · obtain ⟨v, got⟩ := read e op fam
    rw [eq] at got
    change s.root? (.binding b n) = some (.owned v) at got
    simp [got]

#print axioms calledBody
#print axioms selected
#print axioms permissions

end Kernel.CellTargetAccess
