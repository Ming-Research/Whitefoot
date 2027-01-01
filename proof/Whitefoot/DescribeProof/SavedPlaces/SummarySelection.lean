module

public import Whitefoot.DescribeProof.Expressions.ReadRoutes
public import Whitefoot.DescribeProof.SavedPlaces.SelectionVisits

/-! # The selected map in a header's own reference target [STATE-5] -/

@[expose] public section

namespace Kernel.StateProof.SavedInput

open HeaderPlaces NamedPlaces HeaderSummary Growing Iterations
open Extend (headerBases_made wellFormed_iff headerOk_of)

/-- The map location gives the summary a run mode even when there are
no entries. Its projection comes from the unchanged formal table. -/
theorem NamesSelection.atSummary {σ : StateSetting} {E I : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {r ver : String} {ls : List HeaderLoc} {l : HeaderLoc}
    {t : RefTarget} {base : Option Place} {parent : Option Held} {ty : Option σ.Ty}
    {p : Place} {el : σ.Ty} {a b : Option Owned}
    (n : NamesSelection I t ver base parent ty p el [a, b])
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : I.rootVer r = some ver)
    (root : t.root = l.root) (single : l.numbered = false) (empty : l.suffix = []) (proj : E.projectionOf t.root = t.projection) :
    NamesSelection (headerSummaries E h) (h.target (headerBases E h) r l)
      (h.summaryName r) base parent ty p el [a, b] := by
  have ok := headerFormed_of formed
  have ws := (headerExtends σ (fun _ _ => false) laws E h nexts wf formed).2.1
  obtain ⟨_, _, D⟩ := (summariesShape ok).done r ls hr
  have node := (node?_mem D.value).1
  have targets : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length
      (h.summaryName r) = ls.map (h.target (headerBases E h) r) :=
    ReadKey.targetsOf_node ws node
  refine n.saved wi describes hr hl hv root single empty ws (has_of_mem node) ?_ ?_ rfl ?_
  · rw [targets]
    exact List.mem_map.2 ⟨l, hl, rfl⟩
  · obtain ⟨d, mem, same, _, T, _, _, _, _, all⟩ := n
    obtain ⟨_, _, named⟩ := all _ List.mem_cons_self
    have old := has_of_isVer (wf_rootVer wi (r, ver) (mem_of_lookup _ hv))
    have listed := Locations.target_all wi old t mem
    have mode := (mapTrail_of_takes
      (takes_location describes hr hl hv listed (same.trans root) single) empty T).1.trans named.run
    simp [HeaderInfo.target, HeaderLoc.plain, mode]
  · have made := headerBases_made (wellFormed_iff.1 wf) (headerOk_of formed)
    change (headerBases E h).projectionOf l.root = t.projection
    rw [← proj, root]
    unfold State.projectionOf
    rw [formal?_known made.wf.wellFormed, formal?_known wf, made.rooted.known]

end Kernel.StateProof.SavedInput

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.SavedInput StateProof.Iterations

variable {σ : StateSetting} {S E : State σ} {h : HeaderInfo}
  {nexts : List (State σ)} {v w : SValuation} {a : ArrivalAt σ}
  {t : RefTarget} {p : Place} {el : σ.Ty} {r ver ev : String} {ls : List HeaderLoc} {l : HeaderLoc}

theorem SelectionOrigin.first_saved (origin : SelectionOrigin S v a ver t p el ev)
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (formed : h.formedIn S nexts = true) (inputs : HeaderInputs σ S h a v w)
    (describes : h.describesInput S = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : S.rootVer r = some ver)
    (root : t.root = l.root) (single : l.numbered = false) (empty : l.suffix = []) :
    let T := headerSummaries S h
    let target := h.target (headerBases S h) r l
    NamesSelection T target (h.summaryName r) (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v S))) (T.tyOf target.ver) p el
      [contentValue (evalAll σ w T) target.ver, ownedOf (rootContent S a t.root)] := by
  have n := entering_selection laws wf formed inputs origin.1 (origin.layout laws wf cover formal).1
  have saved := NamesSelection.atSummary n laws wf wf formed describes hr hl hv root single empty origin.2.1
  have eq : (h.target (headerBases S h) r l).ver = ((headerBases S h).rootVer t.root).getD "" :=
    congrArg (fun name => ((headerBases S h).rootVer name).getD "") root.symm
  dsimp only
  rw [eq]
  exact saved

theorem SelectionOrigin.next_saved (origin : SelectionOrigin S v a ver t p el ev)
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (cover : CoversUnder σ S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    (kept : h.keptByNexts E nexts = true)
    (next : S ∈ nexts) (uncounted : h.counted.map (·.root) ≠ some t.root)
    (describes : h.describesInput S = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : S.rootVer r = some ver)
    (root : t.root = l.root) (single : l.numbered = false) (empty : l.suffix = []) :
    let T := headerSummaries E h
    let target := h.target (headerBases E h) r l
    NamesSelection T target (h.summaryName r) (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v S))) (T.tyOf target.ver) p el
      [contentValue (evalAll σ w T) target.ver, ownedOf (rootContent S a t.root)] := by
  have n := origin.next_selection laws wf wi cover formal formed inputs kept next uncounted hr hl root
  have proj : E.projectionOf t.root = t.projection := by
    rw [← origin.2.1]
    unfold State.projectionOf
    rw [formal?_known wf, formal?_known wi, (headerParts_of laws formed).known S next]
  have saved := NamesSelection.atSummary n laws wf wi formed describes hr hl hv root single empty proj
  have eq : (h.target (headerBases E h) r l).ver = ((headerBases E h).rootVer t.root).getD "" :=
    congrArg (fun name => ((headerBases E h).rootVer name).getD "") root.symm
  dsimp only
  rw [eq]
  exact saved

end Kernel.DescribeProof.SavedPlaces
