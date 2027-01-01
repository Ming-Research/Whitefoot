module

public import Whitefoot.ReadProgram.Opened
public import Whitefoot.ReadProgram.AcceptedBindings

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance viewAgreementEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem reference_roots (ok : (reader g std).Accepts p)
    {i : Nat} {b : Body Ty} (get : (project g p).calls.points.bodies.prog[i]? = some b)
    {f : Fn Ty RelClause} (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f)
    (roots : ∀ e ∈ b.row, ∃ x ∈ f.boundary.row, x.root = e.path.param) :
    ∀ e ∈ b.row, b.isRefParam e.path.param = true := by
  let r := project g p
  letI := r.built.typeSys
  have checked : fnCheck r.calls.functions (r.calls.nodeStates f.name) f = none :=
    ok.calls f (List.mem_of_find?_eq_some fn)
  intro e mem
  obtain ⟨x,hx,eq⟩ := roots e mem
  obtain ⟨q,hq,same⟩ := List.mem_map.mp (eff1Check_entry (fnCheck_row checked) hx).1
  obtain ⟨there,mode⟩ := List.mem_filter.mp hq
  unfold Body.isRefParam
  rw [(signature_at ok get fn).1,Boundary.bodyParams]
  apply List.any_eq_true.mpr
  refine ⟨_,List.mem_map_of_mem there,?_⟩
  simp [same,eq,show q.mode ≠ .owned by simpa using mode]

/-- For a nonempty body even a single node's row correspondence
suffices. A declaration without a body needs its header instead. -/
theorem node_row_refs (ok : (reader g std).Accepts p)
    (same : let r := project g p
            rowsAgree r.calls.points.bodies.prog r.calls.functions r.calls.nodeStates r.mapping = true)
    {i : Nat} {b : Body Ty} (get : (project g p).calls.points.bodies.prog[i]? = some b)
    (nonempty : 0 < b.nodes.length) : ∀ e ∈ b.row, b.isRefParam e.path.param = true := by
  let r := project g p
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have listed := List.mem_map_of_mem (f := r.mapping.name) (List.mem_range.mpr lt)
  rw [mapped_names ok] at listed
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp listed
  have hit := listed_find ((function_match ok).mp (functions_agree ok)) hf
  rw [eq] at hit
  apply reference_roots ok get hit
  have check := List.all_eq_true.mp same i (List.mem_range.mpr lt)
  change r.calls.functions.fn? (r.mapping.name i) = some f at hit
  rw [get,hit] at check
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).1 0 (List.mem_range.mpr nonempty)
  intro e he
  obtain ⟨x,hx,rel⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 e he)
  exact ⟨x,hx,(eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rel).1).2).symm⟩

theorem views_agree (ok : (reader g std).Accepts p) :
    let r := project g p
    let bs := r.calls.points.bodies.prog
    let fs := r.calls.functions
    let st := r.calls.nodeStates
    let vm := r.mapping
    let tc := r.calls.cells
    letI := r.built.typeSys
    otherEventsTyped tc bs = true →
    (∀ f ∈ fs, ∀ v, f.body = some v → firstExecution v v.vertices v.entry = some 0) →
    rowsAgree bs fs st vm = true → nodesAgree bs fs vm = true →
    accessesAgree tc r.proves bs fs st vm = true → argumentsAgree tc r.proves bs fs st vm = true →
    writesFromRows bs = true → formationsAgree tc r.proves bs fs st vm = true →
    writtenRoutesAgree fs st = true →
    ViewsAgree tc r.proves bs fs st vm := by
  intro r bs fs st vm tc events first rows nodes access args writes formed routes
  letI := r.built.typeSys
  refine ⟨?_,fun i j => cells ok _ _,fun i f _ hit j q => answers r i j f hit q,fun i j => raw ok _ _⟩
  simp only [viewsAgree,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨functions_agree ok,signatures_agree ok⟩,bodies_agree ok events first⟩,
    rows⟩,nodes⟩,access⟩,args⟩,writes⟩,formed⟩,routes⟩

end Kernel.ReadProgram
