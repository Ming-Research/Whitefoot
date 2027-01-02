module

public import Whitefoot.ReadProgram.ViewAgreement
public import Whitefoot.ObligationProblem.KeptProof

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance externalRowsEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem header_input {b : Built} {o : Outer} {prm : RowParams} {I : ChapterInput}
    {inp : ReadBodies.Inputs Ty} (read : bodyInputs b o prm I = some inp)
    {name : String} {body : Body Ty} (mem : (name,body) ∈ inp.sigs)
    (none_ : b.source.fnDecl? name = none) :
    ∃ f ∈ functionsOf b o (fun _ => none), f.name = name ∧
      ∀ e ∈ body.row, ∃ x ∈ f.boundary.row, x.root = e.path.param := by
  unfold bodyInputs at read
  obtain ⟨_,sigs,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  obtain ⟨f,hf,row⟩ := ObligationProblem.mapM_mem sigs _ mem
  dsimp only at row
  split at row
  · rename_i d hd
    obtain ⟨_,_,row⟩ := Option.bind_eq_some_iff.mp row
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp row
    cases eq
    rw [none_] at hd
    contradiction
  · obtain ⟨_,entries,eq⟩ := Option.bind_eq_some_iff.mp row
    cases eq
    refine ⟨f,hf,rfl,?_⟩
    intro e he
    obtain ⟨x,hx,value⟩ := ObligationProblem.mapM_mem entries _ he
    refine ⟨x,hx,?_⟩
    obtain ⟨_,_,value⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨_,_,value⟩ := Option.bind_eq_some_iff.mp value
    cases value
    rfl

private theorem header_part {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} {i : Nat} {name : String} {body : Body Ty}
    (ok : ReadBodies.readBodies inp place = .ok bs)
    (get : bs.parts[i]? = some (name,none))
    (atBody : bs.prog[i]? = some body) : (name,body) ∈ inp.sigs := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp only [List.getElem?_map] at get atBody
    obtain ⟨⟨n,sig⟩,hit,eq⟩ := Option.map_eq_some_iff.mp (Option.map_eq_some_iff.mp get).choose_spec.1
    simp only [hit,Option.map_some] at get atBody
    cases found : inp.src.fn? n with
    | none =>
      simp only [found,Option.map_none] at get atBody
      cases get
      cases atBody
      exact List.mem_of_getElem? hit
    | some f =>
      cases read : ReadBodies.readBody inp f place with
      | error =>
        simp only [found,Option.map_some,read] at get atBody
        cases get
        cases atBody
        exact List.mem_of_getElem? hit
      | ok => simp [found,read,Except.toOption] at get
  · cases ok

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance externalPartEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem external_header {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) {i : Nat} {name : String} {body : Body Ty}
    (get : ps.bodies.parts[i]? = some (name,none))
    (atBody : ps.bodies.prog[i]? = some body) (none_ : b.source.fnDecl? name = none) :
    ∃ f ∈ functionsOf b o (fun _ => none), f.name = name ∧
      ∀ e ∈ body.row, ∃ x ∈ f.boundary.row, x.root = e.path.param := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    apply header_input eq _ none_
    split at read
    · cases h : ReadBodies.readBodies inp with
      | error => rw [h] at read; cases read
      | ok => rw [h] at read; cases read; exact header_part h get atBody
    · cases h : ReadBodies.readLaunched inp ss with
      | error => rw [h] at read; cases read
      | ok =>
        rw [h] at read
        cases read
        unfold ReadBodies.readLaunched at h
        have member := header_part (ok := h) get atBody
        exact member
  · cases read

private theorem within_functions {b : Built} {o : Outer} {f : Fn Ty RelClause}
    (mem : f ∈ functionsOf b o (fun _ => none)) (v : String → Option (BodyView Ty)) :
    ∃ g ∈ functionsOf b o v, g.name = f.name ∧ g.boundary = f.boundary := by
  rcases List.mem_append.mp mem with real | formal
  case inr => exact ⟨f,List.mem_append_right _ formal,rfl,rfl⟩
  rcases List.mem_append.mp real with own | ext
  · obtain ⟨c,hc,h⟩ := List.mem_filterMap.mp own
    unfold Built.hostFn at h
    split at h <;> obtain ⟨d,eq,rfl⟩ := Option.map_eq_some_iff.mp h
    · refine ⟨{name := c.name, boundary := d, body := v c.name},
        List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨c,hc,?_⟩)),rfl,rfl⟩
      simp [*]
    · refine ⟨{name := c.name, boundary := d, body := none, host := true},
        List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨c,hc,?_⟩)),rfl,rfl⟩
      simp [Built.hostFn, *]
  · exact ⟨f,List.mem_append_left _ (List.mem_append_right _ ext),rfl,rfl⟩

private theorem present_of_decl (ok : (reader g std).Accepts p)
    {n : String} {d : Tree} (decl : (project g p).built.source.fnDecl? n = some d) :
    ((project g p).built.source.fn? n).isSome = true := by
  unfold Source.fnDecl? at decl
  have test := List.find?_some decl
  have h := Bool.and_eq_true_iff.mp test
  have mem := List.mem_of_find?_eq_some decl
  have listed : readFn d ∈ (project g p).built.source.fns := by
    rw [(parallelSource (projected ok).1).1] at mem ⊢
    change readFn d ∈ ((builtOf g p).source.decls.filter (·.prod == "fn_decl")).map readFn
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,h.1⟩)
  cases found : (project g p).built.source.fn? n with
  | some => rfl
  | none => exact False.elim (List.find?_eq_none.mp found _ listed h.2)

theorem header_row_refs (ok : (reader g std).Accepts p)
    {i : Nat} {b : Body Ty} (get : (project g p).calls.points.bodies.prog[i]? = some b)
    {f : Fn Ty RelClause} (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f)
    (absent : f.body = none) : ∀ e ∈ b.row, b.isRefParam e.path.param = true := by
  let r := project g p
  have missing : (r.built.source.fn? (r.mapping.name i)).isSome ≠ true := by
    intro h
    obtain ⟨_,_,hit,view⟩ := source_function ok h
    rw [fn] at hit
    cases hit
    rw [absent] at view
    contradiction
  have none_ : r.built.source.fnDecl? (r.mapping.name i) = none := by
    cases d : r.built.source.fnDecl? (r.mapping.name i) with
    | none => rfl
    | some => exact False.elim (missing (present_of_decl ok d))
  have read := functions_read (calls_read ok)
  obtain ⟨a,hit,_⟩ := part_lookup ok get
  cases a with
  | some => exact False.elim (missing (point_source read.2.1 (List.mem_of_getElem? hit)))
  | none =>
    obtain ⟨x,hx,eq,roots⟩ := external_header read.2.1 hit get none_
    obtain ⟨y,hy,name,boundary⟩ := within_functions hx
      (fun n => (r.calls.readings.lookup n).map FunctionReading.view)
    have listed : y ∈ r.calls.functions := by rw [read.1]; exact hy
    have found := listed_find ((function_match ok).mp (functions_agree ok)) listed
    rw [name,eq] at found
    change r.calls.functions.fn? (r.mapping.name i) = some y at found
    rw [fn] at found
    cases found
    apply reference_roots ok get fn
    rw [boundary]
    exact roots

private theorem in_nodes {v : BodyView Ty} {i j : Nat} (path : EntryPath v i j) : j < v.nodes.length := by
  induction path with
  | here h => exact h
  | step _ _ _ _ ih => exact ih

theorem rows_on_references (ok : (reader g std).Accepts p)
    (first : ∀ f ∈ (project g p).calls.functions, ∀ v, f.body = some v →
      firstExecution v v.vertices v.entry = some 0)
    (same : let r := project g p
            rowsAgree r.calls.points.bodies.prog r.calls.functions r.calls.nodeStates r.mapping = true) :
    rowsOnRefParams (project g p).calls.points.bodies.prog = true := by
  let r := project g p
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have listed := List.mem_map_of_mem (f := r.mapping.name) (List.mem_range.mpr lt)
  rw [mapped_names ok] at listed
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp listed
  have hit := listed_find ((function_match ok).mp (functions_agree ok)) hf
  rw [eq] at hit
  apply List.all_eq_true.mpr
  cases hv : f.body with
  | none => exact header_row_refs ok get hit hv
  | some v =>
    have nonempty := in_nodes (entryPath (first f hf v hv))
    rw [(present_body ok get hit hv).2] at nonempty
    exact node_row_refs ok same get nonempty

end Kernel.ReadProgram
