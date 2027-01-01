module

public import Whitefoot.ReadProgram.ViewParts

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}
local instance openedEq : DecidableEq Ty := Ty.decEq

theorem present_view (ok : (reader g std).Accepts p) {i : Nat} {body : Body Ty} {f : Fn Ty RelClause}
    (_get : (project g p).calls.points.bodies.prog[i]? = some body)
    (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f)
    {v : BodyView Ty} (present : f.body = some v) :
    ∃ reading, (project g p).calls.readings.lookup ((project g p).mapping.name i) = some reading ∧ reading.view = v := by
  have name : f.name = (project g p).mapping.name i := by simpa using List.find?_some fn
  have mem := List.mem_of_find?_eq_some fn
  rw [(functions_read (calls_read ok)).1] at mem
  rcases List.mem_append.mp mem with real | formal
  case inr =>
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp formal
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    contradiction
  rcases List.mem_append.mp real with own | app
  · obtain ⟨c,_,h⟩ := List.mem_filterMap.mp own
    unfold Built.hostFn at h
    split at h <;> obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    · obtain ⟨_,lookup,rfl⟩ := Option.map_eq_some_iff.mp present
      exact ⟨_,name ▸ lookup,rfl⟩
    · contradiction
  · obtain ⟨⟨a,s⟩,used,rfl⟩ := List.mem_map.mp app
    have applied : Applied (project g p).built a s := by
      apply outer_application
      rw [← (parallelSource (projected ok).1).2.1]
      exact used
    have h := (applied_body applied).symm.trans present
    contradiction

theorem opened_at (ok : (reader g std).Accepts p) {i j : Nat} {body : Body Ty} {f : Fn Ty RelClause}
    (get : (project g p).calls.points.bodies.prog[i]? = some body)
    (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f)
    {v : BodyView Ty} (present : f.body = some v) (lt : j < body.nodes.length) :
    let r := project g p
    (r.calls.nodeStates (r.mapping.name i) j).opened = openedBy body := by
  obtain ⟨reading,view,rfl⟩ := present_view ok get fn present
  rw [← (view_bounds ok get view).2] at lt
  obtain ⟨_,_,_,part,_,_,_,_,_,_,lookup,opened,_⟩ := viewNode (calls_read ok) view lt
  obtain ⟨a,hit,found⟩ := part_lookup ok get
  rw [found] at lookup
  have same : a = some part := lookup
  rw [same] at hit
  have partAt := part_body (functions_read (calls_read ok)).2.1 hit
  rw [partAt] at get
  cases get
  exact opened

theorem atomic_declarations {tc : TypeCells Ty} {bs : OwnProgram Ty} (typed : otherEventsTyped tc bs = true)
    {i : Nat} {b : Body Ty} (get : bs[i]? = some b) :
    ∀ x ∈ b.atomicBinders, ∃ t, b.decl? x = some (t,.ref) := by
  intro x mem
  obtain ⟨n,hn,hx⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
  have h := List.all_eq_true.mp typed i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp get).1)
  rw [get] at h
  have ev := List.all_eq_true.mp (List.all_eq_true.mp h n hn) e he
  simp only [Bool.and_eq_true] at ev
  have et := ev.1.1.1
  cases e <;> try contradiction
  obtain ⟨⟨_,_⟩,named,rfl⟩ := List.mem_map.mp hx
  simp only [otherTyped,evTyped,Bool.and_eq_true] at et
  have binding := List.all_eq_true.mp et.1.1 _ named
  split at binding
  · exact ⟨_,by assumption⟩
  · contradiction

private theorem listed_opened {b : Body Ty} (xs : List String)
    (decls : ∀ x ∈ xs, ∃ t, b.decl? x = some (t,.ref)) :
    let ys := xs.filterMap fun x => (b.decl? x).map fun d => (x,d.1)
    ys.map Prod.fst = xs ∧ ∀ y ∈ ys, b.decl? y.1 = some (y.2,.ref) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨t,decl⟩ := decls x List.mem_cons_self
    obtain ⟨names,all⟩ := ih (fun y m => decls y (List.mem_cons_of_mem x m))
    simp only [List.filterMap_cons,decl,Option.map_some,List.map_cons,names]
    exact ⟨True.intro,List.forall_mem_cons.mpr ⟨decl,all⟩⟩

theorem bodies_agree (ok : (reader g std).Accepts p)
    (typed : otherEventsTyped (project g p).calls.cells (project g p).calls.points.bodies.prog = true)
    (first : ∀ f ∈ (project g p).calls.functions, ∀ v, f.body = some v →
      firstExecution v v.vertices v.entry = some 0) :
    let r := project g p
    bodiesAgree r.calls.points.bodies.prog r.calls.functions r.calls.nodeStates r.mapping = true := by
  let r := project g p
  apply List.all_eq_true.mpr
  intro i _
  dsimp only
  split
  · rename_i b f get fn
    cases body : f.body with
    | none => simp [absent_body ok get fn body]
    | some v =>
      obtain ⟨numbered,len⟩ := present_body ok get fn body
      have head := first _ (List.mem_of_find?_eq_some fn) v body
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨numbered,beq_iff_eq.mpr head⟩,?_⟩
      apply List.all_eq_true.mpr
      intro j mem
      have lt := List.mem_range.mp mem
      have bound : j < v.nodes.length := len.symm ▸ lt
      have atJ := opened_at ok get fn body lt
      obtain ⟨names,entries⟩ := listed_opened b.atomicBinders (atomic_declarations typed get)
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · exact decide_eq_true ((congrArg (List.map Prod.fst) atJ).trans names)
      · change ((r.calls.nodeStates (r.mapping.name i) j).opened.all _) = true
        rw [atJ]
        exact List.all_eq_true.mpr fun y hy => decide_eq_true (entries y hy)
  · rfl

end Kernel.ReadProgram
