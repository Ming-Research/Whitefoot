module

public import Whitefoot.ReadProgram.ViewBounds

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}
local instance viewPartsDecEq : DecidableEq Ty := Ty.decEq

private theorem map_each {A B : Type} {xs : List A} {ys : List B} {f : A → Option B}
    (read : xs.mapM f = some ys) (test : B → Prop)
    (step : ∀ x y, f x = some y → test y) : ∀ y ∈ ys, test y := by
  induction xs generalizing ys with
  | nil => cases read; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,hy,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact List.forall_mem_cons.mpr ⟨step _ _ hy,ih rest⟩

private theorem input_empty {b : Built} {o : Outer} {prm : RowParams} {I : ChapterInput}
    {inp : ReadBodies.Inputs Ty} (read : bodyInputs b o prm I = some inp) :
    ∀ pair ∈ inp.sigs, pair.2.nodes = [] := by
  unfold bodyInputs at read
  obtain ⟨_,sigs,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  apply map_each sigs
  intro f y read
  dsimp only at read
  split at read
  · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,sig,eq⟩ := Option.bind_eq_some_iff.mp read
    cases eq
    unfold ReadBodies.signatureOf at sig
    obtain ⟨⟨_,_,_⟩,_,sig⟩ := Option.bind_eq_some_iff.mp sig
    obtain ⟨⟨_,_⟩,_,sig⟩ := Option.bind_eq_some_iff.mp sig
    obtain ⟨_,_,sig⟩ := Option.bind_eq_some_iff.mp sig
    obtain ⟨_,_,sig⟩ := Option.bind_eq_some_iff.mp sig
    obtain ⟨_,_,sig⟩ := Option.bind_eq_some_iff.mp sig
    obtain ⟨_,_,sig⟩ := Option.bind_eq_some_iff.mp sig
    cases sig
    rfl
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp read
    cases eq
    rfl

private theorem empty_part {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} {i : Nat} {name : String} {body : Body Ty}
    (empty : ∀ pair ∈ inp.sigs, pair.2.nodes = [])
    (ok : ReadBodies.readBodies inp place = .ok bs)
    (get : bs.parts[i]? = some (name,none))
    (atBody : bs.prog[i]? = some body) : body.nodes = [] := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp only [List.getElem?_map] at get atBody
    obtain ⟨⟨n,sig⟩,hit,eq⟩ := Option.map_eq_some_iff.mp (Option.map_eq_some_iff.mp get).choose_spec.1
    have nil := empty _ (List.mem_of_getElem? hit)
    simp only [hit,Option.map_some] at get atBody
    cases found : inp.src.fn? n with
    | none => simp only [found,Option.map_none] at atBody; cases atBody; exact nil
    | some f =>
      cases read : ReadBodies.readBody inp f place with
      | error => simp only [found,Option.map_some,read] at atBody; cases atBody; exact nil
      | ok => simp [found,read,Except.toOption] at get
  · cases ok

theorem external_empty {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) {i : Nat} {name : String} {body : Body Ty}
    (get : ps.bodies.parts[i]? = some (name,none))
    (atBody : ps.bodies.prog[i]? = some body) : body.nodes = [] := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    split at read
    · cases h : ReadBodies.readBodies inp with
      | error => rw [h] at read; cases read
      | ok => rw [h] at read; cases read; exact empty_part (input_empty eq) h get atBody
    · cases h : ReadBodies.readLaunched inp ss with
      | error => rw [h] at read; cases read
      | ok =>
        rw [h] at read
        cases read
        unfold ReadBodies.readLaunched at h
        have nil := input_empty eq
        exact empty_part (inp := _) (by exact nil) h get atBody
  · cases read

theorem source_function (ok : (reader g std).Accepts p) {name : String}
    (source : ((project g p).built.source.fn? name).isSome = true) :
    ∃ f v, (project g p).calls.functions.fn? name = some f ∧ f.body = some v := by
  let r := project g p
  obtain ⟨src,get⟩ := Option.isSome_iff_exists.mp source
  have same : src.name = name := by simpa using List.find?_some get
  obtain ⟨has,c,atName,defined,bd⟩ := sourceView (calls_read ok) (List.mem_of_find?_eq_some get)
  have named : c.name = src.name := by simpa using List.find?_some atName
  have member := List.mem_of_find?_eq_some atName
  have bodied := (callable_source ok member).2.2.1.trans defined
  obtain ⟨d,boundary⟩ := Option.isSome_iff_exists.mp bd
  obtain ⟨reading,lookup⟩ := Option.isSome_iff_exists.mp has
  let fn : Fn Ty RelClause := { name := c.name, boundary := d, body := some reading.view }
  have inside : fn ∈ r.calls.functions := by
    rw [(functions_read (calls_read ok)).1]
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_filterMap.mpr ⟨c,member,?_⟩
    simp only [bodied,ite_true,boundary,Option.map_some,named,lookup,fn]
  have nd := (function_match ok).mp (functions_agree ok)
  refine ⟨fn,reading.view,?_,rfl⟩
  rw [← same,← named]
  exact listed_find nd inside

theorem absent_body (ok : (reader g std).Accepts p) {i : Nat} {body : Body Ty} {f : Fn Ty RelClause}
    (get : (project g p).calls.points.bodies.prog[i]? = some body)
    (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f)
    (absent : f.body = none) : body.nodes = [] := by
  obtain ⟨a,hit,_⟩ := part_lookup ok get
  have read := (functions_read (calls_read ok)).2.1
  cases a with
  | none => exact external_empty read hit get
  | some part =>
    obtain ⟨_,_,eq,h⟩ := source_function ok (point_source read (List.mem_of_getElem? hit))
    rw [fn] at eq
    cases eq
    rw [absent] at h
    contradiction

theorem present_body (ok : (reader g std).Accepts p) {i : Nat} {body : Body Ty} {f : Fn Ty RelClause}
    (get : (project g p).calls.points.bodies.prog[i]? = some body)
    (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f)
    {v : BodyView Ty} (present : f.body = some v) :
    v.numbered = true ∧ v.nodes.length = body.nodes.length := by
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
      exact view_bounds ok get (name ▸ lookup)
    · contradiction
  · obtain ⟨⟨a,s⟩,used,rfl⟩ := List.mem_map.mp app
    have applied : Applied (project g p).built a s := by
      apply outer_application
      rw [← (parallelSource (projected ok).1).2.1]
      exact used
    have h := (applied_body applied).symm.trans present
    contradiction

end Kernel.ReadProgram
