module

public import Whitefoot.ReadProgram.NamesAgree
public import Whitefoot.ReadProgram.Targets
public import Whitefoot.ReadProgram.WindowProof
public import Whitefoot.SyntaxProof.Select

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project

private theorem names_subset {A B : Type} {xs : List A} {f : A → Option B}
    (key : B → String) (name : A → String) (same : ∀ x y, f x = some y → key y = name x) :
    ((xs.filterMap f).map key).Sublist (xs.map name) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.filterMap_cons, List.map_cons]
    cases h : f x with
    | none => exact ih.cons _
    | some y => simp only [List.map_cons, same x y h]; exact ih.cons_cons _

theorem callable_unique (g : Given) (p : SourceProgram) :
    ((builtOf g p).callables.map Callable.name).Nodup := by
  have nd : ((partsOf g p).instances.map (partsOf g p).name).Nodup :=
    List.Pairwise.map _ (fun _ _ differ same => differ (name_injective same)) (instances_nodup (g := g))
  unfold builtOf assembledOf Built.binding calledOf
  refine List.Sublist.nodup (names_subset _ _ ?_) nd
  intro i c read
  obtain ⟨⟨m,f,d⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  unfold callableAt at read
  split at read <;> cases read
  rfl

private theorem callable_declared {g : Given} {p : SourceProgram} {c : Callable}
    (mem : c ∈ (builtOf g p).callables) :
    ∃ i, c.name = (partsOf g p).name i ∧ ∀ n, i.fn ≠ .prel n := by
  unfold builtOf assembledOf Built.binding calledOf at mem
  obtain ⟨i, _, read⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨m,f,d⟩, found, read⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨i, ?_, ?_⟩
  · dsimp only at read
    unfold callableAt at read
    split at read <;> cases read
    rfl
  · intro n eq
    rw [eq] at found
    cases found

theorem freshApps (xs : List (Prelude.Application × Prelude.Specialization)) :
    ((xs.foldr (init := []) (fun a as => if as.any (·.1.id == a.1.id) then as else a :: as)).map
      (·.1.id)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.foldr_cons]
    split
    · exact ih
    · rename_i fresh
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih⟩
      intro mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      exact fresh (List.any_eq_true.mpr ⟨y,hy,beq_iff_eq.mpr eq⟩)

theorem applied_key {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (h : Applied b a s) :
    s.fn.name = a.id ∧ ∃ fs, a.id = b.parts.name ⟨.prel a.name,
      a.types.map (Ty.toTyRef 0) ++ a.consts.map (CArg.toTyRef 0), fs⟩ := by
  exact ⟨h.name, h.1⟩

private theorem formal_origin {b : Built} {c : FormalCall} (mem : c ∈ (outerOf b).formals) :
    ∃ x : FormalAt, c.formal = x.name := by
  obtain ⟨⟨u,t⟩, _, got⟩ := List.mem_flatMap.mp (show c ∈ formalCalls b from mem)
  change c ∈ unitFormals b u t at got
  unfold unitFormals at got
  split at got
  · contradiction
  split at got
  · contradiction
  obtain ⟨⟨_,_⟩, _, got⟩ := List.mem_filterMap.mp got
  obtain ⟨⟨x,_⟩, _, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp got
  cases got
  exact ⟨x,rfl⟩

private theorem formal_names (b : Built) (o : Outer) :
    (((o.formalDecls b).filterMap fun c => (b.boundary? c).map fun boundary =>
      ({ name := c.name, boundary, body := none } : Fn Ty RelClause)).map Fn.name).Sublist
        (o.formals.map (·.formal)).eraseDups := by
  have keys : ((o.formalDecls b).map Callable.name).Sublist (o.formals.map (·.formal)).eraseDups := by
    have sub := names_subset (xs := (o.formals.map (·.formal)).eraseDups)
      (f := b.callable?) Callable.name id fun _ _ found => by simpa using List.find?_some found
    rw [List.map_id] at sub
    exact sub
  refine List.Sublist.trans (names_subset _ _ ?_) keys
  intro c f read
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
  rfl

theorem function_unique (g : Given) (p : SourceProgram) (views : String → Option (BodyView Ty)) :
    let b := builtOf g p
    ((functionsOf b (outerOf b) views).map Fn.name).Nodup := by
  intro b
  unfold functionsOf
  rw [List.map_append, List.map_append, List.map_map]
  have names : ((outerOf b).apps.map fun x => x.2.fn.name) = (outerOf b).apps.map (·.1.id) := by
    apply List.map_congr_left
    intro x h
    exact (applied_key (outer_application h)).1
  simp only [Function.comp_def]
  rw [names]
  have subset : ((b.callables.filterMap fun c =>
      if c.bodied then (b.boundary? c).map fun boundary =>
        ({ name := c.name, boundary, body := views c.name } : Fn Ty RelClause)
      else b.hostFn c).map Fn.name).Sublist (b.callables.map Callable.name) := by
    apply names_subset
    intro c y read
    unfold Built.hostFn at read
    split at read <;> obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read <;> rfl
  have formal := formal_names b (outerOf b)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨subset.nodup (callable_unique g p), freshApps _, ?_⟩,
    formal.nodup (SelectProof.nodup_eraseDups _ _ (Nat.le_refl _)), ?_⟩
  · intro x hx y hy eq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (subset.subset hx)
    obtain ⟨⟨a,s⟩, ha, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, name, notPrel⟩ := callable_declared (g := g) (p := p) hc
    obtain ⟨fs, key⟩ := (applied_key (outer_application ha)).2
    have same := name_injective (name.symm.trans (eq.trans key))
    exact notPrel a.name (congrArg Modules.Inst.fn same)
  · intro x hx y hy eq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (formal.subset hy))
    obtain ⟨formal, key⟩ := formal_origin hc
    rcases List.mem_append.mp hx with own | app
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (subset.subset own)
      obtain ⟨i, name, _⟩ := callable_declared (g := g) (p := p) hf
      exact formal.name_apart _ i (key.symm.trans (eq.symm.trans name))
    · obtain ⟨⟨a,s⟩, ha, rfl⟩ := List.mem_map.mp app
      obtain ⟨fs, name⟩ := (outer_application ha).1
      exact formal.name_apart b.parts _ (key.symm.trans (eq.symm.trans name))

theorem functions_agree {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) :
    let r := project g p
    functionsAgree r.calls.points.bodies.prog r.calls.functions r.mapping = true := by
  apply (function_match ok).mpr
  have src := parallelSource (projected ok).1
  rw [(functions_read (calls_read ok)).1, src.2.1, src.1]
  exact function_unique g p _
end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project

theorem listed_find {A : Type} {key : A → String} {xs : List A} {x : A}
    (unique : (xs.map key).Nodup) (mem : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq | rest
    · subst y; simp
    · have ne : key y ≠ key x := fun h => head (h.symm ▸ List.mem_map_of_mem rest)
      simp [ne, ih tail rest]

theorem listed_index {A : Type} {key : A → String} {xs : List A} {i : Nat} {x : A}
    (unique : (xs.map key).Nodup) (get : xs[i]? = some x) :
    xs.findIdx? (fun y => key y == key x) = some i := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp get
  refine List.findIdx?_eq_some_iff_getElem.mpr ⟨lt, beq_self_eq_true _, fun j earlier eq => ?_⟩
  have diff := List.pairwise_iff_getElem.mp unique j i (by simpa using Nat.lt_trans earlier lt)
    (by simpa using lt) earlier
  rw [List.getElem_map, List.getElem_map] at diff
  exact diff (eq_of_beq eq)

variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

theorem separate_names (ok : (reader g std).Accepts p) {c : Callable}
    {a : Prelude.Application} {s : Prelude.Specialization}
    (host : c ∈ (project g p).built.callables) (app : (a,s) ∈ (project g p).outer.apps) :
    c.name ≠ a.id := by
  have src := parallelSource (projected ok).1
  rw [src.1] at host
  rw [src.2.1,src.1] at app
  obtain ⟨i,name,ne⟩ := callable_declared host
  obtain ⟨fs,key⟩ := (applied_key (outer_application app)).2
  intro eq
  exact ne a.name (congrArg Modules.Inst.fn (name_injective (name.symm.trans (eq.trans key))))

theorem supplied_entry (ok : (reader g std).Accepts p) {fn : String} {off : Nat} {t : CallTarget}
    {e : SourcePt} (found : ((reader g std).params p).target fn off = some t)
    (kind : t.kind = .supplied e) :
    ((reader g std).layout p).entry t.name = some e ∧
    ((reader g std).layout p).supplied e = some t.name ∧
    ((reader g std).source p).fn? e.fn = none := by
  obtain ⟨i,a,s,_,app,_,name,_,rfl⟩ := supplied_target ok found kind
  let r := project g p
  have nd : (r.outer.apps.map (·.1.id)).Nodup := by
    unfold r
    rw [(parallelSource (projected ok).1).2.1]
    exact freshApps _
  have idx : r.outer.indexOf? a.id = some i := listed_index nd app
  rw [name,source_read ok]
  refine ⟨?_,?_,no_supplied_name (g := g) (src := p)⟩
  · change (match r.outer.indexOf? a.id with
      | some j => some (Prelude.suppliedPt j)
      | none => (r.built.source.fn? a.id).map Kernel.entryOf) = _
    rw [idx]
  · change (r.calls.points.layout r.built r.outer).supplied (Prelude.suppliedPt i) = _
    have get : r.outer.apps[i]? = some (a,s) := app
    simp [Points.layout, pointLayout, Prelude.LinkedPoints.linkedAt, Prelude.suppliedPoint?, Prelude.suppliedPt, get]

theorem supplied_lookup (ok : (reader g std).Accepts p) {fn : String} {off : Nat} {t : CallTarget}
    {e : SourcePt} (found : ((reader g std).params p).target fn off = some t)
    (kind : t.kind = .supplied e) :
    let r := project g p
    ∃ a s, r.outer.app? t.name = some (a,s) ∧ r.built.callable? t.name = none ∧
      t.closes = (a.name == "shared_close") ∧
      t.params = s.fn.boundary.params.map (fun q => (q.name, q.mode)) ∧
      (a,s) ∈ r.outer.apps ∧ Applied r.built a s := by
  obtain ⟨_,a,s,_,app,used,name,target,_⟩ := supplied_target ok found kind
  have mem := List.mem_of_getElem? app
  have nd : ((project g p).outer.apps.map (·.1.id)).Nodup := by
    rw [(parallelSource (projected ok).1).2.1]
    exact freshApps _
  refine ⟨a,s,?_,?_,by rw [target]; rfl,by rw [target]; rfl,mem,used⟩
  · rw [name]
    unfold Outer.app?
    rw [List.find?_append, show (project g p).outer.apps.find? (·.1.id == a.id) = some (a,s) from listed_find nd mem]
    rfl
  · rw [name]
    have hit : (project g p).outer.app? a.id = some (a,s) := by
      unfold Outer.app?
      rw [List.find?_append, show (project g p).outer.apps.find? (·.1.id == a.id) = some (a,s) from listed_find nd mem]
      rfl
    have src := parallelSource (projected ok).1
    rw [src.2.1,src.1] at hit
    rw [src.1]
    exact (applicationOrigin hit).2

end Kernel.ReadProgram
