module

public import Whitefoot.ReadProgram.DeclarationTypes
public import Whitefoot.DescribeProof.Formed.Keys
public import Whitefoot.StateProof.ExitView

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

def selectedRange (q : BoundaryParam Ty) : Option (String × RangeMode) :=
  match q.mode, q.type with
  | .rangeRef, .run false _ => some (q.name, .contiguous)
  | .rangeRef, _ | .ref, .named (.prelude "Entries") _ _ _ => some (q.name, .run)
  | _, _ => none

private theorem range_mode (q : BoundaryParam Ty) :
    (selectedRange q).isSome =
      (q.mode == .rangeRef || match q.mode, q.type with
        | .ref, .named (.prelude "Entries") _ _ _ => true
        | _, _ => false) := by
  unfold selectedRange
  cases q with
  | mk x mode ty =>
    dsimp only
    cases mode <;> cases ty <;> try rfl
    all_goals
      first
      | rename_i id args cs fs
        cases id <;> try rfl
        rename_i n
        by_cases en : n = "Entries"
        · subst n; rfl
        · split <;> split <;> first | rfl | grind
      | rename_i paged elem
        cases paged <;> rfl

private theorem range_at {ps : List (BoundaryParam Ty)} {q : BoundaryParam Ty}
    (unique : (ps.map (·.name)).Nodup) (mem : q ∈ ps) :
    ((ps.filterMap selectedRange).lookup q.name).isSome = (selectedRange q).isSome := by
  have key (r : BoundaryParam Ty) (x : String) (m : RangeMode)
      (read : selectedRange r = some (x,m)) : r.name = x := by
    unfold selectedRange at read
    split at read <;> cases read <;> rfl
  cases h : selectedRange q with
  | some pair =>
    obtain ⟨x,m⟩ := pair
    rw [key q x m h]
    exact ExitProof.lookup_isSome_of_mem (b := m) (List.mem_filterMap.mpr ⟨q,mem,h⟩)
  | none =>
    cases get : (ps.filterMap selectedRange).lookup q.name with
    | none => rfl
    | some m =>
      obtain ⟨r,hr,read⟩ := List.mem_filterMap.mp (ReadRecords.mem_of_lookup get)
      have eq := DescribeProof.Formed.same_of_nodup_map unique r hr q mem (key r q.name m read)
      rw [eq,h] at read
      contradiction

/-- The exact range table, including the special case for a reference
to selected map entries. No agreement of mode tags is assumed. -/
theorem supplied_ranges (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget} {e : SourcePt}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .supplied e)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) :
    ∃ a s, (project g p).outer.app? t.name = some (a,s) ∧
      t.params = s.fn.boundary.params.map (fun q => (q.name,q.mode)) ∧
      ∀ q ∈ s.fn.boundary.params,
        (sig.ranges.lookup q.name).isSome =
          (q.mode == .rangeRef || match q.mode, q.type with
            | .ref, .named (.prelude "Entries") _ _ _ => true
            | _, _ => false) := by
  let r := project g p
  obtain ⟨a,s,app,miss,_,params,_,used⟩ := supplied_lookup ok found kind
  refine ⟨a,s,app,params,?_⟩
  change declarationOf? r.built r.outer r.input.chapterSetting some t.name = _ at read
  unfold declarationOf? at read
  rw [miss] at read
  obtain ⟨⟨_,_⟩,ha,tail⟩ := Option.bind_eq_some_iff.mp read
  rw [app] at ha
  cases ha
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,hs,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  unfold suppliedSignature at hs
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hs
  cases eq
  intro q mem
  change ((s.fn.boundary.params.filterMap selectedRange).lookup q.name).isSome = _
  rw [range_at (applied_params used).1 mem]
  exact range_mode q

def hostMode : MT → PassMode
  | .ref (.one _) => .ref
  | .ref (.run ..) => .rangeRef
  | _ => .owned

private theorem map_modes {xs : List (String × MT)} {ps : List (BoundaryParam Ty)}
    {f : String × MT → Option (BoundaryParam Ty)} (read : xs.mapM f = some ps)
    (mode : ∀ x y, f x = some y → (y.name,y.mode) = (x.1,hostMode x.2)) :
    ps.map (fun y => (y.name,y.mode)) = xs.map fun x => (x.1,hostMode x.2) := by
  induction xs generalizing ps with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y,hy,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [List.map_cons,List.map_cons,mode _ _ hy,ih rest]

private theorem boundary_ranges {b : Built} {c : Callable} {d : Boundary Ty RelClause}
    (read : b.boundary? c = some d) :
    d.params.map (fun q => (q.name,q.mode)) = c.params.map fun x => (x.1,hostMode x.2) := by
  unfold Built.boundary? Callable.boundary at read
  obtain ⟨_,hp,tail⟩ := Option.bind_eq_some_iff.mp read
  iterate 3 obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  cases tail
  apply map_modes hp
  rintro ⟨x,t⟩ y eq
  cases t with
  | ref k => cases k <;> cases eq <;> rfl
  | owned => cases eq; rfl
  | unread => cases eq

theorem host_ranges (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget} {fn : String} {writes : List String} {ends : Bool}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) :
    t.params = sig.params.map (fun q => (q.1,hostMode q.2.1)) ∧
      ∃ c tree, (project g p).built.callable? t.name = some c ∧ c.tree = some tree ∧
        sig.ranges = writtenRanges tree := by
  let r := project g p
  obtain ⟨c,atName,_,_,_,_,_,d,bd,params,_⟩ := host_lookup ok found kind
  change declarationOf? r.built r.outer r.input.chapterSetting some t.name = _ at read
  unfold declarationOf? at read
  rw [atName] at read
  dsimp only at read
  split at read
  · contradiction
  obtain ⟨_,hs,tail⟩ := Option.bind_eq_some_iff.mp read
  iterate 3 obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  cases tail
  constructor
  · rw [params,boundary_ranges bd,(signature_params (I := r.input) hs).1]
    change _ = (c.params.map marked).map (fun q => (q.1,hostMode q.2.1))
    rw [List.map_map]
    rfl
  · unfold signatureOf at hs
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hs
    cases eq
    unfold Built.boundary? Callable.boundary at bd
    iterate 2 obtain ⟨_,_,bd⟩ := Option.bind_eq_some_iff.mp bd
    obtain ⟨_,block,_⟩ := Option.bind_eq_some_iff.mp bd
    obtain ⟨tree,treeAt,_⟩ := Option.bind_eq_some_iff.mp block
    exact ⟨c,tree,atName,treeAt,by simp [treeAt]⟩

end Kernel.ReadProgram
