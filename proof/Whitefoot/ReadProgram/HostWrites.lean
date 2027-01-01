module

public import Whitefoot.ReadProgram.DeclarationTypes

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem written_at {b : Parts} {i : Modules.Inst} {m : Modules.ModId}
    {f : Modules.FileId} {d : Modules.DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable}
    (found : callableAt b i m f d bodied tree = some c) {e : RowEntry} (mem : e ∈ c.row) :
    ∃ inv w, readEntry inv c.params w = some e := by
  unfold callableAt at found
  split at found
  · cases found
    obtain ⟨_,entry,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨w,_,eq⟩ := List.mem_map.mp entry
    exact ⟨_,w,eq.trans h⟩
  · contradiction

private theorem written_entry (ok : (reader g std).Accepts p) {c : Callable}
    (listed : c ∈ (project g p).built.callables) {e : RowEntry} (mem : e ∈ c.row) :
    ∃ inv w, readEntry inv c.params w = some e := by
  rw [(parallelSource (projected ok).1).1] at listed
  unfold builtOf assembledOf Built.binding calledOf at listed
  obtain ⟨i, _, read⟩ := List.mem_filterMap.mp listed
  obtain ⟨⟨m,f,d⟩, _, found⟩ := Option.bind_eq_some_iff.mp read
  exact written_at found mem

private theorem whole_steps {inv : Inventory} {t : Ty} {ss : List RStep}
    (region : regionOf inv t ss = some {path := []}) : ss = [] := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    cases s <;> simp only [regionOf] at region
    all_goals try split at region
    all_goals simp [Option.bind_eq_some_iff,Option.map_eq_some_iff] at region

private theorem root_type {inv : Inventory} {ps : List (String × MT)} {w : WrittenEntry} {e : RowEntry}
    (read : readEntry inv ps w = some e) (root : e.region = {path := []}) :
    e.entry.steps = [] ∧ ∃ u t, ps.lookup e.entry.root = some u ∧ referentOf u = some t := by
  rcases w with ⟨cat,x,rest⟩
  unfold readEntry at read
  obtain ⟨t,ty,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨u,look,h⟩ := Option.bind_eq_some_iff.mp ty
  obtain ⟨⟨ss,flag⟩,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,region,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  cases flag
  · exact ⟨whole_steps (region.trans (congrArg some root)),u,t,look,h⟩
  · cases congrArg RowRegion.selection root

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

def writtenType {I : ChapterInput} (sig : EntrySig I.chapterSetting) (name : String) : Option MT :=
  (sig.params.find? (·.1 == name)).bind fun q => I.chapterSetting.referent q.2.1

def refsOf (ps : List (String × MT)) :=
  ps.filterMap fun (x,t) => (referentOf t).map (x,·)

private theorem refs_lookup (ps : List (String × MT)) {x : String} {u : MT} {t : Ty}
    (h : ps.lookup x = some u) (ref : referentOf u = some t) : (refsOf ps).lookup x = some t := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rw [List.lookup_cons] at h
    unfold refsOf
    rw [List.filterMap_cons]
    split at h
    · cases h
      rename_i yes
      simp [ref,List.lookup_cons,yes]
    · rename_i ne
      have done := ih h
      unfold refsOf at done
      cases eq : referentOf q.2 <;> simp [eq,List.lookup_cons,ne,done]

private theorem typed_name {I : ChapterInput} {sig : EntrySig I.chapterSetting}
    {ps : List (String × MT)} (params : sig.params = ps.map marked)
    (nd : (ps.map Prod.fst).Nodup) {x : String} {u : MT} {t : Ty}
    (h : ps.lookup x = some u) (ref : referentOf u = some t) :
    writtenType (I := I) sig x = some (.owned t) := by
  have names : (sig.params.map Prod.fst).Nodup := by
    rw [params]
    change ((ps.map marked).map Prod.fst).Nodup
    rw [List.map_map]
    exact nd
  have mem : marked (x,u) ∈ sig.params := by
    rw [params]
    exact List.mem_map_of_mem (ReadRecords.mem_of_lookup h)
  unfold writtenType
  have find : sig.params.find? (·.1 == x) = some (marked (x,u)) := listed_find names mem
  rw [find]
  cases u with
  | ref k => cases k <;> cases ref <;> rfl
  | _ => contradiction

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem ordered {I : ChapterInput} {sig : EntrySig I.chapterSetting} {c : Callable}
    (ok : (reader g std).Accepts p) (listed : c ∈ (project g p).built.callables)
    (params : sig.params = c.params.map marked)
    {inv : Inventory} {es : List RowEntry} (subset : es ⊆ c.row)
    (whole : ∀ e ∈ es, e.entry.cat == .writes → e.region = {path := []})
    {ts : List Ty} (typed : writtenTypes inv (refsOf c.params) (es.map (·.entry)) = some ts) :
    ((es.filter (·.entry.cat == .writes)).map (·.entry.root)).mapM (writtenType (I := I) sig) =
      some (ts.map MT.owned) := by
  unfold writtenTypes at typed
  induction es generalizing ts with
  | nil => cases typed; rfl
  | cons e es ih =>
    have sub : es ⊆ c.row := fun _ h => subset (List.mem_cons_of_mem _ h)
    have tail := (List.forall_mem_cons.mp whole).2
    rw [List.map_cons,List.filter_cons] at typed
    rw [List.filter_cons]
    cases writes : e.entry.cat == .writes with
    | false =>
      simp only [writes,Bool.false_eq_true,↓reduceIte] at typed ⊢
      exact ih sub tail typed
    | true =>
      obtain ⟨_,_,read⟩ := written_entry ok listed (subset List.mem_cons_self)
      obtain ⟨empty,_,_,h,ref⟩ := root_type read (whole e List.mem_cons_self writes)
      have get := typed_name (I := I) params (callable_names ok listed) h ref
      simp only [writes,↓reduceIte,List.mapM_cons,refs_lookup _ h ref,empty,List.foldlM_nil,
        Option.bind_some] at typed
      obtain ⟨_,head,typed⟩ := Option.bind_eq_some_iff.mp typed
      cases head
      obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp typed
      cases eq
      simp only [↓reduceIte,List.map_cons,List.mapM_cons,get,ih sub tail rest]
      rfl

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem host_written_types (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {fn : String} {writes : List String} {ends : Bool}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    (whole : ∀ w ∈ ((reader g std).setting p).rowWrites t.name, w.2 = { path := [] }) :
    ((((reader g std).setting p).rowWrites sig.fn).map Prod.fst).mapM
      (writtenType (I := (project g p).input) sig) = some written := by
  let r := project g p
  obtain ⟨c,hit,_,_,_,_,_,_,_,_,_,_,listed,supplied⟩ := host_lookup ok found kind
  rw [(declaration_supplied ok read).1]
  rw [(rows g std p t.name).1,rowRegions,hit] at whole ⊢
  change declarationOf? r.built r.outer r.input.chapterSetting some t.name = _ at read
  unfold declarationOf? at read
  rw [hit] at read
  simp only [supplied,Bool.not_true,Bool.false_eq_true,↓reduceIte] at read
  obtain ⟨_,hs,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨ts,types,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨ws,own,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  have ownEq : ∀ (xs : List Ty) (ys : List MT), xs.mapM (fun t => some (MT.owned t)) = some ys →
      ys = xs.map MT.owned := by
    intro xs ys map
    induction xs generalizing ys with
    | nil => cases map; rfl
    | cons t xs ih =>
      rw [List.mapM_cons] at map
      obtain ⟨_,first,map⟩ := Option.bind_eq_some_iff.mp map
      cases first
      obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp map
      cases eq
      rw [ih _ rest]
      rfl
  have same : written = ts.map MT.owned := ownEq _ _ own
  rw [same,List.map_map]
  apply ordered (I := r.input) ok listed
    (signature_params (I := r.input) hs).1 (fun _ h => h) _ types
  intro e mem yes
  exact whole _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,yes⟩))

end Kernel.ReadProgram
