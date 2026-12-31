module

public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.TypeProof.Domains

/-! # From source items to the input of the module verdict

The item reader sees the whole GRAM-2 item, including its publication
marker. Its obligation concerns just that item and the uses it emits.
Assembly preserves their order and introduces no further checks.
-/

@[expose] public section


namespace Kernel.L3.SourceRecord

open Modules (FileId ItemView RecordView Use)
open RenderInv

/-- The syntax facts available to an item reader before name resolution. -/
def ItemSyntax (n : Tree) : Prop :=
  Shapes (.ref "item") [n] ∧ ∀ x ∈ n.tokens, x.shaped = true ∧ Passes x

theorem derived_items {bs : Bytes} {t : Tree} {toks : List Tok}
    (h : judgeRecord .source bs = .derived t toks) :
    ∃ ns, t = .node "program" ns ∧ ∀ n ∈ ns, ItemSyntax n := by
  obtain ⟨hall, hflat, hder⟩ := judgeRecord_derived h
  obtain ⟨hsh, htt⟩ := (recognitionExact _ toks).1 (start_isSome .source) t hder
  obtain ⟨ns, rfl, hi⟩ := source_inv hsh
  refine ⟨ns, rfl, fun n hn => ⟨hi n hn, fun x hx => ?_⟩⟩
  apply judged_tokens lexShaped hall x
  rw [hflat, ← htt, tokens_node]
  exact mem_tokensList hn hx

/-- A declaration can use its own occurrences in any enclosing record.
In particular, it cannot rely on a sibling to supply a missing use. -/
structure ItemFormat (f : FileId) (part : ItemView × List Use) : Prop where
  unfilled : part.1.untyped = part.1
  written : ∀ u ∈ part.2, u.site.file = f ∧ u.kind.path?.isSome = true
  shape : ∀ d, part.1 = .decl d → SourceRecord.shape d = true
  kinds : ∀ d, part.1 = .decl d → SourceRecord.kindShape d = true
  aliases : ∀ a, part.1 = .aliasItem a → SourceRecord.aliasClass a = true
  paths : ∀ d, part.1 = .decl d → ∀ r : RecordView, (∀ u ∈ part.2, u ∈ r.uses) →
    SourceRecord.paths f r d = true

/-- A witness emitted for one occurrence keeps its file and lookup domain. -/
theorem covered_of_emitted {f : FileId} {r : RecordView} {uses : List Use}
    {u : Use} {dom : Modules.Domain} {q : Modules.Path}
    (included : ∀ v ∈ uses, v ∈ r.uses) (emitted : u ∈ uses)
    (file : u.site.file = f) (kind : u.kind = .path dom q) : covered f r dom q = true := by
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨u, included u emitted, ?_⟩))
  rw [file, kind]
  rcases q with ⟨root, cs⟩
  have hd : (dom == dom) = true := by cases dom <;> rfl
  have hr : (root == root) = true := by
    cases root with
    | ident s => exact (show (s == s) = true by simp)
    | _ => rfl
  change (f == f && (dom == dom && (root == root && cs == cs))) = true
  simp [hd, hr]

def assemble (parts : List (ItemView × List Use)) : RecordView :=
  { items := parts.map Prod.fst, uses := parts.flatMap Prod.snd }

structure RecordFormat (f : FileId) (r : RecordView) : Prop where
  unfilled : r.untyped = r
  decls : ∀ d ∈ r.decls, paths f r d = true ∧ shape d = true
  kinds : ∀ d ∈ r.decls, kindShape d = true
  aliases : ∀ a ∈ r.aliases, aliasClass a = true

theorem assemble_format {f : FileId} {parts : List (ItemView × List Use)}
    (localItems : ∀ a ∈ parts, ItemFormat f a) : RecordFormat f (assemble parts) := by
  have found : ∀ d ∈ (assemble parts).decls, ∃ a ∈ parts, a.1 = .decl d := by
    intro d hd
    have mem : ItemView.decl d ∈ (assemble parts).items := by
      unfold RecordView.decls Modules.itemDecls at hd
      obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp hd
      cases i <;> cases eq
      exact hi
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
    exact ⟨a, ha, eq⟩
  have foundAlias : ∀ x ∈ (assemble parts).aliases, ∃ a ∈ parts, a.1 = .aliasItem x := by
    intro x hx
    have mem : ItemView.aliasItem x ∈ (assemble parts).items := by
      unfold Modules.RecordView.aliases at hx
      obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp hx
      cases i <;> cases eq
      exact hi
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
    exact ⟨a, ha, eq⟩
  constructor
  · have hi : (assemble parts).items.map ItemView.untyped = (assemble parts).items := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro i mem
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
      exact (localItems a ha).unfilled
    have hu : (assemble parts).uses.filter (fun u => u.kind.path?.isSome) = (assemble parts).uses := by
      apply List.filter_eq_self.mpr
      intro u mem
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp mem
      exact ((localItems a ha).written u h).2
    unfold RecordView.untyped
    rw [hi, hu]
  · intro d hd
    obtain ⟨a, ha, eq⟩ := found d hd
    have item := localItems a ha
    exact ⟨item.paths d eq _ (fun u hu => List.mem_flatMap.mpr ⟨a, ha, hu⟩), item.shape d eq⟩
  · intro d hd
    obtain ⟨a, ha, eq⟩ := found d hd
    exact (localItems a ha).kinds d eq
  · intro x hx
    obtain ⟨a, ha, eq⟩ := foundAlias x hx
    exact (localItems a ha).aliases x eq

/-- Lookup reads the first matching record. A missing file gives no
declarations. Erasure below still visits every record, even a later match. -/
private theorem lookup_format (f : FileId) (rs : List (FileId × RecordView))
    (good : ∀ g r, (g, r) ∈ rs → RecordFormat g r) :
    RecordFormat f ((rs.lookup f).getD {}) := by
  induction rs with
  | nil => exact ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons a rs ih =>
    obtain ⟨g, r⟩ := a
    rw [List.lookup_cons]
    by_cases same : f = g
    · subst g
      simpa using good f r List.mem_cons_self
    · have ne : (f == g) = false := by simp [same]
      rw [ne]
      exact ih fun k s h => good k s (List.mem_cons_of_mem _ h)

private theorem graph_mem {l : List (Modules.DirId × Modules.GraphRecord)} {d : Modules.DirId}
    {g : Modules.GraphRecord} (h : l.lookup d = some g) : (d, g) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e l ih =>
    obtain ⟨k, c⟩ := e
    cases hk : d == k
    · simp only [List.lookup, hk] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [List.lookup, hk, Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hk]
      exact List.mem_cons_self

/-- The graph records' module paths, checked record by record. -/
theorem module_paths {p : Modules.Program}
    (h : (p.graphs.all fun g => (Modules.registeredIn g.2).all fun path => path.all fun s => !Modules.isTypeId s) = true) :
    ∀ d, ∀ path ∈ Modules.registeredIn (p.graphAt d), ∀ s ∈ path, Modules.isTypeId s = false := by
  intro d path hp s hs
  unfold Modules.Program.graphAt at hp
  cases hl : p.graphs.lookup d with
  | none =>
    rw [hl] at hp
    simp [Modules.registeredIn] at hp
  | some g =>
    rw [hl] at hp
    have each := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (graph_mem hl)) path hp) s hs
    simpa using each

theorem program_format {p : Modules.Program}
    (files : ∀ n, interfaceRecorded p n = true)
    (paths : ∀ d, ∀ path ∈ Modules.registeredIn (p.graphAt d), ∀ s ∈ path, Modules.isTypeId s = false)
    (good : ∀ f r, (f, r) ∈ p.records → RecordFormat f r) : SourceFormat p := by
  refine ⟨?_, fun f d hd => ((lookup_format f _ good).decls d hd).1,
    fun f d hd => ((lookup_format f _ good).decls d hd).2,
    fun f d hd => (lookup_format f _ good).kinds d hd,
    fun f a ha => (lookup_format f _ good).aliases a ha, files, paths⟩
  change (p.records.map fun a => (a.1, a.2.untyped)) = p.records
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  rintro ⟨f, r⟩ mem
  exact congrArg (fun v => (f, v)) (good f r mem).unfilled

/-- One contribution for each item of each file, in source order. -/
def projectRecords (read : FileId → Tree → ItemView × List Use)
    (files : List (FileId × Tree)) : List (FileId × RecordView) :=
  files.map fun (f, t) => (f, assemble (t.kids.map (read f)))

variable {read : FileId → Tree → ItemView × List Use} {files : List (FileId × Tree)}
  {p : Modules.Program}

theorem format_of_derived
    (reader : ∀ f n, ItemSyntax n → ItemFormat f (read f n))
    (derived : ∀ f t, (f, t) ∈ files → ∃ bs toks, judgeRecord .source bs = .derived t toks)
    (interfaces : ∀ n, interfaceRecorded p n = true)
    (paths : ∀ d, ∀ path ∈ Modules.registeredIn (p.graphAt d), ∀ s ∈ path, Modules.isTypeId s = false)
    (records : p.records = projectRecords read files) : SourceFormat p := by
  apply program_format interfaces paths
  intro f r mem
  rw [records] at mem
  obtain ⟨⟨g, t⟩, ht, eq⟩ := List.mem_map.mp mem
  obtain ⟨bs, toks, h⟩ := derived g t ht
  obtain ⟨ns, rfl, hi⟩ := derived_items h
  cases eq
  apply assemble_format
  intro a ha
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
  exact reader _ n (hi n hn)

/-- The raw verdict and the projection concern the very same program. -/
theorem modulesPass_of_derived {pr : Modules.Params} {l3 : L3Params}
    {sel : Modules.Select} {u : Modules.BoundUnit}
    (reader : ∀ f n, ItemSyntax n → ItemFormat f (read f n))
    (derived : ∀ f t, (f, t) ∈ files → ∃ bs toks, judgeRecord .source bs = .derived t toks)
    (interfaces : ∀ n, interfaceRecorded p n = true)
    (paths : ∀ d, ∀ path ∈ Modules.registeredIn (p.graphAt d), ∀ s ∈ path, Modules.isTypeId s = false)
    (records : p.records = projectRecords read files)
    (raw : RawModulesPass pr l3 sel p u) : ModulesPass pr l3 sel p u :=
  ⟨raw, format_of_derived reader derived interfaces paths records⟩

end Kernel.L3.SourceRecord
