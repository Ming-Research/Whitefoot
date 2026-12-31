module

public import Whitefoot.ReadRecords.TypesProof
public import Whitefoot.ReadRecords.Program

/-!
# The program read from a build's input is in the source format (MOD-1, MOD-2)

`readProgram_format` has no hypothesis: every record comes from its bytes, a
module path is lowercase words, and a file at the place of a module's
interface is read only where it is one of that module's records.
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open RenderInv
open Modules (FileId ModId DirId GraphRecord)
open L3.SourceRecord (ItemFormat interfaceRecorded projectRecords)

/-! ## Graph records -/

theorem modulePath_words {n : Tree} (h : Good n) (hq : n.prod = "module_path") :
    ∀ s ∈ (modulePath n).comps, Modules.isTypeId s = false := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .seq [.alt [k "pkg", k "std", .term .ident],
    .star (.seq [k "::", .term .ident])]) (by decide +kernel)
  obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons s
  obtain ⟨t, rfl, root⟩ := root_of ha (fun t m => h.leaf (List.mem_append_left _ m))
  obtain ⟨m, b, rfl, hm, hb⟩ := inv_seqCons hb
  cases inv_seqNil hb
  have words := names_ident (ks := m)
    (fun x hx => (kid_of hm x hx).mono (fun y hy => by simp [termsE, termsL, k] at hy ⊢; exact hy.symm)
      (fun q hq => by simp [refsE, refsL, k] at hq))
    (fun x hx => h.leaf (by simp [Tree.kids, hx]))
  have e : pathNames (leaves (.node "module_path" ([Tree.leaf t] ++ (m ++ [])))) = t :: pathNames (toksOf m) := by
    rw [leaves_node, show toksOf ([Tree.leaf t] ++ (m ++ [])) = [t] ++ toksOf m by simp, names_append, names_root root]
    rfl
  intro s hs
  unfold modulePath at hs
  rw [e] at hs
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
  exact (words y hy).notTypeId

theorem good_graph {bs : Bytes} {t : Tree} (h : treeOf .graph bs = some t) : Good t ∧ t.prod = "graph_file" := by
  unfold treeOf at h
  split at h
  · rename_i t' toks e
    cases h
    obtain ⟨all, flat, der⟩ := judgeRecord_derived e
    obtain ⟨s, tt⟩ := (recognitionExact _ toks).1 (start_isSome .graph) _ der
    obtain ⟨p, kids, e, hp, hk⟩ := inv_ref s
    cases e
    exact ⟨⟨.ref hp hk, fun x hx => (judged_tokens lexShaped all x (by rw [flat, ← tt]; exact hx)).1⟩, rfl⟩
  · cases h

theorem readGraph_paths {f : FileId} {t : Tree} (h : Good t) :
    ∀ path ∈ Modules.registeredIn (readGraph f t), ∀ s ∈ path, Modules.isTypeId s = false := by
  intro path hp
  obtain ⟨row, hr, e⟩ := List.mem_filterMap.mp hp
  obtain ⟨n, hn, er⟩ := List.mem_filterMap.mp (show row ∈ (gather (readRowOf { file := f }) (children t "module_row")).1 from hr)
  have good := (h.childIn hn).good
  unfold readRowOf at er
  split at er
  · rename_i p deps hc
    cases er
    have found := good.childIn (show p ∈ children n "module_path" by rw [hc]; exact List.mem_cons_self)
    split at e
    · cases e
      exact modulePath_words found.good found.prod
    · cases e
  · unfold missing at er
    cases er

theorem mem_treesOf {src : SourceProgram} {kind : RecordKind} {f : FileId} {t : Tree}
    (h : (f, t) ∈ treesOf src kind) : ∃ bs, treeOf kind bs = some t := by
  obtain ⟨⟨g, k', bs⟩, _, e⟩ := List.mem_filterMap.mp h
  dsimp only at e
  split at e
  · rename_i same
    obtain ⟨t', ht, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    refine ⟨bs, ?_⟩
    cases k' <;> cases kind <;> first | exact absurd same (by decide) | exact ht
  · cases e

/-- Every module path the graph records register is lowercase words. -/
theorem modulePaths (src : SourceProgram) :
    ∀ d, ∀ path ∈ Modules.registeredIn ((readProgram src).graphAt d), ∀ s ∈ path, Modules.isTypeId s = false := by
  apply L3.SourceRecord.module_paths
  rw [List.all_eq_true]
  rintro ⟨d, g⟩ hg
  obtain ⟨⟨f, t⟩, ht, e⟩ := List.mem_filterMap.mp (show (d, g) ∈ (frameOf src).graphs from hg)
  dsimp only at e
  split at e
  · cases e
    obtain ⟨bs, hb⟩ := mem_treesOf ht
    rw [List.all_eq_true]
    intro path hp
    rw [List.all_eq_true]
    intro s hs
    rw [readGraph_paths (good_graph hb).1 path hp s hs]
    rfl
  · cases e

/-! ## Interface records -/

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {f : α} {b : β} (h : l.lookup f = some b) :
    (f, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨g, c⟩ := e
    rw [List.lookup_cons] at h
    split at h
    · rename_i same
      cases h
      rw [beq_iff_eq.mp same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The registered modules are among those the reader looks at. -/
theorem mem_modulesOf {p : Modules.Program} {m : ModId} (h : p.isRegistered m = true) : m ∈ modulesOf p := by
  have listed : ∀ d x, x ∈ Modules.registeredIn (p.graphAt d) →
      (⟨d, x⟩ : ModId) ∈ p.graphs.flatMap fun (d, g) => (Modules.registeredIn g).map (⟨d, ·⟩) := by
    intro d x hx
    unfold Modules.Program.graphAt at hx
    cases hl : p.graphs.lookup d with
    | none =>
      rw [hl] at hx
      simp [Modules.registeredIn] at hx
    | some g =>
      rw [hl] at hx
      exact List.mem_flatMap.mpr ⟨(d, g), mem_of_lookup hl, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  refine List.mem_filter.mpr ⟨?_, h⟩
  obtain ⟨d, x⟩ := m
  unfold Modules.Program.isRegistered Modules.Program.registered at h
  have h := List.contains_iff_mem.mp h
  dsimp only at h
  split at h
  · split at h
    · rename_i same
      rw [beq_iff_eq.mp same, List.mem_singleton.mp h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (listed d x h)
  · exact List.mem_cons_of_mem _ (listed d x h)

/-- A module's interface declares nothing the module does not have. -/
theorem interfaces (src : SourceProgram) (n : ModId) : interfaceRecorded (readProgram src) n = true := by
  unfold interfaceRecorded
  cases reg : (readProgram src).isRegistered n with
  | false => rfl
  | true =>
    cases hl : (readProgram src).records.lookup n.interfaceFile with
    | none =>
      have : ((readProgram src).view n.interfaceFile).decls = [] := by
        unfold Modules.Program.view
        rw [hl]
        rfl
      rw [this]
      rfl
    | some v =>
      obtain ⟨⟨f, t⟩, hf, e⟩ := List.mem_map.mp (mem_of_lookup hl)
      have file : f = n.interfaceFile := congrArg Prod.fst e
      obtain ⟨_, own⟩ := List.mem_filter.mp hf
      unfold belongs at own
      rw [Bool.and_eq_true] at own
      have at' := List.all_eq_true.mp own.2 n (mem_modulesOf (p := frameOf src) reg)
      rw [file] at at'
      have has : (((readProgram src).recordsOf n).contains n.interfaceFile) = true := by
        have eq : ((n.interfaceFile != n.interfaceFile) || ((readProgram src).recordsOf n).contains n.interfaceFile) = true := at'
        simpa using eq
      rw [has, Bool.or_true]

end Kernel.ReadRecords
