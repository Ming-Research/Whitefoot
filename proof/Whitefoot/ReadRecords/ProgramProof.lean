module

public import Whitefoot.ReadRecords.ItemsProof
public import Whitefoot.ReadRecords.GraphsProof

/-!
# The program read from a build's input is in the source format (GRAM-2)

`readProgram_format` has no hypothesis, and `source_unread` says what a
source record can leave unread.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (FileId)

theorem readProgram_format (src : SourceProgram) : L3.SourceFormat (readProgram src) := by
  refine L3.SourceRecord.format_of_derived readItem_format ?_ (interfaces src) (modulePaths src) rfl
  intro f t h
  obtain ⟨bs, hb⟩ := mem_treesOf (List.mem_filter.mp h).1
  unfold treeOf at hb
  split at hb
  · rename_i t' toks e
    cases hb
    exact ⟨bs, toks, e⟩
  · cases hb

/-- What a source record's tree leaves unread is an `atomic` statement, a
`spawn` call or the entry former. -/
theorem source_unread {bs : Bytes} {t : Tree} (h : treeOf .source bs = some t) (f : FileId) :
    ∀ u ∈ t.kids.flatMap (unreadIn f), u.form = .atomicStmt ∨ u.form = .spawnCall ∨ u.form = .entryPlace := by
  unfold treeOf at h
  split at h
  · rename_i t' toks e
    cases h
    obtain ⟨ns, rfl, all⟩ := L3.SourceRecord.derived_items e
    intro u hu
    obtain ⟨n, hn, hu⟩ := List.mem_flatMap.mp hu
    exact unread_reported f n (all n hn) u hu
  · cases h

end Kernel.ReadRecords
