import Whitefoot
set_option autoImplicit false

-- FILE Whitefoot.OpProof.WindowFacts
namespace Kernel.WinFacts
theorem filter_congr_mem_v0 {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.filter p = l.filter q :=
  by intros; apply List.filter_congr <;> assumption
end Kernel.WinFacts

-- FILE Whitefoot.ConcurrencyProof.StepWalk
theorem Kernel.StepWalk.lifecycleWrite_counts :
    type_of% @Kernel.lifecycleWrite_counts := @Kernel.lifecycleWrite_counts

theorem Kernel.StepWalk.counts_emit :
    type_of% @Kernel.Machine.emit_counts := @Kernel.Machine.emit_counts

theorem Kernel.StepWalk.goto_id : type_of% @Kernel.Strand.goto_id := @Kernel.Strand.goto_id

theorem Kernel.StepWalk.found_id : type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

-- FILE Whitefoot.ConcurrencyProof.MemberLineage.Locality
namespace Kernel.Lineage
theorem chain_v0 {x y z : StrandId} (h : x <+: y) (k : y <+: z) : x <+: z :=
  h.trans k
end Kernel.Lineage

-- FILE Whitefoot.ConcurrencyProof.MemberLineage.Origins
theorem Kernel.Lineage.foundId : type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

-- FILE Whitefoot.ConcurrencyProof.FrameStep
namespace Kernel.FrameStep
export Kernel.Store (put_acts)
export Kernel.Machine (emit_store)
export Kernel.StepWalk (setStrand_mem)
end Kernel.FrameStep

theorem Kernel.FrameStep.counts_ite :
    type_of% @Kernel.Lineage.countsSet := @Kernel.Lineage.countsSet

-- FILE Whitefoot.ConcurrencyProof.OwnStep
namespace Kernel.OwnStep
export Kernel (inOrderMembers_strands)
end Kernel.OwnStep

-- FILE Whitefoot.OwnProofs.Strands
namespace Kernel.Strands
export Kernel.OwnStep (reduceCell_strands setCounts_strands)
end Kernel.Strands

namespace Kernel.Strands
theorem reduceCells_strands_v0 {P : Type} {s : StrandId} {r : StrandReach} {acts : List ActId} :
    ∀ (cs : List Cell) (i : Nat) (m₁ m₂ : Machine P),
      reduceCells m₁ s r acts i cs = .ok m₂ → m₂.strands = m₁.strands :=
  by intros; apply @Kernel.OwnStep.reduceCells_strands <;> assumption
end Kernel.Strands

namespace Kernel.Strands
theorem reduceCells_strands_v1 {P : Type} {s : StrandId} {r : StrandReach} {acts : List ActId} :
    ∀ (cs : List Cell) (i : Nat) (m₁ m₂ : Machine P),
      reduceCells m₁ s r acts i cs = .ok m₂ → m₂.strands = m₁.strands :=
  by intros; apply Kernel.OwnStep.reduceCells_strands <;> assumption
end Kernel.Strands

namespace Kernel.Strands
theorem joinResults_strands_v0 {P : Type} {s : StrandId} {r : StrandReach} :
    ∀ (ids : List StrandId) (m₁ m₂ : Machine P), joinResults m₁ s r ids = .ok m₂ → m₂.strands = m₁.strands :=
  by intros; apply @Kernel.OwnStep.joinResults_strands <;> assumption
end Kernel.Strands

namespace Kernel.Strands
theorem joinResults_strands_v1 {P : Type} {s : StrandId} {r : StrandReach} :
    ∀ (ids : List StrandId) (m₁ m₂ : Machine P), joinResults m₁ s r ids = .ok m₂ → m₂.strands = m₁.strands :=
  by intros; apply Kernel.OwnStep.joinResults_strands <;> assumption
end Kernel.Strands

-- FILE Whitefoot.OwnProofs.Overlap
theorem Kernel.ov_root?_mem : type_of% @Kernel.mem_roots_of_root? := @Kernel.mem_roots_of_root?

namespace Kernel
theorem ov_prefix_trans_v0 {l₁ l₂ l₃ : List Nat} (h₁ : l₁ <+: l₂) (h₂ : l₂ <+: l₃) : l₁ <+: l₃ :=
  h₁.trans h₂
end Kernel

-- FILE Whitefoot.SyntaxProof.FloatLeast
theorem Kernel.FloatLeast.take_drop :
    type_of% @Kernel.takeWhile_append_drop := @Kernel.takeWhile_append_drop

theorem Kernel.FloatLeast.text_chars : type_of% @Kernel.charsText_toList := @Kernel.charsText_toList

-- FILE Whitefoot.SyntaxProof.GrammarDataKernel
abbrev Kernel.GrammarData.reservedLit := @Kernel.wordsLit

theorem Kernel.GrammarData.reserved_eq :
    type_of% @Kernel.reservedWords_eq := @Kernel.reservedWords_eq

-- FILE Whitefoot.SyntaxProof.GrammarData
namespace Kernel.GrammarData
theorem arrayTerm_v0 (ts : List Terminal) (i : Nat) :
    ts.toArray.getD i default = ts.getD i default :=
  by simp
end Kernel.GrammarData

-- FILE Whitefoot.SyntaxProof.Lowering
theorem Kernel.LoweringProof.lookup_mem :
    type_of% @Kernel.production?_mem := @Kernel.production?_mem

theorem Kernel.LoweringProof.at_index :
    type_of% @Kernel.getElem?_listIndex := @Kernel.getElem?_listIndex

theorem Kernel.LoweringProof.rule_index : type_of% @Kernel.ruleAt_eq := @Kernel.ruleAt_eq

theorem Kernel.LoweringProof.lhs_name : type_of% @Kernel.lhs_mem_ntNames := @Kernel.lhs_mem_ntNames

-- FILE Whitefoot.SyntaxProof.Recognize
namespace Kernel.RecognizeProof
export Kernel (deriveWith mem_of_listIndex_lt mem_grammarTerms derive_eq_with termsArray_getD
  listIndex_lt tokSats_complete ext_mem listIndex_eraseDups termIndex_of_getElem? ruleAt_eq
  termIndex_lt laOverlap_self lhs_mem_ntNames getElem?_listIndex mem_externalIndices)
end Kernel.RecognizeProof

-- FILE Whitefoot.SyntaxProof.RenderInverseLex
namespace Kernel.RenderInv
export Kernel (formTokens_cons spanWhile_le utf8Length_ascii asciiText_toList asciiText_length
  numericRun_cons bytesOf_length shaped_ne_nil)
end Kernel.RenderInv

-- FILE Whitefoot.SyntaxProof.RenderInverseTree
namespace Kernel.RenderInv
export Kernel (shapes_plus_inv shapes_seq_cons_inv shapes_seq_nil_inv)
end Kernel.RenderInv

-- FILE Whitefoot.SyntaxProof.RenderInverseLayout
namespace Kernel.RenderInv
export Kernel (bytesOf_append charsText_toList bytesOf_spaces)
end Kernel.RenderInv

-- FILE Whitefoot.SyntaxProof.RenderInverse
namespace Kernel.RenderInv
export Kernel (modeStepFree_tail)
end Kernel.RenderInv

namespace Kernel.RenderInv
theorem and_right_v0 {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true_iff.mp h).2
end Kernel.RenderInv

namespace Kernel.RenderInv
theorem and_left_v0 {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true_iff.mp h).1
end Kernel.RenderInv

-- FILE Whitefoot.SyntaxProof.Select
namespace Kernel.SelectProof
export Kernel (single_has cat_eps union_eps cat_two_getD laOverlap_self termIndex_lt endEnd_has)
export Kernel.TablesProof (getD_modify getD_ofFn getD_toArray ne_zero_of_testBit)
end Kernel.SelectProof

theorem Kernel.SelectProof.eof_lt : type_of% @Kernel.eofIndex_lt := @Kernel.eofIndex_lt

theorem Kernel.SelectProof.lhs_mem : type_of% @Kernel.lhs_mem_ntNames := @Kernel.lhs_mem_ntNames

theorem Kernel.SelectProof.term_mem : type_of% @Kernel.mem_grammarTerms := @Kernel.mem_grammarTerms

theorem Kernel.SelectProof.termsArray_getD_of :
    type_of% @Kernel.termsArray_getD := @Kernel.termsArray_getD

theorem Kernel.SelectProof.testBit_firsts : type_of% @Kernel.firsts_bit := @Kernel.firsts_bit

theorem Kernel.SelectProof.leaf_in_tokSats :
    type_of% @Kernel.tokSats_complete := @Kernel.tokSats_complete

namespace Kernel.SelectProof
theorem getD_set!_v0 {α : Type} (xs : Array α) (i b : Nat) (v d : α) :
    (xs.set! i v).getD b d = if i = b ∧ b < xs.size then v else xs.getD b d :=
  by intros; apply @Kernel.TablesProof.getD_set! <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getD_set!_v1 {α : Type} (xs : Array α) (i b : Nat) (v d : α) :
    (xs.set! i v).getD b d = if i = b ∧ b < xs.size then v else xs.getD b d :=
  by intros; apply Kernel.TablesProof.getD_set! <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem mem_of_listIndex_lt_v0 {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), listIndex x l < l.length → x ∈ l :=
  by intros; apply @Kernel.mem_of_listIndex_lt <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem mem_of_listIndex_lt_v1 {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), listIndex x l < l.length → x ∈ l :=
  by intros; apply Kernel.mem_of_listIndex_lt <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem listIndex_lt_v0 {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), x ∈ l → listIndex x l < l.length :=
  by intros; apply @Kernel.listIndex_lt <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem listIndex_lt_v1 {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), x ∈ l → listIndex x l < l.length :=
  by intros; apply Kernel.listIndex_lt <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getD_lt_v0 {α : Type} (xs : Array α) (i : Nat) (d : α) (h : i < xs.size) : xs.getD i d = xs[i] :=
  by intros; apply @Kernel.TablesProof.getD_of_lt <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getD_lt_v1 {α : Type} (xs : Array α) (i : Nat) (d : α) (h : i < xs.size) : xs.getD i d = xs[i] :=
  by intros; apply Kernel.TablesProof.getD_of_lt <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getD_ge_v0 {α : Type} (xs : Array α) (i : Nat) (d : α) (h : xs.size ≤ i) : xs.getD i d = d :=
  by intros; apply @Kernel.TablesProof.getD_of_ge <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getD_ge_v1 {α : Type} (xs : Array α) (i : Nat) (d : α) (h : xs.size ≤ i) : xs.getD i d = d :=
  by intros; apply Kernel.TablesProof.getD_of_ge <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getElem?_listIndex_v0 {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), x ∈ l → l[listIndex x l]? = some x :=
  by intros; apply @Kernel.getElem?_listIndex <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem getElem?_listIndex_v1 {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), x ∈ l → l[listIndex x l]? = some x :=
  by intros; apply Kernel.getElem?_listIndex <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem arms_getD_v0 {A : Nat} (hA : A < ntNames.length) :
    arms.getD A [] = (iRules.toList.filter (fun x => x.1 == A)).map (fun x => (x.2, select2 x.1 x.2)) :=
  by intros; apply @Kernel.arms_getD <;> assumption
end Kernel.SelectProof

namespace Kernel.SelectProof
theorem arms_getD_v1 {A : Nat} (hA : A < ntNames.length) :
    arms.getD A [] = (iRules.toList.filter (fun x => x.1 == A)).map (fun x => (x.2, select2 x.1 x.2)) :=
  by intros; apply Kernel.arms_getD <;> assumption
end Kernel.SelectProof

-- FILE Whitefoot.SyntaxProof.TablesModel
namespace Kernel.TablesProof
export Kernel (eofIndex_lt cat_eps arms_getD firsts_bit union_eps)
end Kernel.TablesProof

-- FILE Whitefoot.SyntaxProof.Tables
namespace Kernel.TablesProof
theorem mem_of_listIndex_lt_v0 (m : String) : ∀ names : List String,
    listIndex m names < names.length → m ∈ names :=
  by intros; apply Kernel.mem_of_listIndex_lt <;> assumption
end Kernel.TablesProof

-- FILE Whitefoot.SyntaxProof.DeliveryTrees
theorem Kernel.DeliveryProof.inv_plus : type_of% @Kernel.shapes_plus_inv := @Kernel.shapes_plus_inv

theorem Kernel.DeliveryProof.inv_seqNil :
    type_of% @Kernel.shapes_seq_nil_inv := @Kernel.shapes_seq_nil_inv

theorem Kernel.DeliveryProof.production_mem :
    type_of% @Kernel.production?_mem := @Kernel.production?_mem

theorem Kernel.DeliveryProof.inv_seqCons :
    type_of% @Kernel.shapes_seq_cons_inv := @Kernel.shapes_seq_cons_inv

-- FILE Whitefoot.StateProof.Basics
namespace Kernel.StateProof
export Kernel.Owned (setAt_reads)
end Kernel.StateProof

theorem Kernel.StateProof.get?_lt : type_of% @Kernel.rel_parts_get?_lt := @Kernel.rel_parts_get?_lt

namespace Kernel.StateProof
theorem mem_of_lookup_v0 {β : Type} {x : String} {b : β} :
    ∀ (l : List (String × β)), l.lookup x = some b → (x, b) ∈ l :=
  by intros; apply @Kernel.RelSubst.mem_of_lookup <;> assumption
end Kernel.StateProof

namespace Kernel.StateProof
theorem mem_of_lookup_v1 {β : Type} {x : String} {b : β} :
    ∀ (l : List (String × β)), l.lookup x = some b → (x, b) ∈ l :=
  by intros; apply Kernel.RelSubst.mem_of_lookup <;> assumption
end Kernel.StateProof

namespace Kernel.StateProof
theorem lookup_filter_ne_v0 {β : Type} (r x : String) (hx : x ≠ r) :
    ∀ (l : List (String × β)), (l.filter (·.1 != r)).lookup x = l.lookup x :=
  by intros; apply @Kernel.RelSubst.lookup_filter_ne <;> assumption
end Kernel.StateProof

namespace Kernel.StateProof
theorem lookup_filter_ne_v1 {β : Type} (r x : String) (hx : x ≠ r) :
    ∀ (l : List (String × β)), (l.filter (·.1 != r)).lookup x = l.lookup x :=
  by intros; apply Kernel.RelSubst.lookup_filter_ne <;> assumption
end Kernel.StateProof

namespace Kernel.StateProof
theorem mem_of_getElem?_v0 {α : Type} : ∀ (l : List α) (k : Nat) (a : α), l[k]? = some a → a ∈ l :=
  by intros; apply List.mem_of_getElem? <;> assumption
end Kernel.StateProof

-- FILE Whitefoot.StateProof.Growing
theorem Kernel.StateProof.Growing.wf_rootVer :
    type_of% @Kernel.StateProof.rootVer_isVer := @Kernel.StateProof.rootVer_isVer

-- FILE Whitefoot.StateProof.Selections
section
namespace Kernel.StateProof
open Growing
theorem observe_field {σ : StateSetting} (i : String → Option Int) (f : String) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (k : Nat) (w : Option Owned) (h : σ.field ty f = some (k, el)) :
    observePath σ i (.field f :: o) base ty w false =
      if w.isSome then observePath σ i o (base ++ [k]) el (w.bind fun x => x.at? [k]) false
      else [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl
end Kernel.StateProof
end

-- FILE Whitefoot.StateProof.Call
theorem Kernel.StateProof.value?_held :
    type_of% @Kernel.RelSubst.held_value := @Kernel.RelSubst.held_value

-- FILE Whitefoot.StateProof.CallReads
namespace Kernel.StateProof
export Kernel.StateProof.CallReads (callReadMapAgrees_of)
end Kernel.StateProof

-- FILE Whitefoot.StateProof.Edges
theorem Kernel.StateProof.covers_iff : type_of% @Kernel.ov_covers_iff := @Kernel.ov_covers_iff

theorem Kernel.StateProof.covers_self : type_of% @Kernel.ov_covers_refl := @Kernel.ov_covers_refl

theorem Kernel.StateProof.read_ne_entry :
    type_of% @Kernel.StateProof.Extend.versionReadName_ne_entry := @Kernel.StateProof.Extend.versionReadName_ne_entry

-- FILE Whitefoot.StateProof.Writes.Observations
namespace Kernel.StateProof.Writes
theorem words_eq_v0 {D D' : List ObservedPart} {m m' : ObservedPart} {R R' : List ObservedPart}
    (hD : ∀ x ∈ D, x.descriptor = true) (hD' : ∀ x ∈ D', x.descriptor = true) (hm : m.descriptor = false)
    (hm' : m'.descriptor = false) (h : D ++ m :: R = D' ++ m' :: R') : D = D' ∧ m = m' ∧ R = R' :=
  split_desc _ _ _ _ _ _ hD hD' hm hm' h
end Kernel.StateProof.Writes

-- FILE Whitefoot.StateProof.Extend.ValuesFor
namespace Kernel.StateProof.Extend
export Kernel (has_eq_of_node?)
end Kernel.StateProof.Extend

-- FILE Whitefoot.StateProof.Extend.Acts
theorem Kernel.StateProof.Extend.canon_of_free :
    type_of% @Kernel.StateProof.ValueActs.canon_unaliased := @Kernel.StateProof.ValueActs.canon_unaliased

-- FILE Whitefoot.StateProof.Entry
namespace Kernel.StateProof
export Kernel (lookup_of_unique)
end Kernel.StateProof

-- FILE Whitefoot.StateProof.Header.Observed
namespace Kernel.StateProof
theorem flatMap_eq_v0 {f g : Nat → List ObservedPart} : ∀ {l : List Nat}, (∀ k ∈ l, f k = g k) →
    l.flatMap f = l.flatMap g :=
  by intros; apply Kernel.StateProof.flatMap_same <;> assumption
end Kernel.StateProof

namespace Kernel.StateProof
theorem words_divide_v0 {D D' R R' : List ObservedPart} {m m' : ObservedPart} (hD : ∀ p ∈ D, p.descriptor = true)
    (hD' : ∀ p ∈ D', p.descriptor = true) (hm : m.descriptor = false) (hm' : m'.descriptor = false)
    (h : D ++ m :: R = D' ++ m' :: R') : D = D' ∧ m = m' ∧ R = R' :=
  split_desc _ _ _ _ _ _ hD hD' hm hm' h
end Kernel.StateProof

-- FILE Whitefoot.StateProof.Header
namespace Kernel.StateProof
theorem fact_of_sub_v0 {σ : StateSetting} {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {v : SValuation} {entry now : Store} {history : σ.History}
    (h : FactsHold σ st v entry now history) {fact : Fact} (hm : fact ∈ st.facts)
    (hc : v.holds fact.cond = true) :
    (fact.Selected (frameOf σ st' (evalAll σ v st') entry now history) →
      Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') entry now history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
      (contentIn (evalAll σ v st') x).isSome = true) :=
  by intros; apply @Kernel.StateProof.Growing.fact_grow <;> assumption
end Kernel.StateProof

namespace Kernel.StateProof
theorem fact_of_sub_v1 {σ : StateSetting} {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {v : SValuation} {entry now : Store} {history : σ.History}
    (h : FactsHold σ st v entry now history) {fact : Fact} (hm : fact ∈ st.facts)
    (hc : v.holds fact.cond = true) :
    (fact.Selected (frameOf σ st' (evalAll σ v st') entry now history) →
      Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') entry now history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st'.isVal x = true →
      (contentIn (evalAll σ v st') x).isSome = true) :=
  by intros; apply Kernel.StateProof.Growing.fact_grow <;> assumption
end Kernel.StateProof

-- FILE Whitefoot.StateProof.Bounds.Forms
theorem Kernel.StateProof.Bounds.nodup_map_on :
    type_of% @Kernel.ov_nodup_map_on := @Kernel.ov_nodup_map_on

-- FILE Whitefoot.StateProof.Bounds.Places
namespace Kernel.StateProof.Bounds
theorem filterMap_length_le_v0 {α β : Type} (g : α → Option β) : ∀ l : List α, (l.filterMap g).length ≤ l.length :=
  fun l => List.length_filterMap_le g l
end Kernel.StateProof.Bounds

-- FILE Whitefoot.StateProof.Bounds.Fold
theorem Kernel.StateProof.Bounds.nodup_erase :
    type_of% @Kernel.StateProof.nodup_erase := @Kernel.StateProof.nodup_erase

-- FILE Whitefoot.StateProof.Header.Summaries
section
namespace Kernel.StateProof.HeaderSummary
open Growing Extend
theorem lookup_agreed_v0 {β : Type} {x : String} {b : β} : ∀ {l : List (String × β)}, (x, b) ∈ l →
    (∀ y ∈ l, y.1 = x → y.2 = b) → l.lookup x = some b :=
  by intros; apply @Kernel.lookup_of_unique <;> assumption
end Kernel.StateProof.HeaderSummary
end

section
namespace Kernel.StateProof.HeaderSummary
open Growing Extend
theorem lookup_agreed_v1 {β : Type} {x : String} {b : β} : ∀ {l : List (String × β)}, (x, b) ∈ l →
    (∀ y ∈ l, y.1 = x → y.2 = b) → l.lookup x = some b :=
  by intros; apply Kernel.lookup_of_unique <;> assumption
end Kernel.StateProof.HeaderSummary
end

-- FILE Whitefoot.StateProof.Writes
theorem Kernel.StateProof.Writes.version_typed :
    type_of% @Kernel.StateProof.Extend.version_typed := @Kernel.StateProof.Extend.version_typed

-- FILE Whitefoot.StateProof.ReadMap.Steps
namespace Kernel.ReadMapProof
export Kernel.StateProof (split_desc)
end Kernel.ReadMapProof

-- FILE Whitefoot.StateProof.Frozen
namespace Kernel.StateProof.Frozen
export Kernel.StateProof (payload_form)
end Kernel.StateProof.Frozen

-- FILE Whitefoot.StateProof.FrozenValue
theorem Kernel.StateProof.Frozen.read_const :
    type_of% @Kernel.ReadMapProof.readAt_free := @Kernel.ReadMapProof.readAt_free

theorem Kernel.StateProof.Frozen.read_root :
    type_of% @Kernel.RelSubst.readAt_root := @Kernel.RelSubst.readAt_root

abbrev Kernel.StateProof.Frozen.posE := @Kernel.ReadMapProof.posOf

section
namespace Kernel.StateProof.Frozen
open ReadMapProof RelSubst
theorem posE_term_v0 {σ : StateSetting} {E : RelFrame σ.toRelSetting} (t : Term) : TermStep (posE E t) = true :=
  by intros; apply @Kernel.ReadMapProof.posOf_step <;> assumption
end Kernel.StateProof.Frozen
end

section
namespace Kernel.StateProof.Frozen
open ReadMapProof RelSubst
theorem posE_term_v1 {σ : StateSetting} {E : RelFrame σ.toRelSetting} (t : Term) : TermStep (posE E t) = true :=
  by intros; apply Kernel.ReadMapProof.posOf_step <;> assumption
end Kernel.StateProof.Frozen
end

-- FILE Whitefoot.StateProof.ReadKey
namespace Kernel.StateProof.ReadKey
export Kernel.StateProof.Extend (versionReadName_ne_entry)
end Kernel.StateProof.ReadKey

-- FILE Whitefoot.StateProof.Join
theorem Kernel.StateProof.JoinCovered.filter_some_holds :
    type_of% @Kernel.StateProof.filter_some_prop := @Kernel.StateProof.filter_some_prop

-- FILE Whitefoot.StateProof.JoinParts
section
namespace Kernel.StateProof.Parts
open Bounds Extend
theorem frame_nodes_v0 {σ : StateSetting} {S T : State σ} (h : S.nodes = T.nodes) (v : SValuation) (entry now : Store)
    (history : σ.History) :
    frameOf σ S (evalAll σ v S) entry now history = frameOf σ T (evalAll σ v T) entry now history :=
  by intros; apply @Kernel.StateProof.frameOf_of_nodes <;> assumption
end Kernel.StateProof.Parts
end

section
namespace Kernel.StateProof.Parts
open Bounds Extend
theorem frame_nodes_v1 {σ : StateSetting} {S T : State σ} (h : S.nodes = T.nodes) (v : SValuation) (entry now : Store)
    (history : σ.History) :
    frameOf σ S (evalAll σ v S) entry now history = frameOf σ T (evalAll σ v T) entry now history :=
  by intros; apply Kernel.StateProof.frameOf_of_nodes <;> assumption
end Kernel.StateProof.Parts
end

-- FILE Whitefoot.StateProof.Header.Invariants
theorem Kernel.StateProof.HeaderInvariants.root_typed :
    type_of% @Kernel.StateProof.Extend.version_typed := @Kernel.StateProof.Extend.version_typed

-- FILE Whitefoot.StateProof.Header.Windows
section
namespace Kernel.StateProof.WindowChanges
open WinFacts
theorem set?_length_v0 {ps ps' : Parts} {i : Nat} {x : Option Owned} (h : ps.set? i x = some ps') :
    ps.length = ps'.length :=
  by intros; apply @Kernel.StateProof.parts_set_length <;> assumption
end Kernel.StateProof.WindowChanges
end

section
namespace Kernel.StateProof.WindowChanges
open WinFacts
theorem set?_length_v1 {ps ps' : Parts} {i : Nat} {x : Option Owned} (h : ps.set? i x = some ps') :
    ps.length = ps'.length :=
  by intros; apply Kernel.StateProof.parts_set_length <;> assumption
end Kernel.StateProof.WindowChanges
end

-- FILE Whitefoot.StateProof.CallWrites.Observed
theorem Kernel.StateProof.CallWrites.flat_congr :
    type_of% @Kernel.StateProof.flatMap_same := @Kernel.StateProof.flatMap_same

-- FILE Whitefoot.OwnProofs.Joins
theorem Kernel.Joins.filter_eq :
    type_of% @Kernel.WinFacts.filterMap_congr_mem := @Kernel.WinFacts.filterMap_congr_mem

-- FILE Whitefoot.OwnProofs.RowNext
namespace Kernel
export Kernel.Machine (strand?_id)
end Kernel

-- FILE Whitefoot.OwnProofs.RowCreate
theorem Kernel.Creation.argument_name :
    type_of% @Kernel.SelfTransfer.TransferRow.arg_name := @Kernel.SelfTransfer.TransferRow.arg_name

section
namespace Kernel.Creation
open Joins
theorem last_event_v0 {Ty : Type} [DecidableEq Ty] {evs : List (Ev Ty)} {e : Ev Ty} (he : evs.getLast? = some e) : evs = evs.dropLast ++ [e] :=
  StructuralRow.split_last he
end Kernel.Creation
end

-- FILE Whitefoot.OwnProofs.SuffixOverlap
namespace Kernel
theorem ov_none_v0 {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty)) :
    ss.foldl (ovStep tc val st) none = none :=
  ovStep_foldl_none ss
end Kernel

namespace Kernel
theorem ov_none_v1 {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty)) :
    ss.foldl (ovStep tc val st) none = none :=
  ovStep_foldl_none
end Kernel

namespace Kernel
theorem ov_formation_none_v0 {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty)) :
    ss.foldl (fun o a => o.bind fun z => formationStep tc val st z a) (none : Option Sel) = none :=
  foldl_bind_none _ ss
end Kernel

-- FILE Whitefoot.CarriedNames
namespace Kernel.Carry
theorem contains_iff_v0 {A : List String} {x : String} : A.contains x = true ↔ x ∈ A :=
  List.contains_iff_mem
end Kernel.Carry

-- FILE Whitefoot.CarriedProofs
namespace Kernel.Carry
theorem mem_of_getElem?_v0 {α : Type} : ∀ (l : List α) (k : Nat) (a : α), l[k]? = some a → a ∈ l :=
  by intros; apply List.mem_of_getElem? <;> assumption
end Kernel.Carry

-- FILE Whitefoot.CertProofs
namespace Kernel
theorem cert_contains_iff_v0 {B : List String} {x : String} : B.contains x = true ↔ x ∈ B :=
  List.contains_iff_mem
end Kernel

-- FILE Whitefoot.OwnProofs.RowKept
namespace Kernel.RowKept
export Kernel.Parts (length_set)
end Kernel.RowKept

namespace Kernel.RowKept
theorem fold_none_v0 {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation) (st : Store) (xs : List (StepR Ty)) :
    xs.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) none = none :=
  foldl_bind_none _ xs
end Kernel.RowKept

-- FILE Whitefoot.OwnProofs.CallFill
theorem Kernel.CallFill.below : type_of% @Kernel.ov_get_path := @Kernel.ov_get_path

theorem Kernel.CallFill.descend :
    type_of% @Kernel.RowEdit.addressTy_below := @Kernel.RowEdit.addressTy_below

-- FILE Whitefoot.OwnProofs.RowEditAccess
namespace Kernel.RowEditAccess
theorem invalidate_survives_v0 {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty)
    (e : InvEv (Loc Ty) String) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.invalidate c e why).holders) :
    h ∈ a.holders ∧ ∀ l ∈ h.targets, invalidates (staticRel c) e l = false :=
  by intros; apply @Kernel.Joins.mem_invalidate <;> assumption
end Kernel.RowEditAccess

namespace Kernel.RowEditAccess
theorem invalidate_survives_v1 {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty)
    (e : InvEv (Loc Ty) String) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.invalidate c e why).holders) :
    h ∈ a.holders ∧ ∀ l ∈ h.targets, invalidates (staticRel c) e l = false :=
  by intros; apply Kernel.Joins.mem_invalidate <;> assumption
end Kernel.RowEditAccess

-- FILE Whitefoot.OwnProofs.LiveTargets
namespace Kernel.LiveTargets
export Kernel.Joins (mem_invalidate)
end Kernel.LiveTargets

-- FILE Whitefoot.OwnProofs.ConstantsKept
theorem Kernel.ConstantsKept.mem_setStrand :
    type_of% @Kernel.StepWalk.setStrand_mem := @Kernel.StepWalk.setStrand_mem

-- FILE Whitefoot.OwnProofs.RowBinding
namespace Kernel.RowBinding
theorem resolution_reads_v0 {kw : KeyWidths} {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    {access : SAccess Ty} (h : access ∈ resolveAccesses kw c a p) : access.kind = .read :=
  by intros; apply @Kernel.resolveAccesses_read <;> assumption
end Kernel.RowBinding

namespace Kernel.RowBinding
theorem resolution_reads_v1 {kw : KeyWidths} {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    {access : SAccess Ty} (h : access ∈ resolveAccesses kw c a p) : access.kind = .read :=
  by intros; apply Kernel.resolveAccesses_read <;> assumption
end Kernel.RowBinding

-- FILE Whitefoot.OwnProofs.RowOwners
namespace Kernel.RowOwners
export Kernel.Joins (sub_bind)
end Kernel.RowOwners

theorem Kernel.RowOwners.live_write : type_of% @Kernel.writeEffect_live := @Kernel.writeEffect_live

-- FILE Whitefoot.OwnProofs.RowEditFacts
theorem Kernel.RowEditEvents.node_at : type_of% @Kernel.RowRun.nodeAtRow := @Kernel.RowRun.nodeAtRow

-- FILE Whitefoot.OwnProofs.RowEditEvents
namespace Kernel.RowEditEvents
export Kernel (AllRead allRead_resolveAccesses)
end Kernel.RowEditEvents

theorem Kernel.RowEditEvents.isOwn_decl :
    type_of% @Kernel.RowOwners.own_decl := @Kernel.RowOwners.own_decl

theorem Kernel.RowEditEvents.AllRead.single :
    type_of% @Kernel.AllRead.single := @Kernel.AllRead.single

theorem Kernel.RowEditEvents.machine_tempName :
    type_of% @Kernel.machineName_tempName := @Kernel.machineName_tempName

theorem Kernel.RowEditEvents.AllRead.nil : type_of% @Kernel.AllRead.nil := @Kernel.AllRead.nil

theorem Kernel.RowEditEvents.AllRead.append :
    type_of% @Kernel.AllRead.append := @Kernel.AllRead.append

-- FILE Whitefoot.OwnProofs.RowPrefixWindows
theorem Kernel.RowAccess.traceAccess :
    type_of% @Kernel.RowAccess.access_get := @Kernel.RowAccess.access_get

-- FILE Whitefoot.OwnProofs.RowEditShares
theorem Kernel.RowEditAccess.loc_root_known :
    type_of% @Kernel.RowKept.root_known := @Kernel.RowKept.root_known

-- FILE Whitefoot.OwnProofs.StackOrder
namespace Kernel.StackOrder
export Kernel.ReleaseOwners (begin_store)
end Kernel.StackOrder

-- FILE Whitefoot.OwnProofs.RowLastBinding
theorem Kernel.RowLastBinding.below_below :
    type_of% @Kernel.RowEdit.below_below := @Kernel.RowEdit.below_below

namespace Kernel.RowLastBinding
theorem get?_setRoot_other_v0 (s : Store) (r : Root) (v : Option Held) {q : Place} (ne : q.root ≠ r) :
    (s.setRoot r v).get? q = s.get? q :=
  by intros; apply @Kernel.Store.get?_setRoot_other <;> assumption
end Kernel.RowLastBinding

namespace Kernel.RowLastBinding
theorem get?_setRoot_other_v1 (s : Store) (r : Root) (v : Option Held) {q : Place} (ne : q.root ≠ r) :
    (s.setRoot r v).get? q = s.get? q :=
  by intros; apply Kernel.Store.get?_setRoot_other <;> assumption
end Kernel.RowLastBinding

-- FILE Whitefoot.OwnProofs.WalkOrder
namespace Kernel.WalkOrder
export Kernel.Machine (emit_walks)
end Kernel.WalkOrder

-- FILE Whitefoot.OwnProofs.RowShares
namespace Kernel.RowShares
export Kernel.RowRun (accesses_event)
export Kernel.RowPop (witness_of_shared)
end Kernel.RowShares

theorem Kernel.RowShares.shared_of_witnesses :
    type_of% @Kernel.RowLastBinding.targetsShared_of_witnesses := @Kernel.RowLastBinding.targetsShared_of_witnesses

theorem Kernel.RowShares.stuck_fold :
    type_of% @Kernel.ovStep_foldl_none := @Kernel.ovStep_foldl_none

theorem Kernel.RowShares.held_valid : type_of% @Kernel.access_valid := @Kernel.access_valid

namespace Kernel.RowShares
theorem clean_at_v0 {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post) :
    (evStep d.context (d.captures pre).input e).2 = [] :=
  RowBinding.event_clean events
end Kernel.RowShares

namespace Kernel.RowShares
theorem binder_user {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowRun C P Ty} {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) : machineName n = false := by
  obtain ⟨h, member, named⟩ := (begin_holder d.context d.input n p guard).2
  have out : d.output = (evStep d.context d.input (.atomicBegin n p guard)).1 := by
    rw [d.output_after, only]
    rfl
  rw [← out] at member
  rw [← named]
  exact d.output_user member
end Kernel.RowShares

namespace Kernel.RowShares
theorem binding_selects_v0 {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {now : Store} {act : ActId}
    {G : TargetMap} (y : String) :
    (bindingLoc (Ty := Ty) y).selectsUnder tc val now act G (.one (Place.binding act y)) :=
  by intros; apply @Kernel.RowEditClass.bindingLoc_selects <;> assumption
end Kernel.RowShares

namespace Kernel.RowShares
theorem binding_selects_v1 {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {now : Store} {act : ActId}
    {G : TargetMap} (y : String) :
    (bindingLoc (Ty := Ty) y).selectsUnder tc val now act G (.one (Place.binding act y)) :=
  by intros; apply Kernel.RowEditClass.bindingLoc_selects <;> assumption
end Kernel.RowShares

namespace Kernel.RowShares
theorem tests_of_read_v0 {Ty : Type} [DecidableEq Ty] {a : Access} (read : a.kind = .read) (strand origin : StrandId)
    (w : RowSelection Ty) : keepsPathTests strand origin a w = true :=
  by intros; apply @Kernel.RowEditAccess.keeps_read <;> assumption
end Kernel.RowShares

namespace Kernel.RowShares
theorem tests_of_read_v1 {Ty : Type} [DecidableEq Ty] {a : Access} (read : a.kind = .read) (strand origin : StrandId)
    (w : RowSelection Ty) : keepsPathTests strand origin a w = true :=
  by intros; apply Kernel.RowEditAccess.keeps_read <;> assumption
end Kernel.RowShares

-- FILE Whitefoot.OwnProofs.HandleCount
theorem Kernel.HandleCount.no_handles :
    type_of% @Kernel.Owned.handles_nil_of_releaseWork := @Kernel.Owned.handles_nil_of_releaseWork

-- FILE Whitefoot.OwnProofs.RowTailSelections
namespace Kernel.RowTail
export Kernel.RowPrefixReferencesProof (ref_arg)
export Kernel (bindingLoc_place)
end Kernel.RowTail

theorem Kernel.RowTail.fresh_noDeref :
    type_of% @Kernel.RowBinding.fresh_suffix := @Kernel.RowBinding.fresh_suffix

theorem Kernel.RowTail.findSome_congr :
    type_of% @Kernel.StateProof.listFindSome?_congr := @Kernel.StateProof.listFindSome?_congr

theorem Kernel.RowTail.get_congr :
    type_of% @Kernel.FrameStep.get?_of_root := @Kernel.FrameStep.get?_of_root

theorem Kernel.RowTail.find_congr :
    type_of% @Kernel.StateProof.listFind?_congr := @Kernel.StateProof.listFind?_congr

theorem Kernel.RowTail.selects_sel :
    type_of% @Kernel.Held.sel?_of_selects := @Kernel.Held.sel?_of_selects

theorem Kernel.RowTail.tail_stop :
    type_of% @Kernel.RowRun.accesses_event := @Kernel.RowRun.accesses_event

namespace Kernel
theorem RowContext.noPreparedRefs_of_noTail_v0 {C P Ty : Type} [Code C P] [DecidableEq Ty]
    (d : RowContext C P Ty) (none : d.node.evs.any Ev.isTailCall = false) :
    noPreparedRefs d.store d.f.act = true :=
  d.toRowRun.noPreparedRefs_of_noTail none
end Kernel

namespace Kernel.RowTail
theorem foldl_none_v0 {Ty : Type} [DecidableEq Ty] (step : Sel → StepR Ty → Option Sel) (steps : List (StepR Ty)) :
    steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step sel a) none = none :=
  foldl_bind_none step steps
end Kernel.RowTail

-- FILE Whitefoot.OwnProofs.HoldingChanges
theorem Kernel.HoldingChanges.strand_id :
    type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

theorem Kernel.HoldingChanges.strandAt_append_left :
    type_of% @Kernel.Strands.strandAt_append_some := @Kernel.Strands.strandAt_append_some

-- FILE Whitefoot.OwnProofs.StateLanding
namespace Kernel.StateLanding
export Kernel (edges_of_formed access_valid closed_of_formed)
export Kernel.ReleaseOwners (last_split)
export Kernel.RowTail (call_typed)
export Kernel.RowRun (binder_user)
end Kernel.StateLanding

abbrev Kernel.StateLanding.into := @Kernel.Body.labelInto

theorem Kernel.StateLanding.no_prepared :
    type_of% @Kernel.RowRun.noPreparedRefs_of_noTail := @Kernel.RowRun.noPreparedRefs_of_noTail

theorem Kernel.StateLanding.preds_lt : type_of% @Kernel.Joins.earlier := @Kernel.Joins.earlier

section
namespace Kernel.StateLanding
open ExitFacts
theorem clean_at_v0 {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) : (evStep d.context (d.captures pre).input e).2 = [] :=
  by intros; apply @Kernel.RowBinding.event_clean <;> assumption
end Kernel.StateLanding
end

section
namespace Kernel.StateLanding
open ExitFacts
theorem clean_at_v1 {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) : (evStep d.context (d.captures pre).input e).2 = [] :=
  by intros; apply Kernel.RowBinding.event_clean <;> assumption
end Kernel.StateLanding
end

section
namespace Kernel.StateLanding
open ExitFacts
theorem tail_at_v0 {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) : ∀ (evs : List (Ev Ty)) (s : AState Ty) {st : AState Ty} {args : List (Arg Ty)},
    tailCallArgs c s evs = some (st, args) →
      ∃ pre f ws dst post, evs = pre ++ Ev.call f args ws dst true :: post ∧
        st = pre.foldl (fun s e => (evStep c s e).1) s :=
  by intros; apply @Kernel.RowPrefixReferencesProof.first_tail <;> assumption
end Kernel.StateLanding
end

section
namespace Kernel.StateLanding
open ExitFacts
theorem tail_at_v1 {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) : ∀ (evs : List (Ev Ty)) (s : AState Ty) {st : AState Ty} {args : List (Arg Ty)},
    tailCallArgs c s evs = some (st, args) →
      ∃ pre f ws dst post, evs = pre ++ Ev.call f args ws dst true :: post ∧
        st = pre.foldl (fun s e => (evStep c s e).1) s :=
  by intros; apply Kernel.RowPrefixReferencesProof.first_tail <;> assumption
end Kernel.StateLanding
end

-- FILE Whitefoot.OwnProofs.RowEntriesTyped
theorem Kernel.EntriesTyped.occupied :
    type_of% @Kernel.FirstEvent.owned_fit := @Kernel.FirstEvent.owned_fit

theorem Kernel.EntriesTyped.find_arg :
    type_of% @Kernel.SelfTransfer.Handoff.arg_index := @Kernel.SelfTransfer.Handoff.arg_index

-- FILE Whitefoot.OwnProofs.RowHeldFit
theorem Kernel.RowHeldFit.covers_snoc : type_of% @Kernel.cover_one := @Kernel.cover_one

theorem Kernel.RowHeldFit.prefix_snoc :
    type_of% @Kernel.Lineage.lastChild := @Kernel.Lineage.lastChild

theorem Kernel.RowHeldFit.addressTy_below :
    type_of% @Kernel.RowEdit.addressTy_below := @Kernel.RowEdit.addressTy_below

theorem Kernel.RowHeldFit.size_get : type_of% @Kernel.Parts.size_get := @Kernel.Parts.size_get

-- FILE Whitefoot.StateProof.Header.Places
theorem Kernel.StateProof.HeaderPlaces.bind_at_append :
    type_of% @Kernel.StateProof.CallWrites.at_append := @Kernel.StateProof.CallWrites.at_append

-- FILE Whitefoot.StateProof.CallWrites.Fold
theorem Kernel.StateProof.CallWrites.any_some : type_of% @Kernel.any_witness := @Kernel.any_witness

-- FILE Whitefoot.StateProof.CallWrites
theorem Kernel.StateProof.CallWrites.lookup_some :
    type_of% @Kernel.StateProof.Bounds.lookup_key := @Kernel.StateProof.Bounds.lookup_key

-- FILE Whitefoot.StateProof.ExitView
theorem Kernel.ExitProof.has_of_node? : type_of% @Kernel.has_eq_of_node? := @Kernel.has_eq_of_node?

theorem Kernel.ExitProof.roots_isVer :
    type_of% @Kernel.StateProof.rootVer_isVer := @Kernel.StateProof.rootVer_isVer

-- FILE Whitefoot.CarriedLimitSearch
section
namespace Kernel.CarryLimit
open Carry
theorem filter_congr_mem_v0 {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.filter p = l.filter q :=
  by intros; apply List.filter_congr <;> assumption
end Kernel.CarryLimit
end

-- FILE Whitefoot.ReadyArrivalsProof
namespace Kernel.ReadyArrivalsProof
export Kernel (running_of_stepAt)
end Kernel.ReadyArrivalsProof

namespace Kernel.ReadyArrivalsProof
theorem setStrand_found_v0 {P : Type} {m : Machine P} {X y : Strand P} {t : StrandId}
    (h : (m.setStrand X).strand? t = some y) (ht : X.id = t) : y = X :=
  by intros; apply @Kernel.strand?_setStrand_found <;> assumption
end Kernel.ReadyArrivalsProof

namespace Kernel.ReadyArrivalsProof
theorem setStrand_found_v1 {P : Type} {m : Machine P} {X y : Strand P} {t : StrandId}
    (h : (m.setStrand X).strand? t = some y) (ht : X.id = t) : y = X :=
  by intros; apply Kernel.strand?_setStrand_found <;> assumption
end Kernel.ReadyArrivalsProof

namespace Kernel.ReadyArrivalsProof
theorem running_of_step_v0 {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {t : StrandId}
    (step : stepBy c env m t = some m') : m.ended = none :=
  OwnStep.running_of_stepAt (src := .strand t) step
end Kernel.ReadyArrivalsProof

namespace Kernel.ReadyArrivalsProof
theorem running_of_step_v1 {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {t : StrandId}
    (step : stepBy c env m t = some m') : m.ended = none :=
  running_of_stepAt (src := .strand t) step
end Kernel.ReadyArrivalsProof

-- FILE Whitefoot.CleanupTransfers
theorem Kernel.reaches_append : type_of% @Kernel.Reaches.append := @Kernel.Reaches.append

-- FILE Whitefoot.ConcurrencyProof.MemberPlaceFrame
namespace Kernel.PlaceFrame
export Kernel.SelfTransfer.TransferRow (trace_note)
export Kernel.Store (put_acts)
end Kernel.PlaceFrame

theorem Kernel.PlaceFrame.counts_ne :
    type_of% @Kernel.StepWalk.counts_setCounts_other := @Kernel.StepWalk.counts_setCounts_other

theorem Kernel.PlaceFrame.width : type_of% @Kernel.Parts.length_set := @Kernel.Parts.length_set

theorem Kernel.PlaceFrame.snoc_inj : type_of% @Kernel.Lineage.sameEdge := @Kernel.Lineage.sameEdge

theorem Kernel.PlaceFrame.counts_eq :
    type_of% @Kernel.StepWalk.counts_setCounts := @Kernel.StepWalk.counts_setCounts

theorem Kernel.PlaceFrame.write_mem :
    type_of% @Kernel.FrameStep.access_mem_ofWrite := @Kernel.FrameStep.access_mem_ofWrite

theorem Kernel.PlaceFrame.bind_acts : type_of% @Kernel.bindArgs_acts := @Kernel.bindArgs_acts

theorem Kernel.PlaceFrame.at?_append : type_of% @Kernel.ov_at?_append := @Kernel.ov_at?_append

-- FILE Whitefoot.ConcurrencyProof.StorePut
theorem Kernel.StorePut.agrees_trans : type_of% @Kernel.PlaceFrame.chain := @Kernel.PlaceFrame.chain

theorem Kernel.StorePut.below :
    type_of% @Kernel.PlaceFrame.get?_below := @Kernel.PlaceFrame.get?_below

-- FILE Whitefoot.OwnProofs.StrandLocal
namespace Kernel.StrandLocal
export Kernel (any_eq_false_of)
end Kernel.StrandLocal

theorem Kernel.StrandLocal.mem_of_root? :
    type_of% @Kernel.mem_roots_of_root? := @Kernel.mem_roots_of_root?

-- FILE Whitefoot.ConcurrencyProof.FrameReads
namespace Kernel.FrameReads
export Kernel.Access (defined_exists)
end Kernel.FrameReads

theorem Kernel.FrameReads.keyedRead_shape :
    type_of% @Kernel.StorePut.keyedRead_of_shape := @Kernel.StorePut.keyedRead_of_shape

-- FILE Whitefoot.ConcurrencyProof.MemberLineage.Invariant
namespace Kernel.Lineage
export Kernel.Reaches (append)
end Kernel.Lineage

theorem Kernel.Lineage.reachRedirect :
    type_of% @Kernel.Strand.reach_redirect := @Kernel.Strand.reach_redirect

-- FILE Whitefoot.ConcurrencyProof.JoinWrites
theorem Kernel.JoinWrites.setMem :
    type_of% @Kernel.StepWalk.setStrand_mem := @Kernel.StepWalk.setStrand_mem

theorem Kernel.JoinWrites.resultsNone :
    type_of% @Kernel.joinResults_none := @Kernel.joinResults_none

-- FILE Whitefoot.ConcurrencyProof.ReplaySteps
theorem Kernel.ReplaySteps.rowMachine_store :
    type_of% @Kernel.Machine.afterRow_store := @Kernel.Machine.afterRow_store

theorem Kernel.ReplaySteps.rowMachine_strands :
    type_of% @Kernel.Machine.afterRow_strands := @Kernel.Machine.afterRow_strands

theorem Kernel.ReplaySteps.rowMachine_counts :
    type_of% @Kernel.Machine.afterRow_counts := @Kernel.Machine.afterRow_counts

theorem Kernel.ReplaySteps.foundId :
    type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

abbrev Kernel.ReplaySteps.rowMachine := @Kernel.Machine.afterRow

theorem Kernel.ReplaySteps.commit_strand : type_of% @Kernel.commit_strand? := @Kernel.commit_strand?

theorem Kernel.ReplaySteps.emitOrigins :
    type_of% @Kernel.Machine.emit_origins := @Kernel.Machine.emit_origins

-- FILE Whitefoot.ConcurrencyProof.HeldLive
namespace Kernel.HeldLive
export Kernel.StepWalk (goto_holding)
end Kernel.HeldLive

-- FILE Whitefoot.ConcurrencyProof.MemberOrdinaryMachine
theorem Kernel.Ordinary.openBefore :
    type_of% @Kernel.Lineage.openOfReaches := @Kernel.Lineage.openOfReaches

theorem Kernel.Ordinary.appendPath : type_of% @Kernel.Reaches.append := @Kernel.Reaches.append

-- FILE Whitefoot.ConcurrencyProof.MemberOrdinaryPath
namespace Kernel.Ordinary
export Kernel.Lineage (Active)
end Kernel.Ordinary

theorem Kernel.Ordinary.prefixChild :
    type_of% @Kernel.Lineage.lastChild := @Kernel.Lineage.lastChild

theorem Kernel.Ordinary.idOf : type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

theorem Kernel.Ordinary.prefixSelf : type_of% @Kernel.Lineage.self := @Kernel.Lineage.self

abbrev Kernel.Ordinary.Known := @Kernel.Lineage.Reserved

-- FILE Whitefoot.ConcurrencyProof.MemberOrdinaryStep
theorem Kernel.Ordinary.setCountsAt :
    type_of% @Kernel.Lineage.countsSet := @Kernel.Lineage.countsSet

theorem Kernel.Ordinary.Known.later :
    type_of% @Kernel.FrameStep.reservedGrow := @Kernel.FrameStep.reservedGrow

-- FILE Whitefoot.ConcurrencyProof.MemberOrdinaryLaunch
theorem Kernel.Ordinary.lastEdge : type_of% @Kernel.Lineage.sameEdge := @Kernel.Lineage.sameEdge

theorem Kernel.Ordinary.Known.child :
    type_of% @Kernel.Ordinary.reservedChild := @Kernel.Ordinary.reservedChild

theorem Kernel.Ordinary.Known.fresh :
    type_of% @Kernel.Ordinary.notReserved := @Kernel.Ordinary.notReserved

-- FILE Whitefoot.ConcurrencyProof.MemberOrdinaryModes
namespace Kernel.Ordinary
export Kernel.Lineage (ownedPairs)
end Kernel.Ordinary

theorem Kernel.Ordinary.reachedCopies :
    type_of% @Kernel.Strand.reach_redirect := @Kernel.Strand.reach_redirect

-- FILE Whitefoot.ConcurrencyProof.MemberOrdinaryControl
theorem Kernel.Ordinary.RowStart.emitKeepsEnded :
    type_of% @Kernel.Machine.emit_ended := @Kernel.Machine.emit_ended

theorem Kernel.Ordinary.RowStart.setCountsEnded :
    type_of% @Kernel.Machine.setCounts_ended := @Kernel.Machine.setCounts_ended

theorem Kernel.Ordinary.RowStart.firstOwned :
    type_of% @Kernel.Lineage.firstOwned := @Kernel.Lineage.firstOwned

theorem Kernel.Ordinary.RowStart.firstOwnedIf :
    type_of% @Kernel.Lineage.firstOwnedIf := @Kernel.Lineage.firstOwnedIf

-- FILE Whitefoot.ConcurrencyProof.MemberObjectPlaces
theorem Kernel.ObjectPlaces.newEvents :
    type_of% @Kernel.stepEvents_append := @Kernel.stepEvents_append

theorem Kernel.ObjectPlaces.appendPath : type_of% @Kernel.Reaches.append := @Kernel.Reaches.append

-- FILE Whitefoot.ConcurrencyProof.JoinAvailable
theorem Kernel.JoinProtection.overlapsOfCommon :
    type_of% @Kernel.overlaps_of_covers := @Kernel.overlaps_of_covers

-- FILE Whitefoot.ConcurrencyProof.ReplaySides
namespace Kernel.ReplaySides
export Kernel.ReplaySteps (loosen)
export Kernel.Launch (inOrderTrace)
end Kernel.ReplaySides

-- FILE Whitefoot.ConcurrencyProof.ChildEventsFine
namespace Kernel.ChildEvents
export Kernel.RowEvent (accesses_append)
end Kernel.ChildEvents

-- FILE Whitefoot.ConcurrencyProof.ChildQueue
namespace Kernel.ChildEvents
export Kernel.PlaceFrame (emit_trace)
end Kernel.ChildEvents

theorem Kernel.ChildEvents.strand?_emit :
    type_of% @Kernel.Machine.emit_strand? := @Kernel.Machine.emit_strand?

theorem Kernel.ChildEvents.strand?_setStrand :
    type_of% @Kernel.strand?_setStrand_found := @Kernel.strand?_setStrand_found

section
namespace Kernel.ChildEvents
open ReplaySides
theorem afterRow_strand?_v0 {P : Type} (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).strand? = m.strand? :=
  funext fun _ => m.afterRow_strand? s store evs _
end Kernel.ChildEvents
end

section
namespace Kernel.ChildEvents
open ReplaySides
theorem afterRow_strand?_v1 {P : Type} (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).strand? = m.strand? :=
  funext fun x => m.afterRow_strand? s store evs x
end Kernel.ChildEvents
end

-- FILE Whitefoot.ConcurrencyProof.ChildObjectEvents
theorem Kernel.ChildEvents.clean_life :
    type_of% @Kernel.OtherStep.Life.clean := @Kernel.OtherStep.Life.clean

-- FILE Whitefoot.ConcurrencyProof.ReplayChildWrites
namespace Kernel.ChildWrites
export Kernel (commit_strand?)
export Kernel.ObjectPlaces (accesses_ofWrite)
end Kernel.ChildWrites

theorem Kernel.ChildWrites.releaseAt_congr :
    type_of% @Kernel.objectReleaseAt_congr := @Kernel.objectReleaseAt_congr

theorem Kernel.ChildWrites.strand?_of : type_of% @Kernel.strand?_congr := @Kernel.strand?_congr

-- FILE Whitefoot.ConcurrencyProof.JoinChildLocal
namespace Kernel.ChildLocal
export Kernel.Machine (emit_members)
end Kernel.ChildLocal

section
namespace Kernel.ChildLocal
open Ordinary
theorem snoc {C P : Type} [Code C P] {c : C} {env : Env} {y : StrandId} {start u n : Machine P}
    (prior : StepsAlone c env y (fun _ => True) start u)
    (step : stepBy c env u y = some n) : StepsAlone c env y (fun _ => True) start n := by
  induction prior with
  | refl => exact .step _ _ _ trivial step (.refl _)
  | step _ _ _ inside first _ ih => exact .step _ _ _ inside first (ih step)
end Kernel.ChildLocal
end

-- FILE Whitefoot.ConcurrencyProof.JoinChildWalk
theorem Kernel.ChildWalk.held_admitted :
    type_of% @Kernel.ObjectPlaces.admittedState := @Kernel.ObjectPlaces.admittedState

-- FILE Whitefoot.ConcurrencyProof.FrameSample
namespace Kernel.FrameSample
export Kernel.Machine (afterRow emit_members afterRow_strands afterRow_counts)
export Kernel.ChildWrites (originOf_top)
export Kernel.FrameReads (access_kind)
end Kernel.FrameSample

theorem Kernel.FrameSample.claims_trace :
    type_of% @Kernel.SelfTransfer.TransferRow.trace_note := @Kernel.SelfTransfer.TransferRow.trace_note

theorem Kernel.FrameSample.afterRow_strand :
    type_of% @Kernel.Machine.afterRow_strand? := @Kernel.Machine.afterRow_strand?

section
namespace Kernel.FrameSample
open FrameStep FrameReads StorePut
theorem bindArgs_same_v0 {t u : Store} (act : ActId) (args : List (String × Held)) {r : Root}
    (h : t.root? r = u.root? r) : (bindArgs t act args).root? r = (bindArgs u act args).root? r :=
  by intros; apply @Kernel.ReplaySides.bindArgs_root <;> assumption
end Kernel.FrameSample
end

section
namespace Kernel.FrameSample
open FrameStep FrameReads StorePut
theorem bindArgs_same_v1 {t u : Store} (act : ActId) (args : List (String × Held)) {r : Root}
    (h : t.root? r = u.root? r) : (bindArgs t act args).root? r = (bindArgs u act args).root? r :=
  by intros; apply Kernel.ReplaySides.bindArgs_root <;> assumption
end Kernel.FrameSample
end

-- FILE Whitefoot.ConcurrencyProof.ReplayEffects
namespace Kernel.ReplayEffects
export Kernel.Machine (setCounts_store setStrand_store setStrand_counts)
export Kernel.ReplaySteps (emit_objects)
end Kernel.ReplayEffects

-- FILE Whitefoot.ConcurrencyProof.StepCounts
namespace Kernel.StepCounts
export Kernel (stepEvents_append)
end Kernel.StepCounts

-- FILE Whitefoot.ConcurrencyProof.FrameRows
namespace Kernel.FrameRows
export Kernel.Machine (afterRow_store)
end Kernel.FrameRows

-- FILE Whitefoot.ConcurrencyProof.ReplayEdits
namespace Kernel.ReplayEdits
export Kernel.FrameStep (get?_of_root)
end Kernel.ReplayEdits

namespace Kernel.ReplayEdits
theorem agrees_of_root_v0 {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : PlaceAgrees s t p :=
  by intros; apply @Kernel.PlaceFrame.by_root <;> assumption
end Kernel.ReplayEdits

namespace Kernel.ReplayEdits
theorem agrees_of_root_v1 {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : PlaceAgrees s t p :=
  by intros; apply Kernel.PlaceFrame.by_root <;> assumption
end Kernel.ReplayEdits

-- FILE Whitefoot.ConcurrencyProof.ReplayOwed
namespace Kernel.ReplayOwed
export Kernel.Machine (emit_walks)
export Kernel.OwnStep (sameId)
export Kernel.ReplaySteps (emit_objects)
end Kernel.ReplayOwed

theorem Kernel.ReplayOwed.emit_obj :
    type_of% @Kernel.HeldLive.obj?_emit := @Kernel.HeldLive.obj?_emit

-- FILE Whitefoot.ConcurrencyProof.StrandOrigins
theorem Kernel.StrandOrigins.strand?_same : type_of% @Kernel.strand?_congr := @Kernel.strand?_congr

-- FILE Whitefoot.ConcurrencyProof.StepSquare
theorem Kernel.StepSquare.going : type_of% @Kernel.running_of_stepAt := @Kernel.running_of_stepAt

-- FILE Whitefoot.ConcurrencyProof.FrameSites
namespace Kernel.FrameSites
export Kernel.FrameSample (members_agree)
end Kernel.FrameSites

-- FILE Whitefoot.SafetyMachine
namespace Kernel.EndOf
export Kernel (lifecycleWrite_ended noteClaims_ended create_ended)
export Kernel.Machine (setCounts_ended emit_ended)
end Kernel.EndOf

-- FILE Whitefoot.ConcurrencyProof.FrameReach
theorem Kernel.FrameReach.Ready.redirected :
    type_of% @Kernel.Strand.reach_redirect := @Kernel.Strand.reach_redirect

section
namespace Kernel.FrameReach
open Lineage (Reserved)
open FrameStep (Allocated)
open Strands (setL)
theorem drops_acts_v0 : ∀ (acts : List ActId) (t : Store) (a : ActId),
    a ∈ (acts.foldl Store.dropActivation t).acts ↔ a ∈ t.acts ∧ a ∉ acts :=
  by intros; apply @Kernel.drops_acts <;> assumption
end Kernel.FrameReach
end

section
namespace Kernel.FrameReach
open Lineage (Reserved)
open FrameStep (Allocated)
open Strands (setL)
theorem drops_acts_v1 : ∀ (acts : List ActId) (t : Store) (a : ActId),
    a ∈ (acts.foldl Store.dropActivation t).acts ↔ a ∈ t.acts ∧ a ∉ acts :=
  by intros; apply Kernel.drops_acts <;> assumption
end Kernel.FrameReach
end

section
namespace Kernel.FrameReach
open Lineage (Reserved)
open FrameStep (Allocated)
open Strands (setL)
theorem found_unique_v0 {P : Type} {m : Machine P} (nd : (m.strands.map (·.id)).Nodup) {y z : Strand P} (hy : y ∈ m.strands)
    (hz : z ∈ m.strands) (e : y.id = z.id) : y = z :=
  OwnStep.sameId nd hy hz e
end Kernel.FrameReach
end

-- FILE Whitefoot.ConcurrencyProof.Guards
theorem Kernel.Guards.Log.emit_record :
    type_of% @Kernel.Machine.emit_record := @Kernel.Machine.emit_record

-- FILE Whitefoot.ConcurrencyProof.JoinInputs
theorem Kernel.JoinInputs.reachesAppend : type_of% @Kernel.Reaches.append := @Kernel.Reaches.append

theorem Kernel.JoinInputs.mono : type_of% @Kernel.stepsAlone_mono := @Kernel.stepsAlone_mono

-- FILE Whitefoot.ConcurrencyProof.JoinSiblingsApart
namespace Kernel.JoinSiblingsApart
export Kernel.ObjectPlaces (mem_stepEvents)
end Kernel.JoinSiblingsApart

-- FILE Whitefoot.ConcurrencyProof.ReplayPlaces
namespace Kernel.ReplayPlaces
export Kernel.ReplaySteps (checkedControl rootsApart copyRootEq copyOutside)
end Kernel.ReplayPlaces

theorem Kernel.ReplayPlaces.redirectOf :
    type_of% @Kernel.Strand.reach_redirect := @Kernel.Strand.reach_redirect

-- FILE Whitefoot.ConcurrencyProof.LaunchAccesses
theorem Kernel.LaunchAccesses.eventsOf :
    type_of% @Kernel.stepEvents_append := @Kernel.stepEvents_append

-- FILE Whitefoot.ConcurrencyProof.HandleWitness
namespace Kernel.HandleOrder
export Kernel.StrandLocal (covers_root)
export Kernel (at_longer)
end Kernel.HandleOrder

theorem Kernel.HandleOrder.roots_eq :
    type_of% @Kernel.StorePut.overlaps_root := @Kernel.StorePut.overlaps_root

-- FILE Whitefoot.ConcurrencyProof.ObjectEvents
namespace Kernel.ObjectPlaces
theorem tracePrefix_v0 {C P : Type} [Code C P] {c : C} {env env' : Env} {m n : Machine P} (reach : Reaches c env (Machine.start c) m) (path : Reaches c env' m n) :
    m.trace.toList <+: n.trace.toList :=
  (path.trace_prefix)
end Kernel.ObjectPlaces

namespace Kernel.ObjectPlaces
theorem tracePrefix_v1 {C P : Type} [Code C P] {c : C} {env env' : Env} {m n : Machine P} (reach : Reaches c env (Machine.start c) m) (path : Reaches c env' m n) :
    m.trace.toList <+: n.trace.toList :=
  prefix_of_reaches reach path
end Kernel.ObjectPlaces

namespace Kernel.ObjectPlaces
theorem tracePrefix_v2 {C P : Type} [Code C P] {c : C} {env env' : Env} {m n : Machine P} (reach : Reaches c env (Machine.start c) m) (path : Reaches c env' m n) :
    m.trace.toList <+: n.trace.toList :=
  by obtain ⟨w, h⟩ := reach.trace_append path; exact ⟨_, h⟩
end Kernel.ObjectPlaces

-- FILE Whitefoot.ConcurrencyProof.JoinFrozen
namespace Kernel.JoinFrozen
export Kernel (stepsAlone_mono)
export Kernel.ObjectPlaces (mem_stepEvents deadAlong liveBack)
export Kernel.StorePut (overlaps_root)
end Kernel.JoinFrozen

theorem Kernel.JoinFrozen.agrees_refl : type_of% @Kernel.PlaceFrame.same := @Kernel.PlaceFrame.same

theorem Kernel.JoinFrozen.eventsSplit :
    type_of% @Kernel.ObjectPlaces.eventsAppend := @Kernel.ObjectPlaces.eventsAppend

theorem Kernel.JoinFrozen.overlaps_false :
    type_of% @Kernel.ov_overlaps_of_root := @Kernel.ov_overlaps_of_root

theorem Kernel.JoinFrozen.get_nil : type_of% @Kernel.Store.get?_root := @Kernel.Store.get?_root

-- FILE Whitefoot.ConcurrencyProof.SerialJoins
namespace Kernel.SerialJoins
export Kernel.JoinProtection (preserves)
end Kernel.SerialJoins

theorem Kernel.SerialJoins.emit_end :
    type_of% @Kernel.Machine.emit_ended := @Kernel.Machine.emit_ended

section
namespace Kernel.SerialJoins
open Strands (setL strandAt)
open StrandLocal (SameOn)
theorem any_like_v0 {α : Type} {f g : α → Bool} : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.any f = l.any g :=
  by intros; apply @Kernel.own_any_congr <;> assumption
end Kernel.SerialJoins
end

section
namespace Kernel.SerialJoins
open Strands (setL strandAt)
open StrandLocal (SameOn)
theorem any_like_v1 {α : Type} {f g : α → Bool} : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.any f = l.any g :=
  by intros; apply Kernel.own_any_congr <;> assumption
end Kernel.SerialJoins
end

-- FILE Whitefoot.ConcurrencyProof.SerialApart
section
namespace Kernel.SerialSites
open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)
theorem strand_other_v0 {P : Type} {s : StrandId} (m : Machine P) (st : Strand P) (h : s ≠ st.id) :
    (m.setStrand st).strand? s = m.strand? s :=
  by intros; apply @Kernel.FrameStep.strand?_setStrand_other <;> assumption
end Kernel.SerialSites
end

section
namespace Kernel.SerialSites
open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)
theorem strand_other_v1 {P : Type} {s : StrandId} (m : Machine P) (st : Strand P) (h : s ≠ st.id) :
    (m.setStrand st).strand? s = m.strand? s :=
  by intros; apply Kernel.FrameStep.strand?_setStrand_other <;> assumption
end Kernel.SerialSites
end

section
namespace Kernel.SerialSites
open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)
theorem strand_self_v0 {P : Type} {m : Machine P} {s : StrandId} {st x : Strand P} (look : m.strand? s = some x) (id : st.id = s) :
    (m.setStrand st).strand? s = some st :=
  by intros; apply @Kernel.FrameStep.strand?_setStrand_self <;> assumption
end Kernel.SerialSites
end

section
namespace Kernel.SerialSites
open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)
theorem strand_self_v1 {P : Type} {m : Machine P} {s : StrandId} {st x : Strand P} (look : m.strand? s = some x) (id : st.id = s) :
    (m.setStrand st).strand? s = some st :=
  by intros; apply Kernel.FrameStep.strand?_setStrand_self <;> assumption
end Kernel.SerialSites
end

section
namespace Kernel.SerialSites
open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)
theorem nodup_inj_v0 {α : Type} {β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b :=
  by intros; apply @Kernel.StateProof.eq_of_name <;> assumption
end Kernel.SerialSites
end

section
namespace Kernel.SerialSites
open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)
theorem nodup_inj_v1 {α : Type} {β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b :=
  by intros; apply Kernel.StateProof.eq_of_name <;> assumption
end Kernel.SerialSites
end

-- FILE Whitefoot.ConcurrencyProof.SerialOutside
theorem Kernel.SerialSites.record_kept :
    type_of% @Kernel.StrandSteps.otherKeeps := @Kernel.StrandSteps.otherKeeps

-- FILE Whitefoot.ConcurrencyProof.MemberEdits
namespace Kernel.MemberEdits
export Kernel.ReplaySides (bindArgs_root)
export Kernel (bindArgs_exists_other)
end Kernel.MemberEdits

-- FILE Whitefoot.ConcurrencyProof.ReplayControl
namespace Kernel.ReplayControl
export Kernel (strand?_congr soloTurn)
export Kernel.StepsAlone (snoc)
end Kernel.ReplayControl

theorem Kernel.ReplayControl.reachesAppend :
    type_of% @Kernel.Reaches.append := @Kernel.Reaches.append

theorem Kernel.ReplayControl.weaken :
    type_of% @Kernel.ReplaySteps.loosen := @Kernel.ReplaySteps.loosen

-- FILE Whitefoot.ConcurrencyProof.JoinSegments
namespace Kernel.Segments
export Kernel (objectReleaseAt_congr)
end Kernel.Segments

theorem Kernel.Segments.weaken : type_of% @Kernel.stepsAlone_mono := @Kernel.stepsAlone_mono

-- FILE Whitefoot.ConcurrencyProof.ReplayCleanup
namespace Kernel.ReplayCleanup
export Kernel.ReplaySides (childHeld)
export Kernel.ReplayControl (starterHeld)
end Kernel.ReplayCleanup

theorem Kernel.ReplayCleanup.cleanup_kept :
    type_of% @Kernel.ChildEvents.cleanup_life := @Kernel.ChildEvents.cleanup_life

theorem Kernel.ReplayCleanup.progressSame :
    type_of% @Kernel.OtherStep.Progress.refl := @Kernel.OtherStep.Progress.refl

-- FILE Whitefoot.ConcurrencyProof.ReplayRows
namespace Kernel.ReplayRows
export Kernel.Access (defined_exists)
end Kernel.ReplayRows

-- FILE Whitefoot.ConcurrencyProof.ReplayKeep
namespace Kernel.ReplayKeep
export Kernel.Store (put_root_other)
end Kernel.ReplayKeep

theorem Kernel.ReplayKeep.overlaps_symm :
    type_of% @Kernel.RowComparison.flip := @Kernel.RowComparison.flip

theorem Kernel.ReplayKeep.covers_under :
    type_of% @Kernel.StateProof.covers_append := @Kernel.StateProof.covers_append

theorem Kernel.ReplayKeep.bind_exists :
    type_of% @Kernel.bindArgs_exists_other := @Kernel.bindArgs_exists_other

-- FILE Whitefoot.ConcurrencyProof.MemberPending
namespace Kernel.PendingStep
theorem nextLook_v0 {P : Type} {m : Machine P} {y : StrandId} {st : Strand P} {n' : Machine P} {e : List Effect} {x : Strand P} (look : m.strand? y = some st)
    (id : x.id = st.id) (h : n'.strands = Strands.setL m.strands x) : (commit n' e).strand? y = some x :=
  by intros; apply @Kernel.ReplaySteps.foundAt <;> assumption
end Kernel.PendingStep

namespace Kernel.PendingStep
theorem nextLook_v1 {P : Type} {m : Machine P} {y : StrandId} {st : Strand P} {n' : Machine P} {e : List Effect} {x : Strand P} (look : m.strand? y = some st)
    (id : x.id = st.id) (h : n'.strands = Strands.setL m.strands x) : (commit n' e).strand? y = some x :=
  by intros; apply Kernel.ReplaySteps.foundAt <;> assumption
end Kernel.PendingStep

-- FILE Whitefoot.ConcurrencyProof.SerialBelow
theorem Kernel.SerialSites.members_kept :
    type_of% @Kernel.JoinProtection.membersKept := @Kernel.JoinProtection.membersKept

-- FILE Whitefoot.ConcurrencyProof.MemberRowRun
theorem Kernel.MemberRowRun.readSame : type_of% @Kernel.readEq := @Kernel.readEq

-- FILE Whitefoot.ConcurrencyProof.MemberRowControl
theorem Kernel.MemberRowControl.writeParts :
    type_of% @Kernel.ReplayKeep.lifecycle_parts := @Kernel.ReplayKeep.lifecycle_parts

-- FILE Whitefoot.ConcurrencyProof.ReplayAdvance
namespace Kernel.ReplayAdvance
export Kernel.ReplaySides (childHeld)
export Kernel.ReplayControl (starterHeld)
export Kernel.ReplaySteps (foundAt)
end Kernel.ReplayAdvance

section
namespace Kernel.ReplayAdvance
open Strands (setL)
theorem notRunning_v0 {x : Bool} (h : x = true) (d : x = false) : False :=
  by intros; apply @Kernel.ReplayAdvance.notDone <;> assumption
end Kernel.ReplayAdvance
end

section
namespace Kernel.ReplayAdvance
open Strands (setL)
theorem notRunning_v1 {x : Bool} (h : x = true) (d : x = false) : False :=
  by intros; apply Kernel.ReplayAdvance.notDone <;> assumption
end Kernel.ReplayAdvance
end

-- FILE Whitefoot.ConcurrencyProof.MemberRows
theorem Kernel.MemberRows.idle : type_of% @Kernel.Launch.noPending := @Kernel.Launch.noPending

theorem Kernel.MemberRows.originAt :
    type_of% @Kernel.ChildWrites.originOf_top := @Kernel.ChildWrites.originOf_top

-- FILE Whitefoot.ConcurrencyProof.SerialMember
theorem Kernel.SerialMember.member_start :
    type_of% @Kernel.ReplaySides.startOf := @Kernel.ReplaySides.startOf

section
namespace Kernel.SerialMember
open SerialSites
theorem stepped_live_v0 {C P : Type} [Code C P] {c : C} {env : Env} {v w : Machine P} {z : StrandId} (step : stepAt c env v (.strand z) = some w) : v.ended = none :=
  OwnStep.running_of_stepAt step
end Kernel.SerialMember
end

section
namespace Kernel.SerialMember
open SerialSites
theorem stepped_live_v1 {C P : Type} [Code C P] {c : C} {env : Env} {v w : Machine P} {z : StrandId} (step : stepAt c env v (.strand z) = some w) : v.ended = none :=
  by intros; apply OwnStep.running_of_stepAt <;> assumption
end Kernel.SerialMember
end

-- FILE Whitefoot.ConcurrencyProof.SerialJoin
namespace Kernel.SerialJoins
export Kernel.SerialSites (related_of serial_tail)
end Kernel.SerialJoins

-- FILE Whitefoot.ConcurrencyProof.CleanupMachines
theorem Kernel.live_of_step : type_of% @Kernel.running_of_stepAt := @Kernel.running_of_stepAt

-- FILE Whitefoot.ConcurrencyProof.CleanupOrder
namespace Kernel.CleanupOrder
export Kernel.Machine (unshared_iff)
end Kernel.CleanupOrder

-- FILE Whitefoot.ConcurrencyProof.CleanupReached
namespace Kernel.CleanupReached
export Kernel.OwnStep (endHandle_ends close_ends complete_ends)
end Kernel.CleanupReached

theorem Kernel.CleanupReached.mem_set :
    type_of% @Kernel.Ordinary.replacement := @Kernel.Ordinary.replacement

-- FILE Whitefoot.ConcurrencyProof.MoreHandles
theorem Kernel.MoreHandles.put_is : type_of% @Kernel.Store.put_setRoot := @Kernel.Store.put_setRoot

-- FILE Whitefoot.ConcurrencyProof.OwedEnds
theorem Kernel.OwedEnds.mem_setStrand :
    type_of% @Kernel.Ordinary.untouched := @Kernel.Ordinary.untouched

namespace Kernel.OwedEnds
theorem self_setStrand {P : Type} {m : Machine P} {x st : Strand P} (h : x ∈ m.strands) (id : x.id = st.id) : st ∈ (m.setStrand st).strands :=
  List.mem_map.mpr ⟨x, h, by simp [id]⟩
end Kernel.OwedEnds

-- FILE Whitefoot.ConcurrencyProof.CleanupBeside
theorem Kernel.CleanupBeside.one_store : type_of% @Kernel.endHandle_store := @Kernel.endHandle_store

-- FILE Whitefoot.ConcurrencyProof.MemberCleanup
namespace Kernel.MemberCleanup
export Kernel.Machine (unshared_iff)
end Kernel.MemberCleanup

-- FILE Whitefoot.ConcurrencyProof.JoinChildSources
namespace Kernel.ChildRun
export Kernel.JoinProtection (reachesStart)
end Kernel.ChildRun

-- FILE Whitefoot.ConcurrencyProof.ReplayMatch
section
namespace Kernel.ReplayMatch
open ReplayEdits ReplayRows ReplayKeep
theorem trace_prefix_v0 {P : Type} {a d : Machine P} (h : a.trace.toList <+: d.trace.toList) {i : Nat} {e : Event}
    (found : a.trace[i]? = some e) : d.trace[i]? = some e :=
  let ⟨_, eq⟩ := h; trace_old eq.symm found
end Kernel.ReplayMatch
end

-- FILE Whitefoot.ConcurrencyProof.StepUses
theorem Kernel.StepUses.row_seen :
    type_of% @Kernel.FrameReads.access_kind := @Kernel.FrameReads.access_kind

theorem Kernel.StepUses.admitted_state :
    type_of% @Kernel.ObjectPlaces.admittedState := @Kernel.ObjectPlaces.admittedState

-- FILE Whitefoot.ConcurrencyProof.StepHistory
namespace Kernel.StepHistory
export Kernel.OwnStep (root_identity)
end Kernel.StepHistory

theorem Kernel.StepHistory.close_queue :
    type_of% @Kernel.OwnStep.close_ends := @Kernel.OwnStep.close_ends

theorem Kernel.StepHistory.complete_queue :
    type_of% @Kernel.OwnStep.complete_ends := @Kernel.OwnStep.complete_ends

theorem Kernel.StepHistory.end_queue :
    type_of% @Kernel.OwnStep.endHandle_ends := @Kernel.OwnStep.endHandle_ends

-- FILE Whitefoot.ConcurrencyProof.HandleOrder
section
namespace Kernel.HandleOrder
open HandlePlaces StepUses StepHistory
open StrandTrace (inside mem_events)
open StrandOrder (hb_trans same_hb)
theorem test_kind_v0 {hs : List ObjId} (T : Test) : ∀ {s : Store} {acc : List Access} {b : Bool}
    {reads : List Access}, evalTest hs T s acc = .ok (b, reads) → (∀ x ∈ acc, x.kind = .read) →
    ∀ x ∈ reads, x.kind = .read :=
  by intros; apply @Kernel.StepWalk.evalTest_reads <;> assumption
end Kernel.HandleOrder
end

section
namespace Kernel.HandleOrder
open HandlePlaces StepUses StepHistory
open StrandTrace (inside mem_events)
open StrandOrder (hb_trans same_hb)
theorem test_kind_v1 {hs : List ObjId} (T : Test) : ∀ {s : Store} {acc : List Access} {b : Bool}
    {reads : List Access}, evalTest hs T s acc = .ok (b, reads) → (∀ x ∈ acc, x.kind = .read) →
    ∀ x ∈ reads, x.kind = .read :=
  by intros; apply Kernel.StepWalk.evalTest_reads <;> assumption
end Kernel.HandleOrder
end

-- FILE Whitefoot.ConcurrencyProof.MemberObjects
theorem Kernel.MemberObjects.index :
    type_of% @Kernel.ObjectPlaces.mem_stepEvents := @Kernel.ObjectPlaces.mem_stepEvents

-- FILE Whitefoot.ConcurrencyProof.MemberRowPairs
namespace Kernel.MemberRowPairs
export Kernel.PlaceSource (accessMember)
end Kernel.MemberRowPairs

theorem Kernel.MemberRowPairs.bindSilent :
    type_of% @Kernel.JoinWrites.bindQuiet := @Kernel.JoinWrites.bindQuiet

-- FILE Whitefoot.ConcurrencyProof.MemberStands
theorem Kernel.MemberStands.endHandles_store :
    type_of% @Kernel.RootsExist.handles := @Kernel.RootsExist.handles

-- FILE Whitefoot.ConcurrencyProof.MemberWords
section
namespace Kernel.MemberWords
open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects StepUses
theorem membersAlong_v0 {C P : Type} [Code C P] {c : C} {env : Env} {u n : Machine P} (path : Reaches c env u n) (reach : Reaches c env (Machine.start c) u) :
    ∀ p ∈ u.members, p ∈ n.members :=
  by intros; apply @Kernel.JoinProtection.membersKept <;> assumption
end Kernel.MemberWords
end

section
namespace Kernel.MemberWords
open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects StepUses
theorem membersAlong_v1 {C P : Type} [Code C P] {c : C} {env : Env} {u n : Machine P} (path : Reaches c env u n) (reach : Reaches c env (Machine.start c) u) :
    ∀ p ∈ u.members, p ∈ n.members :=
  by intros; apply Kernel.JoinProtection.membersKept <;> assumption
end Kernel.MemberWords
end

-- FILE Whitefoot.ConcurrencyProof.MemberOutside
theorem Kernel.MemberOutside.runs : type_of% @Kernel.running_of_stepAt := @Kernel.running_of_stepAt

-- FILE Whitefoot.ConcurrencyProof.OwedReceivers
abbrev Kernel.OwedReceivers.Unreceived := @Kernel.ChildEvents.NoRecvQ

-- FILE Whitefoot.ConcurrencyProof.MemberRepeat
theorem Kernel.MemberRepeat.strand_of : type_of% @Kernel.strand?_congr := @Kernel.strand?_congr

-- FILE Whitefoot.OwnProofs.DistinctReleases
theorem Kernel.ExitPlaces.window_live :
    type_of% @Kernel.endWindowRefs_live := @Kernel.endWindowRefs_live

theorem Kernel.ExitPlaces.writes_live :
    type_of% @Kernel.writeEffect_live := @Kernel.writeEffect_live

theorem Kernel.ExitPlaces.bound_live : type_of% @Kernel.Joins.sub_bind := @Kernel.Joins.sub_bind

-- FILE Whitefoot.OwnProofs.ExitWholeNames
namespace Kernel.WholeNames
export Kernel (machineName_tempName)
end Kernel.WholeNames

abbrev Kernel.WholeNames.AllReads := @Kernel.AllRead

theorem Kernel.WholeNames.allReads_resolve :
    type_of% @Kernel.allRead_resolveAccesses := @Kernel.allRead_resolveAccesses

-- FILE Whitefoot.OwnProofs.ExitLabels
namespace Kernel
export Kernel.WinFacts (filterMap_congr_mem)
end Kernel

-- FILE Whitefoot.OwnProofs.ExitGuards
namespace Kernel.Guards
theorem dropLast_snoc_v0 {α : Type} (pre : List α) (a : α) : (pre ++ [a]).dropLast = pre :=
  List.dropLast_concat
end Kernel.Guards

namespace Kernel.Guards
theorem dropLast_snoc_v1 {α : Type} (pre : List α) (a : α) : (pre ++ [a]).dropLast = pre :=
  by simp
end Kernel.Guards

-- FILE Whitefoot.OwnProofs.ExitBinderSet
theorem Kernel.BinderSet.accessesMatch_mem :
    type_of% @Kernel.matched_static := @Kernel.matched_static

-- FILE Whitefoot.OwnProofs.ExitHoldBase
theorem Kernel.Hold.edges_of_form : type_of% @Kernel.edges_of_formed := @Kernel.edges_of_formed

theorem Kernel.Hold.closed_of_form : type_of% @Kernel.closed_of_formed := @Kernel.closed_of_formed

-- FILE Whitefoot.OwnProofs.ExitControlSame
namespace Kernel.ControlSame
export Kernel.Machine (setCounts_store setStrand_store)
end Kernel.ControlSame

-- FILE Whitefoot.OwnProofs.ExitHoldPend
theorem Kernel.Hold.endHandle_pend :
    type_of% @Kernel.OwnStep.endHandle_ends := @Kernel.OwnStep.endHandle_ends

section
namespace Kernel.Hold
open ExitFacts BinderSet Pr Strands
theorem completeStatement_pend_v0 {P : Type} {s : StrandId} : ∀ (os : List ObjId) (m m' : Machine P) (pend : List Pending),
    completeStatement m s os = .ok (m', pend) → ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r :=
  by intros; apply @Kernel.OwnStep.complete_ends <;> assumption
end Kernel.Hold
end

section
namespace Kernel.Hold
open ExitFacts BinderSet Pr Strands
theorem completeStatement_pend_v1 {P : Type} {s : StrandId} : ∀ (os : List ObjId) (m m' : Machine P) (pend : List Pending),
    completeStatement m s os = .ok (m', pend) → ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r :=
  by intros; apply Kernel.OwnStep.complete_ends <;> assumption
end Kernel.Hold
end

-- FILE Whitefoot.OwnProofs.FormedFit
section
namespace Kernel.FormedFit
open RowHeldFit
open RowLastBinding (below_below)
theorem fold_none_v0 {Ty : Type} {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {val : Valuation} [DecidableEq Ty] : ∀ ss : List (StepR Ty),
    ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) none = none :=
  foldl_bind_none _
end Kernel.FormedFit
end

-- FILE Whitefoot.OwnProofs.RowOccupied
namespace Kernel.RowOccupied
export Kernel.ReleaseOwners (declared_user)
end Kernel.RowOccupied

-- FILE Whitefoot.OwnProofs.RowFormed
theorem Kernel.RowFormed.bound_user :
    type_of% @Kernel.RowRun.source_name_written := @Kernel.RowRun.source_name_written

theorem Kernel.RowFormed.boundRef_name :
    type_of% @Kernel.Ev.boundRefs_named := @Kernel.Ev.boundRefs_named

-- FILE Whitefoot.OwnProofs.EntryOccupancy
theorem Kernel.EntryOccupancy.cover_two :
    type_of% @Kernel.RowHeldFit.covers_pair := @Kernel.RowHeldFit.covers_pair

theorem Kernel.EntryOccupancy.storageAt_root :
    type_of% @Kernel.RowShares.storage_rt := @Kernel.RowShares.storage_rt

-- FILE Whitefoot.OwnProofs.ExitDests
abbrev Kernel.Dests.ResultEv := @Kernel.RowOwners.ResultEv

theorem Kernel.Dests.ResultEv.valueWrites :
    type_of% @Kernel.RowOwners.ResultEv.valueWrites := @Kernel.RowOwners.ResultEv.valueWrites

theorem Kernel.Dests.accessesMatch_partner :
    type_of% @Kernel.RowOwners.matched_mem := @Kernel.RowOwners.matched_mem

theorem Kernel.Dests.land_update :
    type_of% @Kernel.RowOwners.land_update := @Kernel.RowOwners.land_update

-- FILE Whitefoot.OwnProofs.RowReads
theorem Kernel.RowShape.advance_read :
    type_of% @Kernel.RowAdvance.read_store := @Kernel.RowAdvance.read_store

theorem Kernel.RowShape.safe_of_protected :
    type_of% @Kernel.RowKept.Protected.no_shorter := @Kernel.RowKept.Protected.no_shorter

-- FILE Whitefoot.OwnProofs.PlaceReads
theorem Kernel.PlaceReads.own_decl :
    type_of% @Kernel.RowOwners.own_decl := @Kernel.RowOwners.own_decl

theorem Kernel.PlaceReads.at_binding : type_of% @Kernel.place_at_binding := @Kernel.place_at_binding

-- FILE Whitefoot.OwnProofs.AttemptsRealized
namespace Kernel.AttemptsRealized
export Kernel.ReleaseOwners (entry_inj)
end Kernel.AttemptsRealized

theorem Kernel.AttemptsRealized.count_step : type_of% @Kernel.advance_count := @Kernel.advance_count

namespace Kernel.AttemptsRealized
theorem binding_place {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {u : Access} {sa : SAccess Ty} {y : String} (locs : sa.locs = [bindingLoc y])
    (h : accessMatches tc val entry now act dests u sa = true) : u.place = Place.binding act y := by
  simp only [accessMatches, Bool.and_eq_true, locs, List.any_cons, List.any_nil, Bool.or_false] at h
  exact RowTail.bindingLoc_place h.2.1
end Kernel.AttemptsRealized

namespace Kernel.AttemptsRealized
theorem record_access {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) {q : Root} {ts : List Place} {base : RefSupport}
    (mem : RowEvent.refBind q ts base ∈ d.events) : ∃ x : RowAccess d, RowEvent.refBind q ts base ∈ x.added := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store d.store d.events d.ctl
    d.result
    (fun _ acc => RowEvent.refBind q ts base ∈ acc → ∃ x : RowAccess d, RowEvent.refBind q ts base ∈ x.added)
    (fun h => by cases h) ?_ mem
  intro row s acc a added next t path move rest ih mem
  rcases List.mem_append.mp mem with h | h
  · exact ih h
  · exact ⟨⟨row, s, acc, a, added, next, t, path, move, rest⟩, h⟩
end Kernel.AttemptsRealized

-- FILE Whitefoot.OwnProofs.Exits
namespace Kernel.ScopeExit
export Kernel.Machine (afterRow_strand?)
end Kernel.ScopeExit

-- FILE Whitefoot.OwnProofs.PendingObjectsEnded
theorem Kernel.ExitHistory.root_obj_eq :
    type_of% @Kernel.OwnStep.root_identity := @Kernel.OwnStep.root_identity

theorem Kernel.ExitHistory.root_ne_binding :
    type_of% @Kernel.FrameStep.root_not_binding := @Kernel.FrameStep.root_not_binding

-- FILE Whitefoot.OwnProofs.ConsumeKeeps
namespace Kernel.ConsumeKeeps
export Kernel (append_cons_toArray)
end Kernel.ConsumeKeeps

theorem Kernel.ConsumeKeeps.rootSel_refParam_bind :
    type_of% @Kernel.rootSel_refParam := @Kernel.rootSel_refParam

theorem Kernel.ConsumeKeeps.range_wf : type_of% @Kernel.range_roots := @Kernel.range_roots

-- FILE Whitefoot.OwnProofs.StackLocal
namespace Kernel.StrandLocal
export Kernel (range_roots)
end Kernel.StrandLocal

-- FILE Whitefoot.OwnProofs.ExitSeparate
namespace Kernel.ExitSeparate
export Kernel.Store (put_setRoot)
end Kernel.ExitSeparate

theorem Kernel.ExitSeparate.noteClaims_trace :
    type_of% @Kernel.SelfTransfer.TransferRow.trace_note := @Kernel.SelfTransfer.TransferRow.trace_note

-- FILE Whitefoot.OwnProofs.ExitOthers
namespace Kernel.ExitOthers
export Kernel.Machine (afterRow_strand? emit_strand?)
export Kernel (commit_strand?)
end Kernel.ExitOthers

theorem Kernel.ExitOthers.strand_id :
    type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

-- FILE Whitefoot.OwnProofs.RowInvalidation
namespace Kernel.RowInvalidation
export Kernel.RowRun (record_access)
end Kernel.RowInvalidation

-- FILE Whitefoot.OwnProofs.RowKeyEdits
namespace Kernel.RowKeyEdits
export Kernel.RowShares (operand_place)
end Kernel.RowKeyEdits

-- FILE Whitefoot.OwnProofs.CallEntry
theorem Kernel.bindArgs_other :
    type_of% @Kernel.PlaceFrame.bind_root := @Kernel.PlaceFrame.bind_root

theorem Kernel.entryWrite :
    type_of% @Kernel.WriteSource.entry_place := @Kernel.WriteSource.entry_place

theorem Kernel.history_cons : type_of% @Kernel.append_cons_toArray := @Kernel.append_cons_toArray

theorem Kernel.rangeElem_eq :
    type_of% @Kernel.EntriesTyped.elem_of_rangeElem := @Kernel.EntriesTyped.elem_of_rangeElem

section
namespace Kernel
open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)
theorem bindArgs_lookup_v0 (s : Store) (act : ActId) (args : List (String × Held)) {x : String} {v : Held}
    (hd : (args.map Prod.fst).Nodup) (hv : (x, v) ∈ args) :
    (bindArgs s act args).root? (.binding act x) = some v :=
  by intros; apply @Kernel.bindArgs_root <;> assumption
end Kernel
end

section
namespace Kernel
open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)
theorem bindArgs_lookup_v1 (s : Store) (act : ActId) (args : List (String × Held)) {x : String} {v : Held}
    (hd : (args.map Prod.fst).Nodup) (hv : (x, v) ∈ args) :
    (bindArgs s act args).root? (.binding act x) = some v :=
  by intros; apply Kernel.bindArgs_root <;> assumption
end Kernel
end

section
namespace Kernel
open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)
theorem localSelectionRoot_v0 {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {st : Store} [DecidableEq Ty] {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option Place}
    {x : Place} {name : String} (hd : Joins.Resolved l)
    (hit : locHolds tc val st act l ts base = true) (hx : x ∈ ts)
    (passed : passedRefsOutside st act = true) (root : x.root = .binding act name) :
    l.root = .binding name :=
  by intros; apply @Kernel.RowHeldFit.local_root <;> assumption
end Kernel
end

section
namespace Kernel
open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)
theorem localSelectionRoot_v1 {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {st : Store} [DecidableEq Ty] {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option Place}
    {x : Place} {name : String} (hd : Joins.Resolved l)
    (hit : locHolds tc val st act l ts base = true) (hx : x ∈ ts)
    (passed : passedRefsOutside st act = true) (root : x.root = .binding act name) :
    l.root = .binding name :=
  by intros; apply Kernel.RowHeldFit.local_root <;> assumption
end Kernel
end

-- FILE Whitefoot.OwnProofs.RowShape
section
namespace Kernel.RowShape
open RowHeldFit
theorem fit_value {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty} {u : Store} {T : Ty} {q : Place} (h : holdsFitExcept d.R.tc u T q [] = true) :
    ∃ w, u.get? q = some (.owned w) := by
  obtain ⟨v, hv, _⟩ := holdsFit_get h (by simp [exemptUnder])
  exact ⟨v, hv⟩
end Kernel.RowShape
end

-- FILE Whitefoot.OwnProofs.RowFits
namespace Kernel.RowEdits
export Kernel.RowEditAccess (lawful)
end Kernel.RowEdits

-- FILE Whitefoot.OwnProofs.SharesKept
theorem Kernel.SharesKept.live_of :
    type_of% @Kernel.Realized.StepFrom.live := @Kernel.Realized.StepFrom.live

theorem Kernel.SharesKept.rooted_type :
    type_of% @Kernel.RowHeldFit.root_typed := @Kernel.RowHeldFit.root_typed

theorem Kernel.SharesKept.running_of :
    type_of% @Kernel.Realized.StepFrom.running := @Kernel.Realized.StepFrom.running

-- FILE Whitefoot.OwnProofs.StepSharesWaits
namespace Kernel.StepShares
export Kernel.RowPrefixReferencesProof (final_snapshot)
end Kernel.StepShares

-- FILE Whitefoot.OwnProofs.CallHistory
theorem Kernel.afterRow_state :
    type_of% @Kernel.ReleaseOwners.after_row := @Kernel.ReleaseOwners.after_row

-- FILE Whitefoot.OwnProofs.CallWaits
namespace Kernel
export Kernel.ExitHistory (edge_lt)
export Kernel.Machine (emit_ended)
end Kernel

-- FILE Whitefoot.OwnProofs.WaitingCreate
namespace Kernel.WaitingCreate
export Kernel (lifecycleWrite_ended create_ended)
end Kernel.WaitingCreate

-- FILE Whitefoot.OwnProofs.SavedKeys
theorem Kernel.SavedKeys.selectors_targets :
    type_of% @Kernel.StateLanding.targets_of_selector := @Kernel.StateLanding.targets_of_selector

-- FILE Whitefoot.OwnProofs.StepSharesReturns
namespace Kernel.StepShares
export Kernel.RowShares (put_ranges)
end Kernel.StepShares

theorem Kernel.StepShares.written_fixed :
    type_of% @Kernel.EntryKeys.write_root := @Kernel.EntryKeys.write_root

-- FILE Whitefoot.OwnProofs.RowPart
namespace Kernel
export Kernel.RowOwners (nodeAccessesFrom_append)
end Kernel

-- FILE Whitefoot.OwnProofs.FirstAccess
section
namespace Kernel.FirstAccess
open PlaceReads
theorem exits_quiet_v0 {Ty : Type} [DecidableEq Ty] {kw : KeyWidths} {c : Ctx Ty} : ∀ (es : List (Ev Ty)) (a : AState Ty) (k : Nat), (∀ e ∈ es, e.isScopeExit = true) →
    nodeAccessesFrom kw c k a es = [] :=
  by intros; apply @Kernel.RowTail.exits_none <;> assumption
end Kernel.FirstAccess
end

section
namespace Kernel.FirstAccess
open PlaceReads
theorem exits_quiet_v1 {Ty : Type} [DecidableEq Ty] {kw : KeyWidths} {c : Ctx Ty} : ∀ (es : List (Ev Ty)) (a : AState Ty) (k : Nat), (∀ e ∈ es, e.isScopeExit = true) →
    nodeAccessesFrom kw c k a es = [] :=
  by intros; apply Kernel.RowTail.exits_none <;> assumption
end Kernel.FirstAccess
end

-- FILE Whitefoot.ConcurrencyProof.LateSteps
theorem Kernel.LateSteps.growStep : type_of% @Kernel.StrandTrace.grows := @Kernel.StrandTrace.grows

theorem Kernel.LateSteps.grow : type_of% @Kernel.StrandTrace.growth := @Kernel.StrandTrace.growth

theorem Kernel.LateSteps.goingBefore :
    type_of% @Kernel.running_of_stepAt := @Kernel.running_of_stepAt

-- FILE Whitefoot.ConcurrencyProof.JoinLaunchInputs
namespace Kernel.JoinLaunchInputs
theorem ownRoot_of_prefix_v0 {x z : StrandId} {r : Root} (h : OwnRoot z r) (xz : x <+: z) :
    OwnRoot x r :=
  by intros; apply @Kernel.Ordinary.ownAncestor <;> assumption
end Kernel.JoinLaunchInputs

namespace Kernel.JoinLaunchInputs
theorem ownRoot_of_prefix_v1 {x z : StrandId} {r : Root} (h : OwnRoot z r) (xz : x <+: z) :
    OwnRoot x r :=
  by intros; apply Kernel.Ordinary.ownAncestor <;> assumption
end Kernel.JoinLaunchInputs

-- FILE Whitefoot.ConcurrencyProof.JoinObjectInputs
namespace Kernel.JoinObjects
export Kernel.ObjectPlaces (liveBack)
end Kernel.JoinObjects

theorem Kernel.JoinObjects.deadFwd :
    type_of% @Kernel.ObjectPlaces.deadAlong := @Kernel.ObjectPlaces.deadAlong

-- FILE Whitefoot.FactsClosure
theorem Kernel.strand?_of_strands : type_of% @Kernel.strand?_congr := @Kernel.strand?_congr

-- FILE Whitefoot.FirstCaseDivisionFacts
theorem Kernel.Val.ofOwned_eq_int : type_of% @Kernel.rel_ofOwned_int := @Kernel.rel_ofOwned_int

-- FILE Whitefoot.PremiseFormsProof
theorem Kernel.id_of_strand? : type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id

namespace Kernel
theorem prefix_trans_v0 {a b d : StrandId} (h₁ : a <+: b) (h₂ : b <+: d) : a <+: d :=
  h₁.trans h₂
end Kernel

-- FILE Whitefoot.OwnProofs.CountSteps
theorem Kernel.CountSteps.join_none : type_of% @Kernel.joinResults_none := @Kernel.joinResults_none

-- FILE Whitefoot.OpProof.Singles
theorem Kernel.FactCtx.itv_of_constInt? :
    type_of% @Kernel.FactsExact.constInt?_itv := @Kernel.FactsExact.constInt?_itv

-- FILE Whitefoot.DerivationProof.Solve
namespace Kernel.Der.SolveProof
export Kernel.Der (scale_keys foldl_sub terms_congr foldl_addTerm_keys add_keys)
end Kernel.Der.SolveProof

theorem Kernel.Der.SolveProof.mem_of_mem_dedup :
    type_of% @Kernel.Der.mem_dedup := @Kernel.Der.mem_dedup

theorem Kernel.Der.SolveProof.mem_pathAtoms :
    type_of% @Kernel.Der.sub_mem_pathAtoms := @Kernel.Der.sub_mem_pathAtoms

namespace Kernel.Der.SolveProof
theorem mem_of_mem_drop'_v0 {α : Type} : ∀ (n : Nat) (l : List α) (a : α), a ∈ l.drop n → a ∈ l :=
  fun _ _ _ h => List.mem_of_mem_drop h
end Kernel.Der.SolveProof

-- FILE Whitefoot.DerivationProof.FM
namespace Kernel.Der.FM
export Kernel.Der (foldl_addTerm_keys)
end Kernel.Der.FM

namespace Kernel.Der.FM
theorem add_keys_v0 (P : Atom → Prop) {p q : Affine} (hp : ∀ u ∈ p.coeffs, P u.1)
    (hq : ∀ u ∈ q.coeffs, P u.1) : ∀ t ∈ (Affine.add p q).coeffs, P t.1 :=
  by intros; apply @Kernel.Der.add_keys <;> assumption
end Kernel.Der.FM

namespace Kernel.Der.FM
theorem add_keys_v1 (P : Atom → Prop) {p q : Affine} (hp : ∀ u ∈ p.coeffs, P u.1)
    (hq : ∀ u ∈ q.coeffs, P u.1) : ∀ t ∈ (Affine.add p q).coeffs, P t.1 :=
  by intros; apply Kernel.Der.add_keys <;> assumption
end Kernel.Der.FM

namespace Kernel.Der.FM
theorem scale_keys_v0 (P : Atom → Prop) (k : Int) {p : Affine} (hp : ∀ u ∈ p.coeffs, P u.1) :
    ∀ t ∈ (Affine.scale k p).coeffs, P t.1 :=
  by intros; apply @Kernel.Der.scale_keys <;> assumption
end Kernel.Der.FM

namespace Kernel.Der.FM
theorem scale_keys_v1 (P : Atom → Prop) (k : Int) {p : Affine} (hp : ∀ u ∈ p.coeffs, P u.1) :
    ∀ t ∈ (Affine.scale k p).coeffs, P t.1 :=
  by intros; apply Kernel.Der.scale_keys <;> assumption
end Kernel.Der.FM

namespace Kernel.Der.FM
theorem terms_congr_v0 {f g : Atom → Int} (l : List (Atom × Int)) (h : ∀ t ∈ l, f t.1 = g t.1) :
    Affine.terms f l = Affine.terms g l :=
  by intros; apply @Kernel.Der.terms_congr <;> assumption
end Kernel.Der.FM

namespace Kernel.Der.FM
theorem terms_congr_v1 {f g : Atom → Int} (l : List (Atom × Int)) (h : ∀ t ∈ l, f t.1 = g t.1) :
    Affine.terms f l = Affine.terms g l :=
  by intros; apply Kernel.Der.terms_congr <;> assumption
end Kernel.Der.FM

-- FILE Whitefoot.DerivationProof.Theory
namespace Kernel.Der.TheoryProof
export Kernel.Der.SolveProof (mem_stepDiffs)
export Kernel.Der (eval_congr)
end Kernel.Der.TheoryProof

theorem Kernel.Der.TheoryProof.mem_pathAtoms :
    type_of% @Kernel.Der.sub_mem_pathAtoms := @Kernel.Der.sub_mem_pathAtoms

namespace Kernel.Der.TheoryProof
theorem terms_congr_v0 {v w : Atom → Int} :
    ∀ (l : List (Atom × Int)), (∀ u ∈ l, v u.1 = w u.1) → Affine.terms v l = Affine.terms w l :=
  by intros; apply @Kernel.Der.terms_congr <;> assumption
end Kernel.Der.TheoryProof

namespace Kernel.Der.TheoryProof
theorem terms_congr_v1 {v w : Atom → Int} :
    ∀ (l : List (Atom × Int)), (∀ u ∈ l, v u.1 = w u.1) → Affine.terms v l = Affine.terms w l :=
  by intros; apply Kernel.Der.terms_congr <;> assumption
end Kernel.Der.TheoryProof

-- FILE Whitefoot.DerivationProof.Elaborate
namespace Kernel.Der.Elaborate
export Kernel.Der (sub_mem_pathAtoms mem_dedup below_val mem_dedup_aux)
end Kernel.Der.Elaborate

theorem Kernel.Der.Elaborate.mem_foldl_keep :
    type_of% @Kernel.Der.foldl_keep := @Kernel.Der.foldl_keep

theorem Kernel.Der.Elaborate.foldl_keep : type_of% @Kernel.Der.foldl_inv := @Kernel.Der.foldl_inv

namespace Kernel.Der.Elaborate
theorem mem_of_getElem?_v0 {α : Type} : ∀ (l : List α) (k : Nat) (a : α), l[k]? = some a → a ∈ l :=
  by intros; apply List.mem_of_getElem? <;> assumption
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem terms_congr_v0 {v w : Atom → Int} :
    ∀ (l : List (Atom × Int)), (∀ t ∈ l, v t.1 = w t.1) → Affine.terms v l = Affine.terms w l :=
  by intros; apply @Kernel.Der.terms_congr <;> assumption
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem terms_congr_v1 {v w : Atom → Int} :
    ∀ (l : List (Atom × Int)), (∀ t ∈ l, v t.1 = w t.1) → Affine.terms v l = Affine.terms w l :=
  by intros; apply Kernel.Der.terms_congr <;> assumption
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem eval_congr_v0 {v w : Atom → Int} {e : Affine} (h : ∀ a ∈ e.atoms, v a = w a) :
    e.eval v = e.eval w :=
  by intros; apply @Kernel.Der.eval_congr <;> assumption
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem eval_congr_v1 {v w : Atom → Int} {e : Affine} (h : ∀ a ∈ e.atoms, v a = w a) :
    e.eval v = e.eval w :=
  by intros; apply Kernel.Der.eval_congr <;> assumption
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem mem_of_mem_drop_v0 {α : Type} {a : α} : ∀ (k : Nat) (l : List α), a ∈ l.drop k → a ∈ l :=
  fun _ _ h => List.mem_of_mem_drop h
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem ap_foldl_addTerm_v0 {P : Atom → Prop} :
    ∀ (q l : List (Atom × Int)), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1 :=
  by intros; apply @Kernel.Der.foldl_addTerm_keys <;> assumption
end Kernel.Der.Elaborate

namespace Kernel.Der.Elaborate
theorem ap_foldl_addTerm_v1 {P : Atom → Prop} :
    ∀ (q l : List (Atom × Int)), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1 :=
  by intros; apply Kernel.Der.foldl_addTerm_keys <;> assumption
end Kernel.Der.Elaborate

-- FILE Whitefoot.DerivationProof.Decide
namespace Kernel.Der.Decide
export Kernel.Der (foldl_inv below_val)
end Kernel.Der.Decide

-- FILE Whitefoot.DerivationProof.Choice
theorem Kernel.Der.Order.foldl_keys :
    type_of% @Kernel.Der.foldl_addTerm_keys := @Kernel.Der.foldl_addTerm_keys

namespace Kernel.Der.Order
theorem length_filter_le'_v0 {α : Type} (p : α → Bool) (l : List α) : (l.filter p).length ≤ l.length :=
  List.length_filter_le p l
end Kernel.Der.Order

-- FILE Whitefoot.TypeProof.Generated
theorem Kernel.L3.GeneratedProof.substituted_mem :
    type_of% @Kernel.L3.subst_member := @Kernel.L3.subst_member

section
namespace Kernel.L3.GeneratedProof
open Modules (DeclRef ModId Params)
theorem func_of_beq {k : Modules.DeclKind} (h : (k == .func) = true) : k = .func := by
  cases k <;> first | rfl | cases h
end Kernel.L3.GeneratedProof
end

-- FILE Whitefoot.TypeProof.FullTypes
section
namespace Kernel.L3.PartTypes
open Modules (Site TyW DeclRef DeclView)
theorem candidate_mem_v0 (x : Found) (xs acc : List Found)
    (mem : x ∈ xs.foldl (fun a y => if a.any (·.key == y.key) then a else a ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs :=
  by intros; apply @Kernel.from_candidates <;> assumption
end Kernel.L3.PartTypes
end

section
namespace Kernel.L3.PartTypes
open Modules (Site TyW DeclRef DeclView)
theorem candidate_mem_v1 (x : Found) (xs acc : List Found)
    (mem : x ∈ xs.foldl (fun a y => if a.any (·.key == y.key) then a else a ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs :=
  by intros; apply Kernel.from_candidates <;> assumption
end Kernel.L3.PartTypes
end

-- FILE Whitefoot.TypeProof.PartTypes
namespace Kernel.L3.PartTypes
export Kernel.L3.FullArguments (typeParts_append)
end Kernel.L3.PartTypes

-- FILE Whitefoot.TypeProof.ModuleLookups
theorem Kernel.L3.ModuleInput.iface_of :
    type_of% @Kernel.L3.Resolution.interface_file := @Kernel.L3.Resolution.interface_file

-- FILE Whitefoot.Modules.ResolutionProof
theorem Kernel.Modules.seen_inventory :
    type_of% @Kernel.Modules.visible_inventory := @Kernel.Modules.visible_inventory

-- FILE Whitefoot.TypeProof.Capabilities
theorem Kernel.Capabilities.rep_length :
    type_of% @Kernel.L3.PartTypes.capArgs_length := @Kernel.L3.PartTypes.capArgs_length

-- FILE Whitefoot.TypeProof.RootCycles
theorem Kernel.L3.RootCycles.ty_beq_self : type_of% @Kernel.L3.same_type := @Kernel.L3.same_type

theorem Kernel.L3.RootCycles.ty_beqList_self :
    type_of% @Kernel.L3.same_types := @Kernel.L3.same_types

-- FILE Whitefoot.TypeProof.ModuleTables
section
namespace Kernel.L3.ModuleTables
open FixedPoint (FieldParams)
theorem foldl_congr_v0 {α β : Type} {f g : α → β → α} {l : List β} (x : α)
    (h : ∀ acc, ∀ u ∈ l, f acc u = g acc u) : l.foldl f x = l.foldl g x :=
  by intros; apply @Kernel.L3.PartTypes.foldl_congr_mem <;> assumption
end Kernel.L3.ModuleTables
end

section
namespace Kernel.L3.ModuleTables
open FixedPoint (FieldParams)
theorem foldl_congr_v1 {α β : Type} {f g : α → β → α} {l : List β} (x : α)
    (h : ∀ acc, ∀ u ∈ l, f acc u = g acc u) : l.foldl f x = l.foldl g x :=
  by intros; apply Kernel.L3.PartTypes.foldl_congr_mem <;> assumption
end Kernel.L3.ModuleTables
end

-- FILE Whitefoot.TypeProof.InputInventory
theorem Kernel.L3.InputInventory.find?_congr' :
    type_of% @Kernel.EntryChange.find?_agree := @Kernel.EntryChange.find?_agree

theorem Kernel.L3.InputInventory.placeSumsList_eq_map :
    type_of% @Kernel.L3.FixedPoint.placesMap := @Kernel.L3.FixedPoint.placesMap

theorem Kernel.L3.InputInventory.flatMap_congr' :
    type_of% @Kernel.EntryChange.flatMap_agree := @Kernel.EntryChange.flatMap_agree

-- FILE Whitefoot.TypeProof.ScopeTypes
theorem Kernel.L3.Scope.ofIndexed :
    type_of% @Kernel.L3.BindingProjection.mem_of_indexed := @Kernel.L3.BindingProjection.mem_of_indexed

-- FILE Whitefoot.TypeProof.InputTyping
namespace Kernel.L3.InputTyping
export Kernel.EntryChange (stepMap post postBind sameBind bindPost)
export Kernel.L3.Scope (returnsIf mapM_mem opTypes)
export Kernel.TypingState (call_iff)
end Kernel.L3.InputTyping

theorem Kernel.L3.InputTyping.filterMap_congr_mem :
    type_of% @Kernel.EntryChange.filterMap_agree := @Kernel.EntryChange.filterMap_agree

-- FILE Whitefoot.TypeProof.InputTables
theorem Kernel.L3.ModuleInput.stdRoot_read :
    type_of% @Kernel.L3.PartTypes.stdRoot_read := @Kernel.L3.PartTypes.stdRoot_read

theorem Kernel.L3.ModuleInput.single_covered :
    type_of% @Kernel.L3.PartTypes.single_covered := @Kernel.L3.PartTypes.single_covered

-- FILE Whitefoot.TypeProof.InputFound
theorem Kernel.L3.ModuleInput.decls_file :
    type_of% @Kernel.L3.ModuleInput.mem_moduleDecls := @Kernel.L3.ModuleInput.mem_moduleDecls

theorem Kernel.L3.ModuleInput.retained_decls :
    type_of% @Kernel.L3.ModuleInput.retained_decl := @Kernel.L3.ModuleInput.retained_decl

theorem Kernel.L3.ModuleInput.domain_eq :
    type_of% @Kernel.Modules.domain_eq := @Kernel.Modules.domain_eq

theorem Kernel.L3.ModuleInput.home_registered :
    type_of% @Kernel.L3.Resolution.home_registered := @Kernel.L3.Resolution.home_registered

-- FILE Whitefoot.TypeProof.ElabProducts
theorem Kernel.L3.ModuleInput.execute :
    type_of% @Kernel.L3.BindingProjection.execute := @Kernel.L3.BindingProjection.execute

theorem Kernel.L3.ModuleInput.split_run :
    type_of% @Kernel.L3.BindingProjection.split_run := @Kernel.L3.BindingProjection.split_run

theorem Kernel.L3.ModuleInput.scopeOf_decl :
    type_of% @Kernel.L3.FullArguments.scopeOf_decl := @Kernel.L3.FullArguments.scopeOf_decl

-- FILE Whitefoot.TypeProof.InputScopes
theorem Kernel.L3.ModuleInput.sortBy_mem :
    type_of% @Kernel.L3.Resolution.sortBy_mem := @Kernel.L3.Resolution.sortBy_mem

theorem Kernel.L3.ModuleInput.first_interface :
    type_of% @Kernel.L3.Resolution.first_interface := @Kernel.L3.Resolution.first_interface

theorem Kernel.L3.ModuleInput.interface_head :
    type_of% @Kernel.L3.Resolution.interface_head := @Kernel.L3.Resolution.interface_head

theorem Kernel.L3.ModuleInput.insertBy_mem :
    type_of% @Kernel.L3.Resolution.insertBy_mem := @Kernel.L3.Resolution.insertBy_mem

abbrev Kernel.L3.ModuleInput.Good := @Kernel.L3.ModuleInput.Kept

-- FILE Whitefoot.TypeProof.InputGroups
theorem Kernel.L3.ModuleInput.kind_eq : type_of% @Kernel.L3.declKind_eq := @Kernel.L3.declKind_eq

-- FILE Whitefoot.TypeProof.InputHeaders
theorem Kernel.L3.ModuleInput.lookup_some_mem :
    type_of% @Kernel.Modules.Selection.lookup_mem := @Kernel.Modules.Selection.lookup_mem

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclView DeclRef TyW Site RecordView)
open ModuleTables (Known)
open InputInventory (known_unit)
theorem const_accept {k : Modules.DeclKind} (h : (k == .constDecl) = true) : k = .constDecl := by
  cases k <;> first | rfl | exact absurd h (by decide)
end Kernel.L3.ModuleInput
end

-- FILE Whitefoot.TypeProof.InputExpand
abbrev Kernel.L3.ModuleInput.Base := @Kernel.L3.ModuleInput.InProgram

theorem Kernel.L3.ModuleInput.good_base :
    type_of% @Kernel.L3.ModuleInput.Kept.prog := @Kernel.L3.ModuleInput.Kept.prog

theorem Kernel.L3.ModuleInput.scope_decl :
    type_of% @Kernel.L3.FullArguments.scopeOf_decl := @Kernel.L3.FullArguments.scopeOf_decl

theorem Kernel.L3.ModuleInput.mapM_toOption :
    type_of% @Kernel.L3.BindingProjection.mapM_toOption := @Kernel.L3.BindingProjection.mapM_toOption

-- FILE Whitefoot.TypeProof.ExpansionSteps
theorem Kernel.L3.ModuleInput.onto_l3 :
    type_of% @Kernel.EntryChange.readingL3 := @Kernel.EntryChange.readingL3

theorem Kernel.L3.ModuleInput.onto_pr :
    type_of% @Kernel.EntryChange.readingPr := @Kernel.EntryChange.readingPr

abbrev Kernel.L3.ModuleInput.onto := @Kernel.EntryChange.reading

theorem Kernel.L3.ModuleInput.readStd :
    type_of% @Kernel.L3.PartTypes.stdRoot_read := @Kernel.L3.PartTypes.stdRoot_read

theorem Kernel.L3.ModuleInput.onto_d :
    type_of% @Kernel.EntryChange.readingD := @Kernel.EntryChange.readingD

theorem Kernel.L3.ModuleInput.constSteps_cons :
    type_of% @Kernel.L3.PartTypes.constSteps_cons := @Kernel.L3.PartTypes.constSteps_cons

theorem Kernel.L3.ModuleInput.onto_p :
    type_of% @Kernel.EntryChange.readingP := @Kernel.EntryChange.readingP

theorem Kernel.L3.ModuleInput.onto_m :
    type_of% @Kernel.EntryChange.readingM := @Kernel.EntryChange.readingM

theorem Kernel.L3.ModuleInput.onto_f :
    type_of% @Kernel.EntryChange.readingF := @Kernel.EntryChange.readingF

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView Generic)
theorem single_name_covered_v0 {f : FileId} {r : Modules.RecordView} {u : NameUse}
    (h : u.path.single?.isSome = true) : SourceRecord.roleCovered f r u = true :=
  by intros; apply @Kernel.L3.PartTypes.single_covered <;> assumption
end Kernel.L3.ModuleInput
end

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView Generic)
theorem single_name_covered_v1 {f : FileId} {r : Modules.RecordView} {u : NameUse}
    (h : u.path.single?.isSome = true) : SourceRecord.roleCovered f r u = true :=
  by intros; apply Kernel.L3.PartTypes.single_covered <;> assumption
end Kernel.L3.ModuleInput
end

-- FILE Whitefoot.TypeProof.ExpansionReads
theorem Kernel.L3.ModuleInput.append_eq :
    type_of% @Kernel.EntryChange.append_agree := @Kernel.EntryChange.append_agree

-- FILE Whitefoot.TypeProof.ReaderTransport
theorem Kernel.L3.ModuleInput.scope_binding :
    type_of% @Kernel.L3.FullArguments.scopeOf_decl := @Kernel.L3.FullArguments.scopeOf_decl

-- FILE Whitefoot.TypeProof.ExpansionRuns
theorem Kernel.L3.ModuleInput.options_ok :
    type_of% @Kernel.L3.BindingProjection.mapM_toOption := @Kernel.L3.BindingProjection.mapM_toOption

-- FILE Whitefoot.TypeProof.InputParams
theorem Kernel.L3.ModuleInput.paramsInList_eq :
    type_of% @Kernel.L3.paramsInList_eq := @Kernel.L3.paramsInList_eq

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open FixedPoint (FieldParams)
open PartTypes (header_types)
theorem read_view_decls_v0 {p : Modules.Program} (hs : SourceFormat p) (m : ModId) (x : FileId) {d : DeclView}
    (h : d ∈ ((read p m).program.view x).decls) : d ∈ (p.view x).decls :=
  by intros; apply @Kernel.L3.ModuleInput.view_sub <;> assumption
end Kernel.L3.ModuleInput
end

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open FixedPoint (FieldParams)
open PartTypes (header_types)
theorem read_view_decls_v1 {p : Modules.Program} (hs : SourceFormat p) (m : ModId) (x : FileId) {d : DeclView}
    (h : d ∈ ((read p m).program.view x).decls) : d ∈ (p.view x).decls :=
  by intros; apply Kernel.L3.ModuleInput.view_sub <;> assumption
end Kernel.L3.ModuleInput
end

-- FILE Whitefoot.TypeProof.InputNominals
theorem Kernel.L3.ModuleInput.filterMap_congr' :
    type_of% @Kernel.EntryChange.filterMap_agree := @Kernel.EntryChange.filterMap_agree

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclView)
open ModuleTables (Known)
theorem filter_flatMap'_v0 {α β : Type} (L : List α) (G : α → List β) (P : β → Bool) :
    (L.flatMap G).filter P = L.flatMap fun a => (G a).filter P :=
  List.filter_flatMap ..
end Kernel.L3.ModuleInput
end

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclView)
open ModuleTables (Known)
theorem filter_flatMap'_v1 {α β : Type} (L : List α) (G : α → List β) (P : β → Bool) :
    (L.flatMap G).filter P = L.flatMap fun a => (G a).filter P :=
  by rw [List.filter_flatMap]
end Kernel.L3.ModuleInput
end

-- FILE Whitefoot.TypeProof.ModuleEnvironments
section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView CVTok)
theorem iface_decls_own {p : Modules.Program} {n : ModId} {x : FileId × DeclView} (hx : x ∈ interfaceDecls p n) :
    x ∈ moduleDecls p n := by
  unfold interfaceDecls Modules.inventory at hx
  exact (List.mem_filter.mp (List.mem_filter.mp hx).1).1
end Kernel.L3.ModuleInput
end

-- FILE Whitefoot.TypeProof.InputConstSlots
theorem Kernel.L3.ModuleInput.idx_mem :
    type_of% @Kernel.L3.BindingProjection.mem_of_indexed := @Kernel.L3.BindingProjection.mem_of_indexed

theorem Kernel.L3.ModuleInput.indexed_map :
    type_of% @Kernel.EntryChange.indexedMap := @Kernel.EntryChange.indexedMap

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView Generic)
theorem zip_map_right'_v0 {α β : Type} (g : α → β) :
    ∀ (ns : List Nat) (l : List α), ns.zip (l.map g) = (ns.zip l).map fun x => (x.1, g x.2) :=
  by intros; exact List.zip_map_right ..
end Kernel.L3.ModuleInput
end

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView Generic)
theorem zip_map_right'_v1 {α β : Type} (g : α → β) :
    ∀ (ns : List Nat) (l : List α), ns.zip (l.map g) = (ns.zip l).map fun x => (x.1, g x.2) :=
  by intros; rw [List.zip_map_right]; rfl
end Kernel.L3.ModuleInput
end

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView Generic)
theorem zip_map_right'_v2 {α β : Type} (g : α → β) :
    ∀ (ns : List Nat) (l : List α), ns.zip (l.map g) = (ns.zip l).map fun x => (x.1, g x.2) :=
  by simp [List.zip_map_right]
end Kernel.L3.ModuleInput
end

-- FILE Whitefoot.TypeProof.RootBoundary
theorem Kernel.L3.RootValues.lexicalClass :
    type_of% @Kernel.L3.Scope.function_kind := @Kernel.L3.Scope.function_kind

-- FILE Whitefoot.TypeProof.InputQuestionReads
theorem Kernel.L3.InputTyping.append_congr :
    type_of% @Kernel.EntryChange.append_agree := @Kernel.EntryChange.append_agree

-- FILE Whitefoot.TypeProof.CycleSearch
namespace Kernel.L3.LayoutSearch.CycleSearch
theorem head_mem_v0 {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l :=
  List.mem_of_head? h
end Kernel.L3.LayoutSearch.CycleSearch

namespace Kernel.L3.LayoutSearch.CycleSearch
theorem head_mem_v1 {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l :=
  List.mem_of_mem_head? h
end Kernel.L3.LayoutSearch.CycleSearch

namespace Kernel.L3.LayoutSearch.CycleSearch
theorem head_mem_v2 {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l :=
  List.mem_of_head?_eq_some h
end Kernel.L3.LayoutSearch.CycleSearch

-- FILE Whitefoot.TypeProof.CycleReports
namespace Kernel.L3.LayoutReports
export Kernel.EntryChange (filterMap_agree)
end Kernel.L3.LayoutReports

theorem Kernel.L3.LayoutReports.step_child :
    type_of% @Kernel.L3.LayoutSearch.CycleSearch.step_mem := @Kernel.L3.LayoutSearch.CycleSearch.step_mem

-- FILE Whitefoot.TypeProof.InputOrder
theorem Kernel.L3.ModuleInput.nodup_map_inj :
    type_of% @Kernel.nodup_map_of_inj := @Kernel.nodup_map_of_inj

theorem Kernel.L3.ModuleInput.flatMap_congr' :
    type_of% @Kernel.EntryChange.flatMap_agree := @Kernel.EntryChange.flatMap_agree

-- FILE Whitefoot.TypeProof.RecursionReads
theorem Kernel.L3.ModuleInput.referent_onto :
    type_of% @Kernel.L3.ModuleInput.referentItems_onto := @Kernel.L3.ModuleInput.referentItems_onto

-- FILE Whitefoot.TypeProof.ApplicationHeaders
theorem Kernel.L3.ApplicationReports.function_kind :
    type_of% @Kernel.L3.Scope.function_kind := @Kernel.L3.Scope.function_kind

theorem Kernel.L3.ApplicationReports.pureResult :
    type_of% @Kernel.L3.Selection.pure_result := @Kernel.L3.Selection.pure_result

-- FILE Whitefoot.TypeProof.ArgumentParamScopes
namespace Kernel.L3
export Kernel.L3.GeneratedProof (constant_mem)
end Kernel.L3

theorem Kernel.L3.findIdx_lt :
    type_of% @Kernel.L3.ArgumentExpansion.index_lt := @Kernel.L3.ArgumentExpansion.index_lt

-- FILE Whitefoot.TypeProof.ArgumentFunctionKinds
namespace Kernel.L3
export Kernel.L3.ApplicationReports (forwards_free)
end Kernel.L3

theorem Kernel.L3.split_items : type_of% @Kernel.L3.splitExpansion := @Kernel.L3.splitExpansion

theorem Kernel.L3.substList_kinds :
    type_of% @Kernel.L3.substituteList_kinds := @Kernel.L3.substituteList_kinds

-- FILE Whitefoot.TypeProof.ArgumentTypes
theorem Kernel.L3.Subterm.trans :
    type_of% @Kernel.L3.GeneratedProof.trans := @Kernel.L3.GeneratedProof.trans

-- FILE Whitefoot.TypeProof.BoundaryGroups
namespace Kernel.L3
export Kernel.Modules (visible_inventory)
end Kernel.L3

theorem Kernel.L3.kind_of_beq : type_of% @Kernel.L3.declKind_eq := @Kernel.L3.declKind_eq

theorem Kernel.L3.domain_of_contains :
    type_of% @Kernel.L3.ModuleInput.single_contains := @Kernel.L3.ModuleInput.single_contains

theorem Kernel.L3.domain_of_beq : type_of% @Kernel.Modules.domain_eq := @Kernel.Modules.domain_eq

theorem Kernel.L3.redeclared_none :
    type_of% @Kernel.TypingState.noRedeclaration := @Kernel.TypingState.noRedeclaration

theorem Kernel.L3.aliasDecl_lookup :
    type_of% @Kernel.L3.ModuleInput.aliasDecl_lookupIn := @Kernel.L3.ModuleInput.aliasDecl_lookupIn

-- FILE Whitefoot.TypeProof.RootFields
namespace Kernel.L3.RootFields
export Kernel.L3.RootArguments (formal_exists)
end Kernel.L3.RootFields

theorem Kernel.L3.RootFields.record_of :
    type_of% @Kernel.L3.ModuleInput.mem_moduleDecls := @Kernel.L3.ModuleInput.mem_moduleDecls

section
namespace Kernel.L3.RootFields
open Modules (DeclView FieldView FileId ModId Site TyW WTok DeclRef)
open PartTypes
theorem substitute_exists_v0 {sc : NameScope} {xs : List Argument}
    (kinds : xs.map Argument.kind = header sc) (a : Argument) (proj : Projectable sc a) :
    ∃ b, substitute xs a = some b :=
  by intros; apply @Kernel.L3.RootArguments.substitute_exists <;> assumption
end Kernel.L3.RootFields
end

section
namespace Kernel.L3.RootFields
open Modules (DeclView FieldView FileId ModId Site TyW WTok DeclRef)
open PartTypes
theorem substitute_exists_v1 {sc : NameScope} {xs : List Argument}
    (kinds : xs.map Argument.kind = header sc) (a : Argument) (proj : Projectable sc a) :
    ∃ b, substitute xs a = some b :=
  by intros; apply Kernel.L3.RootArguments.substitute_exists <;> assumption
end Kernel.L3.RootFields
end

-- FILE Whitefoot.TypeProof.ConstsTraced
theorem Kernel.L3.Traced.scope_decl' :
    type_of% @Kernel.L3.FullArguments.scopeOf_decl := @Kernel.L3.FullArguments.scopeOf_decl

theorem Kernel.L3.Traced.fn_generic :
    type_of% @Kernel.L3.Resolution.formal_ok := @Kernel.L3.Resolution.formal_ok

theorem Kernel.L3.Traced.const_generic :
    type_of% @Kernel.L3.Resolution.generic_const_ok := @Kernel.L3.Resolution.generic_const_ok

section
namespace Kernel.L3.Traced
open Modules (DeclView TyW WTok Site)
theorem band_left_v0 {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true_iff.mp h).1
end Kernel.L3.Traced
end

section
namespace Kernel.L3.Traced
open Modules (DeclView TyW WTok Site)
theorem band_right_v0 {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true_iff.mp h).2
end Kernel.L3.Traced
end

section
namespace Kernel.L3.Traced
open Modules (DeclView TyW WTok Site)
theorem take_items_v0 : ∀ (ws : List TyW), (∀ w ∈ ws, SourceRecord.arguments 1 w = true) →
    takeItems (ws.flatten.length + 1) ws.length ws.flatten = some (ws, []) :=
  by intros; apply @Kernel.L3.ArgumentExpansion.Prefix.whole <;> assumption
end Kernel.L3.Traced
end

section
namespace Kernel.L3.Traced
open Modules (DeclView TyW WTok Site)
theorem take_items_v1 : ∀ (ws : List TyW), (∀ w ∈ ws, SourceRecord.arguments 1 w = true) →
    takeItems (ws.flatten.length + 1) ws.length ws.flatten = some (ws, []) :=
  by intros; apply Kernel.L3.ArgumentExpansion.Prefix.whole <;> assumption
end Kernel.L3.Traced
end

-- FILE Whitefoot.TypeProof.BoundaryRoots
theorem Kernel.L3.root_header : type_of% @Kernel.L3.header_at := @Kernel.L3.header_at

-- FILE Whitefoot.TypeProof.ConstExpansions
namespace Kernel.L3
export Kernel.L3.RootArguments (takeItems_zero)
end Kernel.L3

-- FILE Whitefoot.TypeProof.ConstReceivers
theorem Kernel.L3.ConstReceivers.replayed :
    type_of% @Kernel.L3.ArgumentExpansion.replay_at := @Kernel.L3.ArgumentExpansion.replay_at

section
namespace Kernel.L3.ConstReceivers
open Modules (Params ModId FileId DeclView Program DeclRef Target Site TyW WTok)
open ArgumentExpansion (Slice)
open ArgumentExpansion.Prefix (children)
open ApplicationReports (InRecord)
theorem present_v0 {p : Program} (src : SourceFormat p) (n : ModId) {a : DeclView} (reg : p.isRegistered n = true)
    (mem : a ∈ (p.view n.interfaceFile).decls) : n.interfaceFile ∈ p.recordsOf n :=
  by intros; apply @Kernel.L3.ModuleInput.interface_recorded <;> assumption
end Kernel.L3.ConstReceivers
end

section
namespace Kernel.L3.ConstReceivers
open Modules (Params ModId FileId DeclView Program DeclRef Target Site TyW WTok)
open ArgumentExpansion (Slice)
open ArgumentExpansion.Prefix (children)
open ApplicationReports (InRecord)
theorem present_v1 {p : Program} (src : SourceFormat p) (n : ModId) {a : DeclView} (reg : p.isRegistered n = true)
    (mem : a ∈ (p.view n.interfaceFile).decls) : n.interfaceFile ∈ p.recordsOf n :=
  by intros; apply Kernel.L3.ModuleInput.interface_recorded <;> assumption
end Kernel.L3.ConstReceivers
end

-- FILE Whitefoot.TypeProof.RootProjection
namespace Kernel.L3.RootValues
export Kernel.L3.RootArguments (substitute_exists)
end Kernel.L3.RootValues

-- FILE Whitefoot.TypeProof.Views
section
namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyRef substTok substTy foldOperands)
theorem list_closed_v0 {sc : NameScope} (xs : List Argument) (h : fullList sc [] xs = true) : closedArgs xs = true :=
  by intros; apply @Kernel.L3.RootArguments.fullList_closed <;> assumption
end Kernel.L3.ViewProof
end

section
namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyRef substTok substTy foldOperands)
theorem list_closed_v1 {sc : NameScope} (xs : List Argument) (h : fullList sc [] xs = true) : closedArgs xs = true :=
  by intros; apply Kernel.L3.RootArguments.fullList_closed <;> assumption
end Kernel.L3.ViewProof
end

section
namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyRef substTok substTy foldOperands)
theorem full_closed_v0 {sc : NameScope} (a : Argument) (h : fullArgument sc [] a = true) : a.closed = true :=
  by intros; apply @Kernel.L3.RootArguments.full_closed <;> assumption
end Kernel.L3.ViewProof
end

section
namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyRef substTok substTy foldOperands)
theorem full_closed_v1 {sc : NameScope} (a : Argument) (h : fullArgument sc [] a = true) : a.closed = true :=
  by intros; apply Kernel.L3.RootArguments.full_closed <;> assumption
end Kernel.L3.ViewProof
end

-- FILE Whitefoot.TypeProof.ExpansionLimit
namespace Kernel.L3.ExpansionLimit
export Kernel.L3 (walkEnd)
end Kernel.L3.ExpansionLimit

-- FILE Whitefoot.TypeProof.ExpansionCover
namespace Kernel.L3.ExpansionLimit
export Kernel.L3 (substituteList_kinds)
export Kernel.L3.Selection (substitute_kind actual_image)
end Kernel.L3.ExpansionLimit

-- FILE Whitefoot.TypeProof.RootInstances
theorem Kernel.L3.RootInstances.findSomeNone :
    type_of% @Kernel.L3.noQuestion := @Kernel.L3.noQuestion

namespace Kernel
instance {C P Ty : Type} [Code C P] [DecidableEq Ty] : Coe (RowContext C P Ty) (RowRun C P Ty) := ⟨RowContext.toRowRun⟩
example {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) : LawfulCells d.R.tc := RowEditAccess.lawful d
end Kernel
