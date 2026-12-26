import Whitefoot.ReadRecords.TypesProof
import Whitefoot.ReadRecords.Clauses

/-!
# Clauses meet the source format (REL-1)

Each path a clause writes is one name or a use, in the domain its last name
selects.
-/

namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView STok Clause)
open L3.SourceRecord (covered signaturePaths)

theorem spelling_typeId (s : String) : isTypeSpelling s = Modules.isTypeId s := rfl

/-- The domain in which the source format looks for a path of a clause. -/
def pathDomain (q : Modules.Path) : Modules.Domain :=
  if isTypeSpelling (q.comps.getLast?.getD "") then .typeName else .callable

def PathsCovered (f : FileId) (r : RecordView) (ts : List STok) : Prop :=
  ∀ q, STok.path q ∈ ts → covered f r (pathDomain q) q = true

structure ClauseOk (f : FileId) (res : Got (List STok)) : Prop where
  fine : Fine f res.2
  paths : ∀ r, Within r res.2 → PathsCovered f r res.1

theorem clause_join {f : FileId} {rs : List (Got (List STok))} (h : ∀ x ∈ rs, ClauseOk f x) :
    ClauseOk f (rs.flatMap (·.1), Met.join (rs.map (·.2))) := by
  refine ⟨fine_join fun m hm => ?_, fun r hr q hq => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact (h y hy).fine
  · obtain ⟨y, hy, hq⟩ := List.mem_flatMap.mp hq
    exact (h y hy).paths r (within_join.mp hr _ (List.mem_map.mpr ⟨y, hy, rfl⟩)) q hq

/-- Tokens with no path. -/
theorem clause_plain {f : FileId} {ts : List STok} (h : ∀ q, STok.path q ∉ ts) : ClauseOk f (ts, {}) :=
  ⟨fine_empty f, fun _ _ q hq => absurd hq (h q)⟩

theorem clause_name (w : Where) (l : List String) (dom : Modules.Domain) (t : Tok) :
    ClauseOk w.file ([nameOrPath l t], nameMet w dom l t) := by
  unfold nameOrPath nameMet
  split
  · exact clause_plain (by simp)
  · refine ⟨nameUse_fine w dom t, fun r _ q hq => ?_⟩
    cases List.mem_singleton.mp hq
    exact covered_single rfl

/-- A child is a formed token or a derived node. -/
theorem Good.below {n k : Tree} (h : Good n) (hk : k ∈ n.kids) : (∃ t, k = .leaf t) ∨ Good k := by
  obtain ⟨p, _, hs⟩ := h.derived
  rcases kid_of hs k hk with ⟨t, _, rfl, _⟩ | ⟨q, ks, rfl, _, s⟩
  · exact .inl ⟨t, rfl⟩
  · refine .inr ⟨s, fun x hx => h.tokens x ?_⟩
    cases n with
    | leaf => cases hk
    | node _ kids => exact mem_tokensList.mpr ⟨_, hk, hx⟩

theorem getLast_concat {q : Modules.Path} {s : String} (h : q.comps.getLast? = some s) :
    pathDomain q = if Modules.isTypeId s then .typeName else .callable := by
  unfold pathDomain
  rw [h, Option.getD_some, spelling_typeId]

theorem parts_length {k : Tree} {x : Tok} {ns : List Tok} (h : (ns ++ [x]).length = 1) : ns = [] := by
  simpa using h

/-- The head of a callee's tokens. -/
theorem callee_head {w : Where} {c : CalleeParts} (p : Parts c) (b : Binders) (args : Got (List STok))
    (ha : ClauseOk w.file args) :
    ClauseOk w.file (calleeTokens b c args.1,
      (if (c.pack.isNone && c.names.length == 1 && c.names.all fun t => b.callables.contains t.text) then {}
        else c.lookup w) ++ args.2) := by
  constructor
  · refine Fine.append ?_ ha.fine
    split
    · exact fine_empty _
    · exact lookup_fine w c false
  · intro r hr q hq
    obtain ⟨hl, hb⟩ := within_append.mp hr
    unfold calleeTokens at hq
    dsimp only at hq
    rw [List.cons_append] at hq
    rcases List.mem_cons.mp hq with e | hq
    · -- the head is the path the callee looks up, or one name
      have same : q = pathOf c.path := by
        split at e
        · rename_i t ht
          rw [ht]
          split at e
          · exact STok.path.inj e
          · unfold nameOrPath at e
            split at e
            · cases e
            · exact STok.path.inj e
        · exact STok.path.inj e
      subst same
      by_cases one : c.path.length = 1
      · obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp one
        rw [ht]
        exact covered_single rfl
      · have own : (c.pack.isNone && c.names.length == 1 && c.names.all fun t => b.callables.contains t.text) = false := by
          cases hp : c.pack with
          | some _ => rfl
          | none =>
            have : c.path = c.names := by simp [CalleeParts.path, hp]
            rw [this] at one
            simp [one]
        rw [own] at hl
        have cov := p.coversCall (w := w) (r := r) hl
        have dom : pathDomain (pathOf c.path) = if c.pack.isSome then .typeName else .callable := by
          cases p with
          | @group k x pk _ _ name word front _ =>
            have hp : c.path = c.names ++ [x] := by simp [CalleeParts.path, pk, name]
            rw [hp, getLast_concat (front_last front), word.typeId, pk]
            rfl
          | @function pre x pk hm names front word =>
            have hp : c.path = pre ++ [x] := by simp [CalleeParts.path, pk, names]
            rw [hp, getLast_concat (front_last front), word.notTypeId, pk]
            rfl
          | @operation x pk hm names _ =>
            exact absurd (by simp [CalleeParts.path, pk, names]) one
        rw [dom]
        exact cov
    · rcases List.mem_append.mp hq with hq | hq
      · exact ha.paths r hb q hq
      · obtain ⟨m, _, hq⟩ := List.mem_flatMap.mp hq
        simp at hq

theorem clauseAt_ok : ∀ (fuel : Nat) (w : Where) (b : Binders) (n : Tree), ((∃ t, n = .leaf t) ∨ Good n) →
    n.size ≤ fuel → ClauseOk w.file (clauseAt fuel w b n)
  | fuel, w, b, .leaf t, _, _ => by
    cases fuel <;> (simp only [clauseAt]; exact clause_plain (by simp))
  | 0, _, _, .node _ _, _, sz => by
    have := size_pos' (.node _ _)
    omega
  | fuel + 1, w, b, .node p kids, h, sz => by
    have h : Good (.node p kids) := by
      rcases h with ⟨_, no⟩ | h
      · cases no
      · exact h
    have sub : ∀ k ∈ kids, ClauseOk w.file (clauseAt fuel w b k) := by
      intro k hk
      have := kid_size (n := .node p kids) hk
      exact clauseAt_ok fuel w b k (h.below hk) (by omega)
    have named : ∀ (t : Terminal) (g : Tok → STok) (met : Tok → Met), (∀ x, ClauseOk w.file ([g x], met x)) →
        ∀ x ∈ kids.map (fun
          | .leaf x => if satisfies x t then ([g x], met x) else ([.lit x.text], {})
          | k => clauseAt fuel w b k), ClauseOk w.file x := by
      intro t g met hg x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      cases k with
      | leaf y =>
        dsimp only
        split
        · exact hg y
        · exact clause_plain (by simp)
      | node q ls => exact sub _ hk
    rw [clauseAt]
    dsimp only
    split
    · exact clause_join (named _ _ _ (clause_name w _ _))
    split
    · exact clause_join (named _ _ _ fun x => clause_plain (by simp))
    split
    · rename_i hp
      have hp : p = "fieldbind" := by simpa using hp
      obtain ⟨ks, e, s⟩ := h.open (q := "fieldbind") hp (e := .seq [.term .ident, k ":", .term .ident]) (by decide +kernel)
      obtain ⟨x, b1, e1, _, h1⟩ := seq_term s
      obtain ⟨c, b2, e2, _, h2⟩ := seq_term h1
      obtain ⟨y, b3, e3, _, h3⟩ := seq_term h2
      cases inv_seqNil h3
      have lv : leaves (.node p kids) = [x, c, y] := by rw [e, e1, e2, e3]; rfl
      rw [lv]
      exact clause_plain (by simp)
    split
    · rename_i hp
      have hp : p = "callee" := by simpa using hp
      obtain ⟨parts, below⟩ := callee_parts h hp
      refine callee_head parts b (_, _) (clause_join fun x hx => ?_)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hl)
      obtain ⟨good, _, sg⟩ := below g hg
      have f := good.childIn ht
      have := f.size
      exact clauseAt_ok fuel w b t (.inr f.good) (by omega)
    split
    · rename_i hp
      have hp : p = "type_path" := by simpa using hp
      obtain ⟨pre, x, nm, front, wx⟩ := type_path_names h hp
      rw [nm]
      refine ⟨pathUse_fine w _ _ rfl, fun r hr q hq => ?_⟩
      cases List.mem_singleton.mp hq
      rw [getLast_concat (front_last front), wx.typeId]
      exact pathUse_covered rfl hr
    split
    · exact clause_join (named _ _ _ (clause_name w _ _))
    · exact clause_join fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact sub k hk

theorem readRelation_ok {w : Where} {b : Binders} {n : Tree} (h : (∃ t, n = .leaf t) ∨ Good n) :
    ClauseOk w.file (readRelation w b n) :=
  clauseAt_ok _ w b n h (by unfold steps; omega)

theorem readUses_ok {w : Where} {n : Tree} (h : (∃ t, n = .leaf t) ∨ Good n) : Fine w.file (readUses w n) :=
  (readRelation_ok (b := {}) h).fine

theorem clauseBody_ok {w : Where} {b : Binders} {n : Tree} (h : Good n) : ClauseOk w.file (clauseBody w b n) := by
  unfold clauseBody
  refine clause_join fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact readRelation_ok (h.below (List.mem_of_mem_drop (List.dropLast_subset _ hk)))

/-- The clauses of a contract block, and the uses of their paths. -/
structure ContractOk (f : FileId) (res : Got (List Clause)) : Prop where
  fine : Fine f res.2
  paths : ∀ r, Within r res.2 → PathsCovered f r (res.1.flatMap Clause.toks)

theorem readClause_ok {w : Where} {b : Binders} {n : Tree} (h : Good n)
    (hq : n.prod = "contract_define" ∨ n.prod = "requires_clause" ∨ n.prod = "ensures_clause") :
    ∃ v, (readClause w b n).1 = some v ∧ Fine w.file (readClause w b n).2 ∧ True ∧
      ∀ r, Within r (readClause w b n).2 → PathsCovered w.file r v.toks := by
  unfold readClause
  rcases hq with hq | hq | hq
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
    obtain ⟨e, he⟩ := h.has hq "relation" (by decide +kernel)
    have ok := readRelation_ok (w := w) (b := b) (.inr (h.child he).good)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx, he]
    exact ⟨_, rfl, ok.fine, trivial, fun r hr q hq => ok.paths r hr q (by simpa [Clause.toks] using hq)⟩
  · have ok := clauseBody_ok (w := w) (b := b) h
    simp only [hq, String.reduceBEq, ↓reduceIte]
    exact ⟨_, rfl, ok.fine, trivial, fun r hr q hq => ok.paths r hr q (by simpa [Clause.toks] using hq)⟩
  · have ok := clauseBody_ok (w := w) (b := b) h
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ok.fine, trivial, fun r hr q hq => ok.paths r hr q (by simpa [Clause.toks] using hq)⟩

theorem readContract_ok {w : Where} {b : Binders} {n : Tree} (h : Good n) :
    ContractOk w.file (readContract w b (child? n "contract_block")) := by
  cases hc : child? n "contract_block" with
  | none => exact ⟨fine_empty _, fun _ _ q hq => by cases hq⟩
  | some c =>
    have f := h.child hc
    unfold readContract
    dsimp only
    have all := gather_all (f := w.file) (read := readClause { w with role := .contract }
        { b with values := b.values ++ ((c.kids.filter (·.prod != "")).filter (·.prod == "contract_define")).filterMap
          fun c => (leaf? c .ident).map (·.text) }) (ns := c.kids.filter (·.prod != "")) (P := fun _ => True)
      (C := fun r v => PathsCovered w.file r v.toks) (by
        intro k hk
        obtain ⟨mem, ne⟩ := List.mem_filter.mp hk
        have ne : k.prod ≠ "" := by simpa using ne
        have among := f.good.among f.prod mem ne ["contract_define", "requires_clause", "ensures_clause"] (by decide +kernel)
        exact readClause_ok (w := { w with role := .contract }) (f.good.kid mem ne) (by simpa using among))
    refine ⟨all.1, fun r hr q hq => ?_⟩
    obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp hq
    exact all.2.2 r hr v hv q hq

theorem signature_paths {f : FileId} {r : RecordView} {row : List STok} {cs : List Clause}
    (hr : PathsCovered f r row) (hc : PathsCovered f r (cs.flatMap Clause.toks)) :
    signaturePaths f r row cs = true := by
  unfold signaturePaths
  rw [List.all_eq_true]
  intro t ht
  split
  · rename_i q
    rcases List.mem_append.mp ht with ht | ht
    · exact hr q ht
    · exact hc q ht
  · rfl

end Kernel.ReadRecords
