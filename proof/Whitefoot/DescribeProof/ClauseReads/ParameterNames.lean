import Whitefoot.DescribeStatements
import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.RenderInverseTree
import Whitefoot.TypeProof.BoundaryNames

/-!
# A parameter's name is no referent's (part L8)

A state names the referent of the reference parameter `x` by `x^`
(`referentBinding`), and an arrival places every other root at the activation's
own binding. A parameter's name is an IDENT of the function's declaration, and
an IDENT holds lower-case letters, digits and `_` alone [FORM-3], so it is such
a root (`parameter_own`).
-/

namespace Kernel

namespace ClauseReads

/-! ## The text of an IDENT -/

private theorem span_all (p : Nat → Bool) : ∀ l : Bytes, ∀ b ∈ l.take (spanWhile p l), p b = true
  | [], b, h => by simp [spanWhile] at h
  | a :: l, b, h => by
    unfold spanWhile at h
    split at h
    · rename_i good
      rw [List.take_succ_cons] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact good
      · exact span_all p l b h
    · simp at h

private theorem lower_text : ∀ (fuel pos : Nat) (bs : Bytes) (ts : List Tok), formTokens fuel pos bs = .ok ts →
    ∀ t ∈ ts, t.shape = .lower → ∃ w : Bytes, t.text = asciiText w ∧ ∀ b ∈ w, isLowerCont b = true
  | _, _, [], ts, h => by
    intro t ht
    simp only [formTokens] at h
    cases h
    cases ht
  | 0, _, _ :: _, _, h => by simp [formTokens] at h
  | fuel + 1, pos, b :: bs, ts, h => by
    intro t ht sh
    simp only [formTokens] at h
    split at h
    · cases h
    · split at h
      · cases h
        cases ht
      · exact lower_text fuel _ _ ts h t ht sh
    · rename_i shape n form
      split at h
      · rename_i rest hr
        cases h
        rcases List.mem_cons.mp ht with rfl | later
        · have sh : shape = .lower := sh
          subst sh
          have first := ((L3.form_word form).2.1 rfl).1
          have view := RenderInv.formAt_view pos b bs
          rw [form] at view
          cases view
          refine ⟨_, rfl, fun c hc => ?_⟩
          rw [List.take_succ_cons] at hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simp [isLowerCont, first]
          · exact span_all _ _ c hc
        · exact lower_text fuel _ _ rest hr t later sh
      · cases h

private theorem no_caret : ∀ b, b < 128 → isLowerCont b = true → Char.ofNat b ≠ '^' := by decide +kernel

private theorem ident_own {t : Tok} (shaped : t.shaped = true) (is : satisfies t .ident = true) :
    referentBinding t.text = none := by
  have sh : t.shape = .lower := by
    simp [satisfies] at is
    exact is.1
  unfold Tok.shaped at shaped
  split at shaped
  · rename_i u form
    simp only [Bool.and_eq_true, beq_iff_eq] at shaped
    obtain ⟨w, text, all⟩ := lower_text _ _ _ _ form u (List.mem_singleton.mpr rfl) (shaped.1.trans sh)
    rw [← shaped.2]
    unfold referentBinding
    split
    · rename_i rest reversed
      exfalso
      have mem : '^' ∈ u.text.toList := List.mem_reverse.mp (by rw [reversed]; exact List.mem_cons_self)
      rw [text, RenderInv.asciiText_toList] at mem
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
      have low := all b hb
      have lt : b < 128 := by
        simp only [isLowerCont, isLowerByte, isDigitByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at low
        omega
      exact no_caret b lt low eq
    · rfl
  · cases shaped

/-! ## The parameters of a derivation -/

private theorem shapes_each {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    ∀ n ∈ ns, (∃ t, n = .leaf t) ∨ Shapes (.ref n.prod) [n] := by
  induction h with
  | term _ => exact fun n hn => .inl ⟨_, List.mem_singleton.mp hn⟩
  | ref hp hs _ =>
    intro n hn
    rw [List.mem_singleton.mp hn]
    exact .inr (.ref hp hs)
  | seqNil => exact fun n hn => by cases hn
  | seqCons _ _ a b => exact fun n hn => (List.mem_append.mp hn).elim (a n) (b n)
  | alt _ _ ih => exact ih
  | optNone => exact fun n hn => by cases hn
  | optSome _ ih => exact ih
  | starNil => exact fun n hn => by cases hn
  | starCons _ _ a b => exact fun n hn => (List.mem_append.mp hn).elim (a n) (b n)
  | plus _ _ a b => exact fun n hn => (List.mem_append.mp hn).elim (a n) (b n)

private theorem kid_shaped {n k : Tree} (h : Shapes (.ref n.prod) [n]) (hk : k ∈ n.kids) (inner : ∀ t, k ≠ .leaf t) :
    Shapes (.ref k.prod) [k] := by
  obtain ⟨p, kids, _, eq, each⟩ := RenderInv.shapes_ref_inv h
  have same : n.kids = kids := congrArg Tree.kids (List.singleton_inj.mp eq)
  rw [same] at hk
  rcases shapes_each each k hk with ⟨t, eq⟩ | h
  · exact absurd eq (inner t)
  · exact h

private theorem kid_tokens {n k : Tree} (hk : k ∈ n.kids) {t : Tok} (ht : t ∈ k.tokens) : t ∈ n.tokens := by
  cases n with
  | leaf => simp [Tree.kids] at hk
  | node p ks =>
    rw [RenderInv.tokens_node]
    exact RenderInv.mem_tokensList hk ht

private theorem no_leaf {n : Tree} {p : String} (is : n.prod = p) (named : p ≠ "") (t : Tok) : n ≠ .leaf t := by
  rintro rfl
  exact named is.symm

private def startsIdent : Ebnf → Bool
  | .seq (.term .ident :: _) => true
  | _ => false

private theorem startsIdent_eq {e : Ebnf} (h : startsIdent e = true) : ∃ xs, e = .seq (.term .ident :: xs) := by
  unfold startsIdent at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

private theorem prod_param : ∃ p, production? "param" = some p ∧ ∃ xs, p.rhs = .seq (.term .ident :: xs) := by
  have h : (production? "param").any (fun p => startsIdent p.rhs) = true := by decide +kernel
  cases hp : production? "param" with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, startsIdent_eq h⟩

private theorem param_first {n : Tree} (h : Shapes (.ref n.prod) [n]) (is : n.prod = "param") :
    ∃ t rest, n.kids = .leaf t :: rest ∧ satisfies t .ident = true := by
  rw [is] at h
  obtain ⟨p, kids, hp, eq, inner⟩ := RenderInv.shapes_ref_inv h
  obtain ⟨q, hq, xs, rhs⟩ := prod_param
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  rw [rhs] at inner
  obtain ⟨a, b, split_, first, _⟩ := RenderInv.shapes_seq_cons_inv inner
  have same : n.kids = kids := congrArg Tree.kids (List.singleton_inj.mp eq)
  cases first with
  | term sat => exact ⟨_, b, same.trans split_, sat⟩

variable {R : Reader} {src : SourceProgram}

/-- **A parameter's name is no referent's**: an arrival places it at the
activation's own binding. -/
theorem parameter_own (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {x : String}
    (hx : x ∈ f.params) : referentBinding x = none := by
  obtain ⟨d, hd, kind, rfl⟩ := reads.functions f hf
  obtain ⟨rk, bs, tree, toks, derived, item, hi, hdi⟩ := reads.derived d hd
  obtain ⟨all, flat, der⟩ := RenderInv.judgeRecord_derived derived
  obtain ⟨shapes, tokens⟩ := (recognitionExact _ toks).1 (RenderInv.start_isSome rk) tree der
  have top : Shapes (.ref tree.prod) [tree] := by
    obtain ⟨p, kids, hp, eq, inner⟩ := RenderInv.shapes_ref_inv shapes
    rw [List.singleton_inj.mp eq]
    exact .ref hp inner
  have shaped : ∀ t ∈ tree.tokens, t.shaped = true := fun t ht =>
    (RenderInv.judged_tokens lexShaped all t (by rw [flat, ← tokens]; exact ht)).1
  have atItem := kid_shaped top hi fun t eq => by
    rw [eq] at hdi
    simp [Tree.kids] at hdi
  have atDecl := kid_shaped atItem hdi (no_leaf kind (by decide))
  unfold readFn at hx
  dsimp only at hx
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hx
  split at hp
  · rename_i pl found
    have listed := List.mem_of_find?_eq_some found
    have named : pl.prod = "param_list" := by simpa using List.find?_some found
    obtain ⟨hp, is⟩ := List.mem_filter.mp hp
    have is : p.prod = "param" := eq_of_beq is
    have atList := kid_shaped atDecl listed (no_leaf named (by decide))
    have atParam := kid_shaped atList hp (no_leaf is (by decide))
    obtain ⟨t, rest, kids, sat⟩ := param_first atParam is
    rw [kids] at eq
    simp only [firstLeaf?, Option.map_some, Option.some.injEq] at eq
    subst eq
    have inside : t ∈ p.tokens :=
      kid_tokens (k := .leaf t) (by rw [kids]; exact List.mem_cons_self) (by simp [Tree.tokens])
    exact ident_own (shaped t (kid_tokens hi (kid_tokens hdi (kid_tokens listed (kid_tokens hp inside))))) sat
  · cases hp

end ClauseReads
end Kernel
