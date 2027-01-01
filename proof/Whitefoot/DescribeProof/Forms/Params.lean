module

public import Whitefoot.ReadTreesProof
public import Whitefoot.DescribeProof.Forms.Edges

/-!
# The names of a function's parameters (part L8, #2025)

A root of the state stands for a reference's referent where its name ends as
`referentName` writes it (`referentBinding`), and the machine keeps a displaced
value in a slot of its own (`displacedName`). No parameter has such a name:
each keeps the identifier its declaration writes, so it is written in
lowercase letters, digits and `_` (`params_own`). The other names of a scope
end with a position (`Forms/Scopes.lean`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

export ReadTrees (shapes_node shapes_kids shapes_kid kid_of_kids)
open ReadTrees (param_shaped params_kid)

/-- A name that is no referent's root and not the slot of a displaced value. -/
def OwnName (x : String) : Prop := referentBinding x = none ∧ x ≠ displacedName

theorem own_of_chars {x : String} (h : ∀ c ∈ x.toList, c ≠ '^' ∧ c ≠ '$' ∧ c ≠ '!') : OwnName x := by
  constructor
  · unfold referentBinding
    split
    · rename_i rest eq
      have mem : '^' ∈ x.toList := List.mem_reverse.1 (by rw [eq]; exact List.mem_cons_self)
      exact absurd rfl (h _ mem).1
    · exact constantOfRoot_unmarked fun mem => (h _ mem).2.2 rfl
  · intro eq
    have mem : '$' ∈ x.toList := by
      rw [eq]
      decide +kernel
    exact absurd rfl (h _ mem).2.1

theorem own_binder (x : String) (pos : SPos) : OwnName (binderName x pos) := by
  refine ⟨binder_own x pos, fun eq => ?_⟩
  have mem : '@' ∈ displacedName.toList := by
    rw [← eq]
    unfold binderName
    rw [String.toList_append, String.toList_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by decide +kernel))
  exact absurd mem (by decide +kernel)

/-! ## The text of an identifier -/

theorem ascii_chars : ∀ (bs : Bytes) (s : String),
    (bs.foldl (fun s b => s.push (Char.ofNat b)) s).toList = s.toList ++ bs.map Char.ofNat
  | [], s => by simp
  | b :: bs, s => by
    rw [List.foldl_cons, ascii_chars bs]
    simp [String.toList_push]

theorem span_take (p : Nat → Bool) : ∀ bs : Bytes, ∀ b ∈ bs.take (spanWhile p bs), p b = true
  | [], _, h => by simp at h
  | b :: bs, x, h => by
    unfold spanWhile at h
    split at h
    · next yes =>
      rw [List.take_succ_cons] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact yes
      · exact span_take p bs x h
    · simp at h

theorem form_lower {pos b n : Nat} {rest : Bytes} (h : formAt pos (b :: rest) = .token .lower n) :
    isLowerByte b = true ∧ n = spanWhile isLowerCont rest + 1 := by
  simp only [formAt] at h
  cases len : utf8Length (b :: rest) with
  | none => rw [len] at h; cases h
  | some k =>
    rw [len] at h
    dsimp only at h
    by_cases c1 : k > 1
    · rw [ite_eq_left c1] at h; cases h
    rw [ite_eq_right c1] at h
    by_cases c2 : isControl b = true
    · rw [ite_eq_left c2] at h; cases h
    rw [ite_eq_right c2] at h
    by_cases c3 : (b == 0x2F && (rest.head? == some 0x2F || rest.head? == some 0x2A)) = true
    · rw [ite_eq_left c3] at h; cases h
    rw [ite_eq_right c3] at h
    by_cases c4 : (b == 0x20) = true
    · rw [ite_eq_left c4] at h; cases h
    rw [ite_eq_right c4] at h
    by_cases c5 : (b == 0x0A) = true
    · rw [ite_eq_left c5] at h; cases h
    rw [ite_eq_right c5] at h
    by_cases c6 : isLowerByte b = true
    · rw [ite_eq_left c6] at h
      cases mode : modeSuffix ((b :: rest).drop (spanWhile isLowerCont rest + 1)) with
      | some j => rw [mode] at h; cases h
      | none => rw [mode] at h; cases h; exact ⟨c6, rfl⟩
    rw [ite_eq_right c6] at h
    by_cases c7 : isUpperByte b = true
    · rw [ite_eq_left c7] at h
      cases h
    rw [ite_eq_right c7] at h
    by_cases c8 : (b == 0x40) = true
    · rw [ite_eq_left c8] at h
      cases rest with
      | nil => cases h
      | cons x xs =>
        dsimp only at h
        by_cases y : isLowerByte x = true
        · rw [ite_eq_left y] at h; cases h
        · rw [ite_eq_right y] at h; cases h
    rw [ite_eq_right c8] at h
    by_cases c9 : isDigitByte b = true
    · rw [ite_eq_left c9] at h; cases h
    rw [ite_eq_right c9] at h
    by_cases c10 : (b == 0x2D && (rest.head?.map isDigitByte |>.getD false)) = true
    · rw [ite_eq_left c10] at h
      cases rest <;> cases h
    rw [ite_eq_right c10] at h
    by_cases c11 : (b == 0x2B || b == 0x2A || b == 0x2F || b == 0x25 ||
        (b == 0x2D && rest.head? != some 0x3E)) = true
    · rw [ite_eq_left c11] at h; cases h
    rw [ite_eq_right c11] at h
    by_cases c12 : (b == 0x27 || b == 0x22) = true
    · rw [ite_eq_left c12] at h
      cases quoted : scanQuoted b pos (rest.length + 1) (pos + 1) rest with
      | defect => rw [quoted] at h; cases h
      | closed j =>
        rw [quoted] at h
        dsimp only at h
        by_cases y : (b == 0x27) = true
        · rw [ite_eq_left y] at h; cases h
        · rw [ite_eq_right y] at h; cases h
    rw [ite_eq_right c12] at h
    by_cases c13 : compoundPunct.contains (asciiText ((b :: rest).take 2)) = true
    · rw [ite_eq_left c13] at h; cases h
    rw [ite_eq_right c13] at h
    by_cases c14 : (b == 0x21) = true
    · rw [ite_eq_left c14] at h; cases h
    rw [ite_eq_right c14] at h
    by_cases c15 : singlePunct.contains (asciiText [b]) = true
    · rw [ite_eq_left c15] at h; cases h
    rw [ite_eq_right c15] at h
    cases h

/-- A lowercase word the lexer forms has only the characters of one. -/
theorem lower_text : ∀ (fuel pos : Nat) (bs : Bytes) (ts : List Tok), formTokens fuel pos bs = .ok ts →
    ∀ t ∈ ts, t.shape = .lower → ∃ xs, t.text = asciiText xs ∧ ∀ x ∈ xs, isLowerCont x = true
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
          obtain ⟨first, rfl⟩ := form_lower form
          refine ⟨_, rfl, fun x mem => ?_⟩
          rw [List.take_succ_cons] at mem
          rcases List.mem_cons.1 mem with rfl | mem
          · unfold isLowerCont
            rw [first]
            rfl
          · exact span_take _ _ x mem
        · exact lower_text fuel _ _ rest hr t later sh
      · cases h

theorem cont_char : ∀ b, b < 128 → isLowerCont b = true →
    Char.ofNat b ≠ '^' ∧ Char.ofNat b ≠ '$' ∧ Char.ofNat b ≠ '!' := by
  decide +kernel

theorem ident_own {t : Tok} (shaped : t.shaped = true) (ident : satisfies t .ident = true) : OwnName t.text := by
  have low : t.shape = .lower := by
    simp [satisfies] at ident
    exact ident.1
  unfold Tok.shaped at shaped
  split at shaped
  · rename_i u form
    obtain ⟨sh, text⟩ := Bool.and_eq_true_iff.1 shaped
    have sh : u.shape = t.shape := by simpa using sh
    have text : u.text = t.text := eq_of_beq text
    obtain ⟨xs, eq, chars⟩ := lower_text _ _ _ _ form u (List.mem_singleton.2 rfl) (sh.trans low)
    refine own_of_chars fun c mem => ?_
    rw [← text, eq] at mem
    unfold asciiText at mem
    rw [ascii_chars] at mem
    have mem : c ∈ xs.map Char.ofNat := by simpa using mem
    obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
    refine cont_char x ?_ (chars x there)
    have := chars x there
    simp [isLowerCont, isLowerByte, isDigitByte] at this
    omega
  · cases shaped

/-! ## The parameters of a derived function -/

theorem param_ident {ks : List Tree} (h : Shapes (.ref "param") [.node "param" ks]) :
    ∃ t rest, ks = .leaf t :: rest ∧ satisfies t .ident = true := by
  obtain ⟨p, hp, hk⟩ := shapes_kids h
  have begins : ((production? "param").all fun p => match p.rhs with
      | .seq (.term .ident :: _) => true
      | _ => false) = true := by decide +kernel
  rw [hp] at begins
  have begins : (match p.rhs with
      | .seq (.term .ident :: _) => true
      | _ => false) = true := begins
  split at begins
  · rename_i xs eq
    rw [eq] at hk
    cases hk with
    | seqCons a b =>
      cases a with
      | term sat => exact ⟨_, _, rfl, sat⟩
  · cases begins

theorem node_of_prod {n : Tree} {p : String} (named : p ≠ "") (h : n.prod = p) : ∃ ks, n = .node p ks := by
  cases n with
  | leaf t => exact absurd h.symm named
  | node q ks => exact ⟨ks, by rw [show q = p from h]⟩

/-- A function of a source read truly is read from a readable declaration. -/
theorem fn_derived {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    ∃ dks, readFn (.node "fn_decl" dks) = f ∧ (Tree.node "fn_decl" dks).Readable := by
  obtain ⟨d, hd, prod, rfl⟩ := reads.functions f hf
  obtain ⟨dks, rfl⟩ := node_of_prod (by decide) prod
  exact ⟨dks, rfl, reads.derived _ hd⟩

/-- No parameter of a function of a source read truly has a name the machine
or the states keep for something else. -/
theorem params_own {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    ∀ p ∈ f.params, OwnName p := by
  obtain ⟨dks, rfl, readable⟩ := fn_derived reads hf
  intro p hp
  have hp : p ∈ List.filterMap (fun p : Tree => (firstLeaf? p.kids).map Tok.text)
      (match dks.find? (fun k : Tree => k.prod == "param_list") with
        | some pl => pl.kids.filter (fun k : Tree => k.prod == "param")
        | none => []) := hp
  obtain ⟨node, mem, eq⟩ := List.mem_filterMap.1 hp
  cases found : dks.find? (fun k : Tree => k.prod == "param_list") with
  | none =>
    rw [found] at mem
    exact absurd mem List.not_mem_nil
  | some pl =>
    rw [found] at mem
    obtain ⟨mem, named⟩ := List.mem_filter.1 mem
    have list : (pl.prod == "param_list") = true := List.find?_some (p := fun k : Tree => k.prod == "param_list") found
    have list : pl.prod = "param_list" := eq_of_beq list
    have named : node.prod = "param" := eq_of_beq named
    obtain ⟨pks, rfl⟩ := node_of_prod (by decide) list
    obtain ⟨ks, rfl⟩ := node_of_prod (by decide) named
    have inside := List.mem_of_find?_eq_some found
    obtain ⟨t, rest, rfl, ident⟩ := param_ident (shapes_kid (shapes_kid readable.shapes inside) mem)
    have eq : t.text = p := Option.some.inj eq
    rw [← eq]
    exact ident_own (param_shaped (params_kid (params_kid readable.params inside) mem) List.mem_cons_self) ident

end FormsProof

end Kernel
