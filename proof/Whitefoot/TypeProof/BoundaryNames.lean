module

import all Init.Data.String.Defs
public import Whitefoot.TypeProof.BoundaryDecode
public import Whitefoot.TypeProof.BoundaryGroups
public import Whitefoot.TypeProof.BoundaryRoots
public import Whitefoot.TypeProof.ArgumentHeads
public import Whitefoot.TypeProof.ModuleInputCompose
public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.ModuleFields
public import Whitefoot.TypeProof.ForwardedTokens

/-! # The names of an interface declaration and of its definition (#1671)

MOD-15 compares two headers token by token, each name by the identity it has
in its own record or by the position of the generic binder it names. This file
reads one normalized type, const or function name back into what the lookups
of chapter 6 find for it, so that two names with one image select one
declaration, one binder position, one constant or one function in the two
scopes.
`BoundaryScopes.lean` computes from these results and states the theorems.

The first half is about one declaration (`Side`): what its header's binders
are, that no alias and no declaration of its module takes a binder's spelling,
and which image each name has (`TypeImage`, `ConstImage`, `FnImage`). The
second half compares the images of two declarations of one module
(`names_apart`, `consts_same`, `types_same`, `functions_same`). Only this file
takes an identity text apart. -/

@[expose] public section


namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Generic Target WTok TyW NTok CTerm ConstW)

/-! ## The first letter of a name token -/

private theorem ascii_append : ∀ (bs : Bytes) (s : String),
    (bs.foldl (fun s b => s.push (Char.ofNat b)) s).toList = s.toList ++ bs.map Char.ofNat
  | [], s => by simp
  | b :: bs, s => by
    rw [List.foldl_cons, ascii_append bs]
    simp [String.toList_push]

private theorem ascii_cons (b : Nat) (bs : Bytes) :
    (asciiText (b :: bs)).toList = Char.ofNat b :: bs.map Char.ofNat := by
  unfold asciiText
  rw [ascii_append]
  simp

/-- A word token starts with a byte of its case. -/
theorem form_word {pos b n : Nat} {rest : Bytes} {sh : Kernel.Shape}
    (h : formAt pos (b :: rest) = .token sh n) :
    (sh = .upper → isUpperByte b = true ∧ ∃ k, n = k + 1) ∧
      (sh = .lower → isLowerByte b = true ∧ n = spanWhile isLowerCont rest + 1) ∧
      (sh = .opname → isLowerByte b = true ∧ ∃ k, n = k + 1) := by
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
      | some j => rw [mode] at h; cases h; exact ⟨nofun, nofun, fun _ => ⟨c6, _, Nat.add_right_comm _ 1 j⟩⟩
      | none => rw [mode] at h; cases h; exact ⟨nofun, fun _ => ⟨c6, rfl⟩, nofun⟩
    rw [ite_eq_right c6] at h
    by_cases c7 : isUpperByte b = true
    · rw [ite_eq_left c7] at h
      cases h
      exact ⟨fun _ => ⟨c7, _, rfl⟩, nofun, nofun⟩
    rw [ite_eq_right c7] at h
    by_cases c8 : (b == 0x40) = true
    · rw [ite_eq_left c8] at h
      cases rest with
      | nil => cases h
      | cons x xs =>
        dsimp only at h
        by_cases y : isLowerByte x = true
        · rw [ite_eq_left y] at h; cases h; exact ⟨nofun, nofun, nofun⟩
        · rw [ite_eq_right y] at h; cases h
    rw [ite_eq_right c8] at h
    by_cases c9 : isDigitByte b = true
    · rw [ite_eq_left c9] at h; cases h; exact ⟨nofun, nofun, nofun⟩
    rw [ite_eq_right c9] at h
    by_cases c10 : (b == 0x2D && (rest.head?.map isDigitByte |>.getD false)) = true
    · rw [ite_eq_left c10] at h
      cases rest <;> cases h <;> exact ⟨nofun, nofun, nofun⟩
    rw [ite_eq_right c10] at h
    by_cases c11 : (b == 0x2B || b == 0x2A || b == 0x2F || b == 0x25 ||
        (b == 0x2D && rest.head? != some 0x3E)) = true
    · rw [ite_eq_left c11] at h; cases h; exact ⟨nofun, nofun, nofun⟩
    rw [ite_eq_right c11] at h
    by_cases c12 : (b == 0x27 || b == 0x22) = true
    · rw [ite_eq_left c12] at h
      cases quoted : scanQuoted b pos (rest.length + 1) (pos + 1) rest with
      | defect => rw [quoted] at h; cases h
      | closed j =>
        rw [quoted] at h
        dsimp only at h
        by_cases y : (b == 0x27) = true
        · rw [ite_eq_left y] at h; cases h; exact ⟨nofun, nofun, nofun⟩
        · rw [ite_eq_right y] at h; cases h; exact ⟨nofun, nofun, nofun⟩
    rw [ite_eq_right c12] at h
    by_cases c13 : compoundPunct.contains (asciiText ((b :: rest).take 2)) = true
    · rw [ite_eq_left c13] at h; cases h; exact ⟨nofun, nofun, nofun⟩
    rw [ite_eq_right c13] at h
    by_cases c14 : (b == 0x21) = true
    · rw [ite_eq_left c14] at h; cases h
    rw [ite_eq_right c14] at h
    by_cases c15 : singlePunct.contains (asciiText [b]) = true
    · rw [ite_eq_left c15] at h; cases h; exact ⟨nofun, nofun, nofun⟩
    rw [ite_eq_right c15] at h
    cases h

private theorem span_all (p : Nat → Bool) : ∀ bs : Bytes, ∀ x ∈ bs.take (spanWhile p bs), p x = true
  | [], x, h => by simp at h
  | b :: bs, x, h => by
    unfold spanWhile at h
    by_cases hb : p b = true
    · rw [ite_eq_left hb, List.take_succ_cons] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hb
      · exact span_all p bs x h
    · rw [ite_eq_right hb] at h
      simp at h

private theorem word_start : ∀ (fuel pos : Nat) (bs : Bytes) (ts : List Tok), formTokens fuel pos bs = .ok ts →
    ∀ t ∈ ts, ∀ _ : t.shape = .upper ∨ t.shape = .lower ∨ t.shape = .opname, ∃ b rest, t.text = asciiText (b :: rest) ∧
      (t.shape = .upper → isUpperByte b = true) ∧
      (t.shape = .lower → isLowerByte b = true ∧ ∀ x ∈ rest, isLowerCont x = true) ∧
      (t.shape = .opname → isLowerByte b = true)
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
      · exact word_start fuel _ _ ts h t ht sh
    · rename_i shape n form
      split at h
      · rename_i rest hr
        cases h
        rcases List.mem_cons.mp ht with rfl | later
        · have word := form_word form
          have pos' : ∃ k, n = k + 1 := by
            rcases sh with e | e | e
            · exact (word.1 e).2
            · exact ⟨_, (word.2.1 e).2⟩
            · exact (word.2.2 e).2
          obtain ⟨k, rfl⟩ := pos'
          refine ⟨b, bs.take k, by simp [List.take_succ_cons], fun e => (word.1 e).1,
            fun e => ⟨(word.2.1 e).1, ?_⟩, fun e => (word.2.2 e).1⟩
          have : k = spanWhile isLowerCont bs := Nat.succ.inj (word.2.1 e).2
          rw [this]
          exact span_all _ bs
        · exact word_start fuel _ _ rest hr t later sh
      · cases h

private theorem upper_char : ∀ b, b < 128 → isUpperByte b = true → (Char.ofNat b).isUpper = true := by
  decide +kernel

private theorem lower_char : ∀ b, b < 128 → isLowerByte b = true → Char.ofNat b ≠ '#' := by
  decide +kernel

private theorem token_word {roles : List Terminal} {n : String} (h : SourceRecord.token roles n = true) :
    ∃ t : Tok, t.text = n ∧ roles.any (satisfies t) = true ∧
      (t.shape = .upper ∨ t.shape = .lower ∨ t.shape = .opname → ∃ b rest, n = asciiText (b :: rest) ∧
        (t.shape = .upper → isUpperByte b = true) ∧
        (t.shape = .lower → isLowerByte b = true ∧ ∀ x ∈ rest, isLowerCont x = true) ∧
        (t.shape = .opname → isLowerByte b = true)) := by
  unfold SourceRecord.token at h
  split at h
  · rename_i t form
    obtain ⟨text, role⟩ := Bool.and_eq_true_iff.mp h
    have text' : t.text = n := eq_of_beq text
    refine ⟨t, text', role, fun sh => ?_⟩
    have := word_start _ _ _ _ form t (List.mem_singleton.mpr rfl) sh
    rwa [text'] at this
  · cases h

/-- A TYPEID starts with an uppercase letter. -/
theorem typeid_kind {n : String} (h : SourceRecord.token [.typeid] n = true) : Modules.isTypeId n = true := by
  obtain ⟨t, _, role, start⟩ := token_word h
  have sh : t.shape = .upper := by
    simpa [satisfies] using role
  obtain ⟨b, rest, text, up, _⟩ := start (.inl sh)
  have hb := up sh
  have lt : b < 128 := by
    simp only [isUpperByte, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  simp [Modules.isTypeId, text, ascii_cons, upper_char b lt hb]

/-- An IDENT does not start with the sign that starts the name of an
introduction's function parameter. -/
theorem ident_start {n : String} (h : SourceRecord.token [.ident] n = true) :
    ∃ c cs, n.toList = c :: cs ∧ c ≠ '#' := by
  obtain ⟨t, _, role, start⟩ := token_word h
  have sh : t.shape = .lower := by
    simp [satisfies] at role
    exact role.1
  obtain ⟨b, rest, text, _, low, _⟩ := start (.inr (.inl sh))
  have hb := (low sh).1
  have lt : b < 128 := by
    simp only [isLowerByte, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  exact ⟨_, _, by rw [text, ascii_cons], lower_char b lt hb⟩

private theorem cont_char : ∀ b, b < 128 → isLowerCont b = true → Char.ofNat b ≠ ':' := by
  decide +kernel

private theorem letter_char : ∀ b, b < 128 → (isUpperByte b || isLowerByte b) = true → Char.ofNat b ≠ '@' := by
  decide +kernel

/-- A written name starts with a letter. -/
theorem name_start {n : String} (h : SourceRecord.token [.ident, .typeid, .opname] n = true) :
    n.toList.head? ≠ some '@' := by
  obtain ⟨t, _, role, start⟩ := token_word h
  have sh : t.shape = .upper ∨ t.shape = .lower ∨ t.shape = .opname := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, satisfies, Bool.and_eq_true,
      beq_iff_eq] at role
    rcases role with e | e | e
    · exact .inr (.inl e.1)
    · exact .inl e
    · exact .inr (.inr e)
  obtain ⟨b, rest, text, up, low, op⟩ := start sh
  have hb : (isUpperByte b || isLowerByte b) = true := by
    rcases sh with e | e | e
    · rw [up e]; rfl
    · rw [(low e).1, Bool.or_true]
    · rw [op e, Bool.or_true]
  have lt : b < 128 := by
    simp only [isUpperByte, isLowerByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  rw [text, ascii_cons]
  intro e
  exact letter_char b lt hb (Option.some.inj e)

/-- An IDENT has no colon. -/
theorem ident_colon {n : String} (h : SourceRecord.token [.ident] n = true) : ':' ∉ n.toList := by
  obtain ⟨t, _, role, start⟩ := token_word h
  have sh : t.shape = .lower := by
    simp [satisfies] at role
    exact role.1
  obtain ⟨b, rest, text, _, low, _⟩ := start (.inr (.inl sh))
  obtain ⟨hb, hr⟩ := low sh
  have no : ∀ x, isLowerCont x = true → Char.ofNat x ≠ ':' := by
    intro x hx
    refine cont_char x ?_ hx
    simp only [isLowerCont, isLowerByte, isDigitByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hx
    omega
  rw [text, ascii_cons]
  intro m
  rcases List.mem_cons.mp m with e | m
  · exact no b (by simp [isLowerCont, hb]) e.symm
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp m
    exact no x (hr x hx) e

private theorem low_kind : ∀ b, b < 128 → isLowerByte b = true → (Char.ofNat b).isUpper = false := by
  decide +kernel

/-- A name token that starts with an uppercase letter is a TYPEID. -/
theorem typeid_of {n : String} (h : SourceRecord.token [.ident, .typeid, .opname] n = true)
    (up : Modules.isTypeId n = true) : SourceRecord.token [.typeid] n = true := by
  unfold SourceRecord.token at h ⊢
  split at h
  · rename_i u form
    obtain ⟨text, role⟩ := Bool.and_eq_true_iff.mp h
    have shu : u.shape = .upper := by
      have low : ∀ {b rest}, u.text = asciiText (b :: rest) → isLowerByte b = true → False := by
        intro b rest text' hb
        have lt : b < 128 := by
          simp only [isLowerByte, Bool.and_eq_true, decide_eq_true_eq] at hb
          omega
        rw [← eq_of_beq text] at up
        simp [Modules.isTypeId, text', ascii_cons, low_kind b lt hb] at up
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, satisfies, Bool.and_eq_true, beq_iff_eq] at role
      have first := word_start _ _ _ _ form u (List.mem_singleton.mpr rfl)
      rcases role with role | role | role
      · obtain ⟨b, rest, text', _, l, _⟩ := first (.inr (.inl role.1))
        exact (low text' (l role.1).1).elim
      · exact role
      · obtain ⟨b, rest, text', _, _, l⟩ := first (.inr (.inr role))
        exact (low text' (l role)).elim
    simp [text, satisfies, shu]
  · cases h

/-- A spelling that is no `functionBinder`. -/
def Unmarked (n : String) : Prop := n.toList.head? ≠ some '#'

theorem functionBinder_start (n : String) : (Modules.functionBinder n).toList.head? = some '#' := by
  unfold Modules.functionBinder
  rw [String.toList_append]
  rfl

theorem functionBinder_inj {n n' : String} (h : Modules.functionBinder n = Modules.functionBinder n') : n = n' :=
  (String.append_right_inj "#").mp h

theorem ident_unmarked {n : String} (h : SourceRecord.token [.ident] n = true) : Unmarked n := by
  obtain ⟨c, cs, e, ne⟩ := ident_start h
  unfold Unmarked
  rw [e]
  exact fun x => ne (Option.some.inj x)

theorem upper_unmarked {n : String} (h : Modules.isTypeId n = true) : Unmarked n := by
  intro e
  unfold Modules.isTypeId at h
  rw [e] at h
  exact absurd h (by decide)

private theorem name_unmarked {n : String} (h : SourceRecord.token [.typeid, .ident] n = true) : Unmarked n := by
  have parts : SourceRecord.token [.typeid] n = true ∨ SourceRecord.token [.ident] n = true := by
    unfold SourceRecord.token at h ⊢
    split at h
    · rename_i t form
      obtain ⟨text, role⟩ := Bool.and_eq_true_iff.mp h
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at role
      simp only [text, List.any_cons, List.any_nil, Bool.or_false, Bool.true_and]
      exact role
    · cases h
  rcases parts with t | t
  · exact upper_unmarked (typeid_kind t)
  · exact ident_unmarked t

private theorem primitiveTable_unmarked :
    primitiveTable.all (fun x => x.1.toList.head? != some '#') = true := by decide +kernel

private theorem concrete_unmarked {n : String} (h : concreteArg n = true) : Unmarked n := by
  intro e
  unfold concreteArg at h
  rcases Bool.or_eq_true_iff.mp h with digits | prim
  · have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp digits).1 '#' (List.mem_of_mem_head? e)
    exact absurd all (by decide)
  · unfold primTy at prim
    cases hf : primitiveTable.find? (·.1 == n) with
    | none => simp [hf] at prim
    | some x =>
      have hk : x.1 = n := by simpa using List.find?_some hf
      have plain := List.all_eq_true.mp primitiveTable_unmarked x (List.mem_of_find?_eq_some hf)
      rw [hk, e] at plain
      exact absurd plain (by decide)

/-! ## The identities of two sorts of target differ -/

private theorem decl_start (n : ModId) (nm : String) :
    ∃ cs, (Modules.declarationKey n nm).toList = ':' :: cs := by
  simp only [Modules.declarationKey, String.toList_append, show ":".toList = [':'] from rfl,
    List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private theorem prelude_start (s : String) : ∃ cs, ("prelude::" ++ s).toList = 'p' :: cs := by
  simp only [String.toList_append, show "prelude::".toList = 'p' :: "relude::".toList from by decide,
    List.cons_append]
  exact ⟨_, rfl⟩

theorem decl_ne_prelude (n : ModId) (nm s : String) : Modules.declarationKey n nm ≠ "prelude::" ++ s := by
  intro e
  obtain ⟨cs, h⟩ := decl_start n nm
  obtain ⟨cs', h'⟩ := prelude_start s
  rw [e, h'] at h
  simp at h

theorem decl_ne_upper {n : ModId} {nm s : String} (h : Modules.isTypeId s = true) :
    Modules.declarationKey n nm ≠ s := by
  rintro rfl
  obtain ⟨cs, e⟩ := decl_start n nm
  simp [Modules.isTypeId, e] at h

theorem prelude_ne_upper {t s : String} (h : Modules.isTypeId s = true) : "prelude::" ++ t ≠ s := by
  rintro rfl
  obtain ⟨cs, e⟩ := prelude_start t
  simp only [Modules.isTypeId, e, List.head?_cons] at h
  exact absurd h (by decide)

theorem prelude_inj {s t : String} (h : "prelude::" ++ s = "prelude::" ++ t) : s = t :=
  (String.append_right_inj "prelude::").mp h

/-- Two identities `Side.lower_identity` allows, of one text, are of one
declaration. -/
theorem lower_key {m k k' : ModId} {nm nm' id : String}
    (h : id = Modules.declarationKey k nm ∨ (id = "prelude::" ++ nm ∧ k = m))
    (h' : id = Modules.declarationKey k' nm' ∨ (id = "prelude::" ++ nm' ∧ k' = m)) : k = k' ∧ nm = nm' := by
  rcases h with x | ⟨x, own⟩ <;> rcases h' with y | ⟨y, own'⟩ <;> have e := x.symm.trans y
  · exact Names.key_injective e
  · exact absurd e (decl_ne_prelude _ _ _)
  · exact absurd e.symm (decl_ne_prelude _ _ _)
  · exact ⟨own.trans own'.symm, prelude_inj e⟩

/-! ## The names of a generic list -/

/-- One generic's names, each a type binder (`some true`), a const binder
(`some false`) or a function parameter's `functionBinder` (`none`). -/
def headerTag (g : Generic) : List (String × Option Bool) :=
  if g.kind == "interface" then g.binders.map fun b => (b, some (Modules.isTypeId b))
  else if g.kind == "fn" then [(Modules.functionBinder g.name, none)]
  else if g.kind == "const" then [(g.name, some false)]
  else [(g.name, some true)]

def headerTags (gs : List Generic) : List (String × Option Bool) := gs.flatMap headerTag

theorem typeGens_tags (s : Modules.Sig) : typeGens s = (headerTags s.generics).map Prod.fst := by
  unfold typeGens headerTags
  rw [List.map_flatMap]
  congr 1
  funext g
  unfold headerTag
  by_cases hi : (g.kind == "interface") = true
  · simp [hi, Function.comp_def]
  · by_cases hf : (g.kind == "fn") = true
    · simp [hi, hf]
    · by_cases hc : (g.kind == "const") = true <;> simp [hi, hf, hc]

/-- The form GRAM-2 gives a generic of each kind. -/
theorem generic_token {g : Generic} (h : SourceRecord.genericParam g = true) :
    (g.kind = "" ∧ SourceRecord.token [.typeid] g.name = true) ∨
      (g.kind = "const" ∧ SourceRecord.token [.ident] g.name = true) ∨
      (g.kind = "fn" ∧ SourceRecord.token [.ident] g.name = true) ∨
      (g.kind = "interface" ∧ ∀ b ∈ g.binders, Unmarked b) := by
  unfold SourceRecord.genericParam at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact .inl ⟨by assumption, h.1⟩
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inl ⟨by assumption, h.1⟩)
  · simp only [Bool.and_eq_true, and_assoc] at h
    exact .inr (.inr (.inl ⟨by assumption, h.1⟩))
  · simp only [Bool.and_eq_true, and_assoc] at h
    refine .inr (.inr (.inr ⟨by assumption, ?_⟩))
    intro b hb
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h.2.2.1 b (by simp_all)) with t | t
    · exact name_unmarked t
    · exact concrete_unmarked t
  · cases h

/-- A type binder's spelling is a TYPEID and a const binder's is none. -/
theorem tag_kind {g : Generic} (h : SourceRecord.genericParam g = true) :
    ∀ e ∈ headerTag g, (e.2 = none → e.1.toList.head? = some '#') ∧ ∀ v, e.2 = some v → Modules.isTypeId e.1 = v := by
  intro e he
  unfold headerTag at he
  rcases generic_token h with ⟨k, t⟩ | ⟨k, t⟩ | ⟨k, t⟩ | ⟨k, _⟩
  · simp [k] at he
    subst he
    exact ⟨fun x => (by cases x), fun v x => (by cases x; exact typeid_kind t)⟩
  · simp [k] at he
    subst he
    exact ⟨fun x => (by cases x), fun v x => (by cases x; exact ForwardedTokens.ident_kind t)⟩
  · simp [k] at he
    subst he
    exact ⟨fun _ => functionBinder_start _, fun v x => by cases x⟩
  · simp only [k, beq_self_eq_true, ↓reduceIte] at he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    exact ⟨fun x => (by cases x), fun v x => Option.some.inj x⟩

theorem tags_kind {d : DeclView} (shape : SourceRecord.shape d = true) (func : d.kind = .func) :
    ∀ e ∈ headerTags d.header.generics,
      (e.2 = none → e.1.toList.head? = some '#') ∧ ∀ v, e.2 = some v → Modules.isTypeId e.1 = v := by
  intro e he
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp he
  exact tag_kind (generic_shape shape func hg) e h

private theorem filter_binders (v : Bool) : ∀ bs : List String,
    ((bs.map fun b => (b, some (Modules.isTypeId b))).filter (·.2 == some v)).map Prod.fst =
      bs.filter (Modules.isTypeId · == v)
  | [] => rfl
  | b :: bs => by
    have ih := filter_binders v bs
    simp only [List.map_cons, List.filter_cons]
    cases h : Modules.isTypeId b <;> cases v <;> simp_all

theorem constBinders_tags (gs : List Generic) :
    constBinders gs = ((headerTags gs).filter (·.2 == some false)).map Prod.fst := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have split : constBinders (g :: gs) = constBinders [g] ++ constBinders gs := constBinders_append [g] gs
    have tags : headerTags (g :: gs) = headerTag g ++ headerTags gs := rfl
    rw [split, tags, List.filter_append, List.map_append, ← ih]
    congr 1
    unfold headerTag
    by_cases hi : (g.kind == "interface") = true
    · have k : g.kind = "interface" := eq_of_beq hi
      simp only [hi, ↓reduceIte, filter_binders]
      simp [constBinders, k]
    · have hi' : g.kind ≠ "interface" := by simpa using hi
      by_cases hf : (g.kind == "fn") = true
      · have k : g.kind = "fn" := eq_of_beq hf
        simp [constBinders, k]
      · have hf' : g.kind ≠ "fn" := by simpa using hf
        by_cases hc : g.kind = "const"
        · simp [constBinders, hc]
        · simp [constBinders, hi', hf', hc]

/-- The type binders are the names of one tag. -/
theorem typeBinders_tag {d : DeclView} (shape : SourceRecord.shape d = true) (func : d.kind = .func)
    {n : String} : n ∈ typeBinders d.header.generics ↔ (n, some true) ∈ headerTags d.header.generics := by
  unfold typeBinders headerTags
  simp only [List.mem_flatMap]
  refine exists_congr fun g => and_congr_right fun hg => ?_
  unfold headerTag
  rcases generic_token (generic_shape shape func hg) with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · simp [k]
  · simp [k]
  · simp [k]
  · simp only [k, beq_self_eq_true, ↓reduceIte, List.mem_filter, List.mem_map, Prod.mk.injEq,
      Option.some.injEq]
    constructor
    · rintro ⟨hb, up⟩
      exact ⟨n, hb, rfl, up⟩
    · rintro ⟨b, hb, rfl, up⟩
      exact ⟨hb, up⟩

theorem constBinders_tag {gs : List Generic} {n : String} :
    n ∈ constBinders gs ↔ (n, some false) ∈ headerTags gs := by
  rw [constBinders_tags]
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨mem, tag⟩ := List.mem_filter.mp he
    have : b = some false := by simpa using tag
    rwa [this] at mem
  · intro h
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

theorem indexOf_at {n : String} : ∀ {A : List (String × Option Bool)}, n ∈ A.map Prod.fst →
    ∃ v, A[Modules.indexOf n (A.map Prod.fst)]? = some (n, v)
  | [], h => by cases h
  | (a, v) :: A, h => by
    by_cases e : a = n
    · subst e
      exact ⟨v, by simp [Modules.indexOf]⟩
    · have tail : n ∈ A.map Prod.fst := by
        rcases List.mem_cons.mp h with x | x
        · exact absurd x.symm e
        · exact x
      obtain ⟨w, hw⟩ := indexOf_at tail
      exact ⟨w, by simp [Modules.indexOf, e, hw]⟩

/-! ## The binders among a declaration's locals -/

/-- Only the generic list declares type and const parameters. -/
theorem generic_local {d : DeclView} {x : Modules.LocalName} (mem : x ∈ d.localDecls)
    (sort : x.sort = .typeParam ∨ x.sort = .constParam) :
    x ∈ d.header.generics.flatMap (headerLocals d.site) := by
  obtain ⟨name, dom, k, pos, fld, site⟩ := x
  simp only [Modules.DeclView.localDecls, List.mem_append] at mem
  rcases mem with (((((gens | sigs) | ps) | rs) | defs) | body)
  · exact gens
  all_goals
    exfalso
    rcases sort with s | s <;> (change k = _ at s; subst s)
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    dsimp only at h
    cases sig : g.fnSig <;> simp [sig] at h
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    dsimp only at h
    cases sig : g.fnSig <;> simp [sig] at h
  · simp at ps
  · simp at ps
  · simp at rs
  · simp at rs
  · simp at defs
  · simp at defs
  · obtain ⟨⟨_, stmt⟩, _, h⟩ := List.mem_flatMap.mp body
    dsimp only at h
    generalize stmt.kind = k at h
    cases k <;> simp at h
    case loop label _ => cases label <;> simp at h
    case forLoop label _ _ _ _ => cases label <;> simp at h
    case matchS =>
      obtain ⟨arm, _, h⟩ := h
      cases eq : arm.head <;> simp [eq] at h
  · obtain ⟨⟨_, stmt⟩, _, h⟩ := List.mem_flatMap.mp body
    dsimp only at h
    generalize stmt.kind = k at h
    cases k <;> simp at h
    case loop label _ => cases label <;> simp at h
    case forLoop label _ _ _ _ => cases label <;> simp at h
    case matchS =>
      obtain ⟨arm, _, h⟩ := h
      cases eq : arm.head <;> simp [eq] at h

def tagSort (v : Bool) : Modules.LocalSort := if v then .typeParam else .constParam
def tagDomain (v : Bool) : Modules.Domain := if v then .typeName else .value

/-- A header's binders of a tag are its local declarations of that sort. -/
theorem tag_local (site : Modules.Site) (g : Generic) (n : String) (v : Bool) (dom : Modules.Domain) :
    headerLocal site n dom (tagSort v) ∈ headerLocals site g ↔
      (n, some v) ∈ headerTag g ∧ dom = tagDomain v := by
  unfold headerLocals headerTag headerLocal
  by_cases hi : (g.kind == "interface") = true
  · simp only [hi, ↓reduceIte, List.mem_map]
    constructor
    · rintro ⟨b, hb, e⟩
      cases t : Modules.isTypeId b <;> cases v <;>
        simp [Modules.groupBinder, t, tagSort] at e <;>
        exact ⟨⟨b, hb, by rw [← e.1, t]⟩, by simp [tagDomain, ← e.2]⟩
    · rintro ⟨⟨b, hb, e⟩, rfl⟩
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, t⟩ := e
      refine ⟨b, hb, ?_⟩
      cases v <;> simp [Modules.groupBinder, t, tagSort, tagDomain]
  · by_cases hc : (g.kind == "const") = true
    · have k : g.kind = "const" := eq_of_beq hc
      cases v <;> simp [k, tagSort, tagDomain]
    · by_cases hf : (g.kind == "fn") = true
      · have k : g.kind = "fn" := eq_of_beq hf
        cases v <;> simp [k, tagSort]
      · cases v <;> simp [hi, hc, hf, tagSort, tagDomain]

/-- What a header's binder is among TYPE-6's locals. -/
structure Binder (l : LocalDecl) (n : String) (v : Bool) : Prop where
  name : l.name = n
  cls : l.cls = if v then .genericType else .constGeneric
  sort : l.sort ≠ .result
  covers : ∀ stmts pt, l.region.covers stmts pt = true

theorem binder_of_local {d : DeclView} {l : LocalDecl} (mem : l ∈ localsOf d)
    (cls : l.cls = .genericType ∨ l.cls = .constGeneric) :
    ∃ v, (l.name, some v) ∈ headerTags d.header.generics ∧ Binder l l.name v := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  have clsEq := decl_cls x
  have nameEq : (Modules.LocalName.decl x).name = x.name := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  rw [clsEq] at cls
  have sort : x.sort = .typeParam ∨ x.sort = .constParam := by
    revert cls
    cases x.sort <;> decide
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp (generic_local hx sort)
  have form : ∃ n dom s, x = headerLocal d.site n dom s := by
    unfold headerLocals at h
    repeat' split at h
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact ⟨_, _, _, rfl⟩
    all_goals exact ⟨_, _, _, List.mem_singleton.mp h⟩
  obtain ⟨n, dom, s, rfl⟩ := form
  have read (v : Bool) (e : s = tagSort v) :
      ∃ v, ((Modules.LocalName.decl (headerLocal d.site n dom s)).name, some v) ∈ headerTags d.header.generics ∧
        Binder (Modules.LocalName.decl (headerLocal d.site n dom s))
          (Modules.LocalName.decl (headerLocal d.site n dom s)).name v := by
    subst e
    refine ⟨v, List.mem_flatMap.mpr ⟨g, hg, ?_⟩, ?_⟩
    · rw [nameEq]
      exact ((tag_local d.site g n v dom).mp h).1
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [clsEq]
        cases v <;> rfl
      · cases v <;> (intro e; cases e)
      · intro stmts pt
        cases v <;> cases pt <;> rfl
  rcases sort with e | e
  · exact read true e
  · exact read false e

theorem local_of_tag {d : DeclView} {n : String} {v : Bool}
    (h : (n, some v) ∈ headerTags d.header.generics) : ∃ l ∈ localsOf d, Binder l n v := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  have mem := (tag_local d.site g n v (tagDomain v)).mpr ⟨h, rfl⟩
  obtain ⟨rest, all⟩ := localDecls_prefix d
  refine ⟨Modules.LocalName.decl (headerLocal d.site n (tagDomain v) (tagSort v)), ?_, ?_⟩
  · unfold localsOf
    rw [all]
    exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, mem⟩), rfl⟩
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · cases v <;> rfl
    · cases v <;> (intro e; cases e)
    · intro stmts pt
      cases v <;> cases pt <;> rfl

/-- The local names MOD-4 reads hold the binders of every header (O5562). -/
theorem binder_recordLocal {r : Modules.RecordView} {d : DeclView} (mem : d ∈ r.decls) {n : String} {v : Bool}
    (h : (n, some v) ∈ headerTags d.header.generics) : (n, tagDomain v) ∈ r.locals := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  have loc := (tag_local d.site g n v (tagDomain v)).mpr ⟨h, rfl⟩
  obtain ⟨rest, all⟩ := localDecls_prefix d
  unfold Modules.RecordView.locals
  refine List.mem_flatMap.mpr ⟨d, mem, List.mem_filterMap.mpr
    ⟨headerLocal d.site n (tagDomain v) (tagSort v), ?_, ?_⟩⟩
  · rw [all]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, loc⟩)
  · cases v <;> rfl

/-! ## One declaration of an accepted module -/

/-- What the acceptance of its module gives a function declaration. -/
structure Side (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView) : Prop where
  record : f ∈ p.recordsOf m
  member : d ∈ (p.view f).decls
  listed : (f, d) ∈ moduleDecls p m
  func : d.kind = .func
  source : SourceFormat p
  inventory : type6Inventory pr l3 p m = []
  aliases : Modules.mod4 pr p m = []
  clean : ArgumentExpansion.Clean (NameScope.of pr l3 p m f d)

theorem side_of {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program} {u : Modules.BoundUnit}
    {m : ModId} {f : FileId} {d : DeclView} (pass : ModulesPass pr l3 sel p u) (unit : m ∈ p.unitModules)
    (mem : (f, d) ∈ moduleDecls p m) (func : d.kind = .func) : Side pr l3 p m f d := by
  have reports := (moduleReportSources pr l3 sel p u pass m unit).2
  exact ⟨recordOf_decl mem, decl_of_decl mem, mem, func, pass.source, reports.inventory, reports.aliases,
    ArgumentExpansion.clean (reports.declarations f d mem).arguments⟩

section OneSide

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

theorem Side.shape (S : Side pr l3 p m f d) : SourceRecord.shape d = true := S.source.shape f d S.member

theorem Side.once (S : Side pr l3 p m f d) : Modules.InventoryOnce p m :=
  inventoryConditionsGiveOnce pr l3 p m S.inventory

theorem Side.tags (S : Side pr l3 p m f d) : ∀ e ∈ headerTags d.header.generics,
    (e.2 = none → e.1.toList.head? = some '#') ∧ ∀ v, e.2 = some v → Modules.isTypeId e.1 = v :=
  tags_kind S.shape S.func

/-- Conditions 3 and 5 of TYPE-6 on a declaration's local name: no prelude
name and no declaration of the module competes with it. -/
theorem local_free (inventory : type6Inventory pr l3 p m = []) (listed : (f, d) ∈ moduleDecls p m)
    {l : LocalDecl} (mem : l ∈ localsOf d) (sort : l.sort ≠ .result) :
    preludeConflicts pr l3 l.name [l.cls] = [] ∧
      ∀ e ∈ (Modules.inventory p m).map (·.2), e.name = l.name →
        ∀ c ∈ kindClasses e.kind, competes c l.cls false = false := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  have ok := local_faults_nil inventory listed
  have cond : localCondition pr l3 d.stmts ((Modules.inventory p m).map (·.2)) (localsOf d) k l = none := by
    have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).2 (k, l) (indexed_iff.mpr hk)
    simpa using this
  have sort' : (l.sort == .result) = false := by simpa using sort
  unfold localCondition at cond
  try dsimp only at cond
  split at cond
  · contradiction
  split at cond
  · contradiction
  simp only [sort', Bool.false_eq_true, ↓reduceIte] at cond
  split at cond
  · contradiction
  rename_i none3
  split at cond
  · contradiction
  split at cond
  · contradiction
  rename_i none5
  refine ⟨none3, fun e he name c hc => ?_⟩
  unfold shadowed at none5
  have flat := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp none5).2 e
    (List.mem_filter.mpr ⟨he, by simpa using name⟩)
  have empty := List.map_eq_nil_iff.mp flat
  have := List.filter_eq_nil_iff.mp empty c hc
  simpa using this

theorem preludeConflicts_nil {name : String} {cs : List DeclClass} (h : preludeConflicts pr l3 name cs = []) :
    ∀ c ∈ cs, ∀ q ∈ prelClasses pr l3 name, competes c q false = false := by
  intro c hc q hq
  cases comp : competes c q false
  · rfl
  · exfalso
    unfold preludeConflicts at h
    have mem : (q, s!"prelude::{name}") ∈ (cs.flatMap fun c =>
        ((prelClasses pr l3 name).filter fun q => competes c q false).map fun q => (q, s!"prelude::{name}")) :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, comp⟩, rfl⟩⟩
    have sorted := (List.mem_mergeSort (le := fun a b => decide (a.1.domain.rank ≤ b.1.domain.rank))).mpr mem
    dsimp only at h
    rw [h] at sorted
    cases sorted

/-- No visible declaration of the module's nominal domain takes the spelling
of a header's type binder: TYPE-6 condition 5. -/
theorem Side.binder_inventory (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    {e : DeclView} (vis : e ∈ Modules.visibleDecls p m f) (name : e.name = n) : e.kind.domain ≠ .typeName := by
  intro dom
  obtain ⟨l, hl, b⟩ := local_of_tag ((typeBinders_tag S.shape S.func).mp hn)
  obtain ⟨g, inv⟩ := visible_inventory S.record vis
  have none := (local_free S.inventory S.listed hl b.sort).2 e (List.mem_map.mpr ⟨_, inv, rfl⟩)
    (name.trans b.name.symm)
  rw [b.cls] at none
  revert none dom
  cases e.kind <;> decide

/-- PRE-1's nominal types do not take it either: TYPE-6 condition 3. -/
theorem Side.binder_prelude (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics) :
    DeclClass.nominalType ∉ prelClasses pr l3 n := by
  intro mem
  obtain ⟨l, hl, b⟩ := local_of_tag ((typeBinders_tag S.shape S.func).mp hn)
  have none := preludeConflicts_nil (local_free S.inventory S.listed hl b.sort).1 l.cls List.mem_cons_self .nominalType
    (by rw [b.name]; exact mem)
  rw [b.cls] at none
  exact absurd none (by decide)

theorem aliasHome_module {a : Modules.AliasView} {n : ModId}
    (h : Modules.aliasHome p m a = some (n, .module)) : a.upper = false := by
  cases hu : a.upper
  · rfl
  · exfalso
    unfold Modules.aliasHome at h
    cases hr : p.recordRoot m a.path.root with
    | none => simp [hr] at h
    | some r =>
      simp only [hr, hu, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some, pure, guard] at h
      repeat' split at h
      all_goals first | (cases h; done) | (simp_all; done)

/-- An uppercase alias binds a name of the type domain [MOD-4]. -/
theorem aliasTarget_upper {a : Modules.AliasView} {t : Target} (up : a.upper = true)
    (h : Modules.aliasTarget p m f a = .target t) : t.domains = [.typeName] := by
  simp only [Modules.aliasTarget] at h
  split at h
  · split at h <;> cases h
  · rename_i n slot home
    split at h
    · cases h
    split at h
    · exact absurd (aliasHome_module home) (by rw [up]; decide)
    · simp only [up, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i e found
        cases h
        obtain ⟨dom, hd, hit⟩ := aliasDecl_lookup found
        obtain rfl := List.mem_singleton.mp hd
        simp [Target.domains, lookupIn_domain hit]
      · cases h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
          rfl
      · cases h

theorem Side.alias_clean (S : Side pr l3 p m f d) {a : Modules.AliasView} (mem : a ∈ (p.view f).aliases)
    {t : Target} (h : Modules.aliasTarget p m f a = .target t) :
    ∃ earlier, Modules.aliasCollision pr p m f earlier a t = none := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have each := List.flatMap_eq_nil_iff.mp S.aliases f S.record
  have one := List.filterMap_eq_nil_iff.mp each (i, a) (indexed_iff.mpr hi)
  simp only [h, Option.map_eq_none_iff] at one
  exact ⟨_, one⟩

/-- No alias of the record that binds a target takes the spelling of a
header's type binder: MOD-4's collision with a local declaration. -/
theorem Side.binder_alias (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    {a : Modules.AliasView} (mem : a ∈ (p.view f).aliases) (name : a.name = n) (t : Target) :
    Modules.aliasTarget p m f a ≠ .target t := by
  intro h
  have tag := (typeBinders_tag S.shape S.func).mp hn
  have up : a.upper = true := by
    have cls := S.source.aliases f a mem
    have ty : Modules.isTypeId n = true := (S.tags _ tag).2 true rfl
    unfold SourceRecord.aliasClass at cls
    rw [name, ty] at cls
    simpa using cls
  have doms := aliasTarget_upper up h
  obtain ⟨earlier, clean⟩ := S.alias_clean mem h
  have loc : ((p.view f).locals.any fun x => x.1 == a.name && t.domains.contains x.2) = true := by
    refine List.any_eq_true.mpr ⟨(n, .typeName), binder_recordLocal S.member tag, ?_⟩
    rw [doms, name]
    simp
    try rfl
  unfold Modules.aliasCollision at clean
  dsimp only at clean
  split at clean
  · cases clean
  split at clean
  · cases clean
  split at clean
  · cases clean
  · cases clean

end OneSide

/-! ## What a path resolves to -/

section Resolution

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

theorem single_eq {q : Modules.Path} {n : String} (h : q.single? = some n) : q = ⟨.here, [n]⟩ := by
  rcases q with ⟨root, comps⟩
  unfold Modules.Path.single? at h
  split at h <;> cases h
  rename_i hr hc
  change root = .here at hr
  change comps = [n] at hc
  rw [hr, hc]

theorem path_here (dom : Modules.Domain) (n : String) :
    Modules.resolvePath pr p m f dom ⟨.here, [n]⟩ = Modules.resolveName pr p m f dom n := rfl

theorem resolved_path (sc : NameScope) (q : Modules.Path) :
    PartTypes.resolved sc q = Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q := by
  unfold PartTypes.resolved
  cases h : q.single? with
  | none => rfl
  | some n => rw [single_eq h]; rfl

theorem visible_member {e : DeclView} (h : e ∈ Modules.visibleDecls p m f) : ∃ g, e ∈ (p.view g).decls := by
  unfold Modules.visibleDecls at h
  split at h
  · exact ⟨f, h⟩
  · obtain ⟨⟨g, e'⟩, hg, rfl⟩ := List.mem_map.mp h
    unfold Modules.inventory at hg
    exact ⟨g, decl_of_decl (List.mem_filter.mp hg).1⟩

theorem lookupIn_member {n : ModId} {nm : String} {dom : Modules.Domain} {e : DeclView}
    (h : Modules.lookupIn p m f n nm dom = some e) : ∃ g, e ∈ (p.view g).decls := by
  unfold Modules.lookupIn at h
  have mem := List.mem_of_find?_eq_some h
  split at mem
  · exact visible_member mem
  · exact ⟨_, mem⟩

/-- A declaration's name is a TYPEID exactly in the type domain. -/
theorem member_kind (src : SourceFormat p) {g : FileId} {e : DeclView} (h : e ∈ (p.view g).decls) :
    Modules.isTypeId e.name = true ↔ e.kind.domain = .typeName := by
  have cls := (Bool.and_eq_true_iff.mp (src.kinds g e h)).1
  unfold SourceRecord.nameClass at cls
  cases k : e.kind <;> simp only [k] at cls <;> simp_all [Modules.DeclKind.domain]

theorem lookupIn_kind (src : SourceFormat p) {n : ModId} {nm : String} {dom : Modules.Domain} {e : DeclView}
    (h : Modules.lookupIn p m f n nm dom = some e) : Modules.isTypeId nm = true ↔ dom = .typeName := by
  obtain ⟨g, mem⟩ := lookupIn_member h
  rw [← lookupIn_name h, ← lookupIn_domain h]
  exact member_kind src mem

theorem aliasTarget_no_prelude {a : Modules.AliasView} {nm : String} {dom : Modules.Domain} :
    Modules.aliasTarget p m f a ≠ .target (.prelude nm dom) := by
  intro h
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h

/-- A name that resolves to the prelude is no alias and no declaration the
record sees. -/
theorem resolveName_prelude {dom dm : Modules.Domain} {n nm : String}
    (h : Modules.resolveName pr p m f dom n = some (.prelude nm dm)) :
    nm = n ∧ dm = dom ∧ (p.view f).aliases.find? (·.name == n) = none ∧
      (Modules.visibleDecls p m f).find? (fun e => e.name == n && e.kind.domain == dom) = none ∧
      pr.prel.any (fun x => x.1 == n && x.2 == dom) = true := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h
      · cases h
        exact absurd ht aliasTarget_no_prelude
      · cases h
    · cases h
  · rename_i free
    split at h
    · cases h
    · rename_i none
      split at h
      · rename_i pre
        cases h
        exact ⟨rfl, rfl, free, none, pre⟩
      · cases h

theorem resolvePath_prelude {dom dm : Modules.Domain} {q : Modules.Path} {nm : String}
    (h : Modules.resolvePath pr p m f dom q = some (.prelude nm dm)) :
    ∃ n, q = ⟨.here, [n]⟩ ∧ Modules.resolveName pr p m f dom n = some (.prelude nm dm) := by
  unfold Modules.resolvePath at h
  split at h
  · obtain ⟨n, single, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨n, single_eq single, h⟩
  · split at h
    · split at h
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
        cases e
      · cases h
    · cases h

/-! ## What a lookup finds -/

theorem lookup_local {sc : NameScope} {u : NameUse} {l : LocalDecl} (dom : (u.domain == .label) = false)
    (h : lookup sc u = .ok (.local l)) :
    ∃ n, u.path.single? = some n ∧ l ∈ sc.locals ∧ l.name = n ∧ l.cls.domain = u.domain ∧ l.cls ∈ u.admits := by
  cases hs : u.path.single? with
  | none =>
    unfold lookup at h
    simp only [hs] at h
    split at h <;> cases h
    rename_i eq
    have here : Found.local l ∈ [Found.local l] := List.mem_cons_self
    rw [← eq] at here
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp here
    obtain ⟨_, _, e⟩ := List.mem_map.mp h
    cases e
  | some n =>
    have mem : Found.local l ∈ sc.candidates u := by
      rw [PartTypes.single_nonlabel dom hs h]
      exact List.mem_cons_self
    simp only [NameScope.candidates, hs] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    rcases List.mem_append.mp cand with loc | mod
    · obtain ⟨a, ha, e⟩ := List.mem_map.mp loc
      cases e
      obtain ⟨src, cond⟩ := List.mem_filter.mp ha
      simp only [Bool.and_eq_true, beq_iff_eq] at cond
      exact ⟨n, rfl, src, cond.1.1, cond.1.2, by simpa [Found.cls] using adm⟩
    · unfold moduleCandidates at mod
      have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
      rcases List.mem_append.mp orig with a | b
      · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp a
        obtain ⟨_, _, e⟩ := List.mem_map.mp h
        cases e
      · split at b
        · obtain ⟨_, _, e⟩ := List.mem_map.mp b
          cases e
        · obtain ⟨_, _, e⟩ := List.mem_map.mp b
          cases e
        · cases b

/-- A lexical lookup's target is what its path resolves to in one of the two
lexical domains. -/
theorem lexical_source {sc : NameScope} {u : NameUse} {t : Target} {c : DeclClass} (dom : u.domain = .lexical)
    (h : lookup sc u = .ok (.target t c)) :
    (∃ md, (md = .callable ∨ md = .value) ∧ Modules.resolvePath sc.pr sc.p sc.m sc.f md u.path = some t) ∧
      c ∈ targetClasses sc.pr sc.l3 t ∧ c ∈ u.admits := by
  cases hs : u.path.single? with
  | none =>
    unfold lookup at h
    simp only [hs, dom, NameDomain.moduleDomains] at h
    split at h <;> cases h
    rename_i eq
    have here : Found.target t c ∈ [Found.target t c] := List.mem_cons_self
    rw [← eq] at here
    obtain ⟨t', ht, h⟩ := List.mem_flatMap.mp here
    obtain ⟨c', hc, e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨md, hmd, res⟩ := List.mem_filterMap.mp ht
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
    exact ⟨⟨md, by simpa using hmd, res⟩, h1, by simpa using h2⟩
  | some n =>
    have mem : Found.target t c ∈ sc.candidates u := by
      rw [PartTypes.single_nonlabel (by rw [dom]; rfl) hs h]
      exact List.mem_cons_self
    simp only [NameScope.candidates, hs, dom] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    rcases List.mem_append.mp cand with loc | mod
    · obtain ⟨_, _, e⟩ := List.mem_map.mp loc
      cases e
    · simp only [moduleCandidates, NameDomain.moduleDomains, List.append_nil] at mod
      have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
      obtain ⟨t', ht, h⟩ := List.mem_flatMap.mp orig
      obtain ⟨c', hc, e⟩ := List.mem_map.mp h
      cases e
      obtain ⟨md, hmd, res⟩ := List.mem_filterMap.mp ht
      rw [single_eq hs]
      exact ⟨⟨md, by simpa using hmd, res⟩, (List.mem_filter.mp hc).1, by simpa [Found.cls] using adm⟩

/-- The prelude's nominal declarations have one class. -/
theorem prelClasses_nominal {n : String} {c : DeclClass} (h : c ∈ prelClasses pr l3 n)
    (dom : c.domain = .nominal) : c = .nominalType := by
  unfold prelClasses at h
  rcases List.mem_append.mp h with a | b
  · obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp a
    split at hx
    · split at hx <;> cases hx
      rfl
    · cases hx
      cases dom
    · cases hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp b
    have cond := (List.mem_filter.mp hx).2
    rw [dom] at cond
    simp at cond

/-- PRE-1's only lexical declarations are its functions. -/
theorem prelClasses_lexical {n : String} {c : DeclClass} (h : c ∈ prelClasses pr l3 n)
    (dom : c.domain = .lexical) :
    c = .function ∧ pr.prel.any (fun x => x.1 == n && x.2 == .callable) = true := by
  unfold prelClasses at h
  rcases List.mem_append.mp h with a | b
  · obtain ⟨x, mem, hx⟩ := List.mem_filterMap.mp a
    obtain ⟨mem, name⟩ := List.mem_filter.mp mem
    split at hx
    · split at hx <;> cases hx
      cases dom
    · rename_i callable
      cases hx
      refine ⟨rfl, List.any_eq_true.mpr ⟨x, mem, ?_⟩⟩
      rw [callable, name]
      rfl
    · cases hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp b
    have cond := (List.mem_filter.mp hx).2
    rw [dom] at cond
    simp at cond

/-! ## The identities a declaration's names have -/

/-- A header's type binder resolves to nothing of the module. -/
theorem Side.binder_resolve (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    (dom : Modules.Domain) :
    Modules.resolveName pr p m f dom n = none ∨ Modules.resolveName pr p m f dom n = some (.prelude n dom) := by
  have up : Modules.isTypeId n = true := (S.tags _ ((typeBinders_tag S.shape S.func).mp hn)).2 true rfl
  unfold Modules.resolveName
  cases ha : (p.view f).aliases.find? (·.name == n) with
  | some a =>
    left
    have name : a.name = n := by simpa using List.find?_some ha
    dsimp only
    cases ht : Modules.aliasTarget p m f a with
    | target t => exact absurd ht (S.binder_alias hn (List.mem_of_find?_eq_some ha) name t)
    | _ => rfl
  | none =>
    dsimp only
    cases hv : (Modules.visibleDecls p m f).find? (fun e => e.name == n && e.kind.domain == dom) with
    | some e =>
      exfalso
      have mem := List.mem_of_find?_eq_some hv
      have name : e.name = n := by
        have := List.find?_some hv
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
      obtain ⟨g, hg⟩ := visible_member mem
      exact S.binder_inventory hn mem name ((member_kind S.source hg).mp (by rw [name]; exact up))
    | none =>
      dsimp only
      split
      · exact .inr rfl
      · exact .inl rfl

/-- A type binder applied to arguments keeps its own spelling. -/
theorem Side.binder_identity (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics) :
    Modules.identity pr p m f ⟨.here, [n]⟩ = n ∨
      Modules.identity pr p m f ⟨.here, [n]⟩ = "prelude::" ++ n := by
  unfold Modules.identity
  simp only [path_here]
  rcases S.binder_resolve hn .typeName with a | a <;> rcases S.binder_resolve hn .callable with b | b <;>
    rcases S.binder_resolve hn .value with c | c <;> simp only [List.findSome?, a, b, c] <;>
    first
      | exact .inr rfl
      | exact .inl rfl

/-- The identity of a function's or a constant's name is its declaration's
key. Where `Params` lists the spelling for another domain of the prelude, it
is that text, and the declaration is then one of the module itself. -/
theorem Side.lower_identity (S : Side pr l3 p m f d) {q : Modules.Path} {k : ModId} {nm : String} {e : DeclView}
    {dom : Modules.Domain} (h : Modules.resolvePath pr p m f dom q = some (.decl (.decl k nm) e))
    (hd : dom = .callable ∨ (dom = .value ∧ q.root = .here)) :
    Modules.identity pr p m f q = Modules.declarationKey k nm ∨
      (Modules.identity pr p m f q = "prelude::" ++ nm ∧ k = m) := by
  obtain ⟨k', nm', e', hit⟩ := resolvePath_found h
  cases e'
  have lower : Modules.isTypeId nm = false := by
    cases t : Modules.isTypeId nm
    · rfl
    · have := (lookupIn_kind S.source hit).mp t
      subst this
      rcases hd with x | ⟨x, _⟩ <;> cases x
  have other (dom' : Modules.Domain) (ne : dom' ≠ dom)
      (hd' : dom' = .typeName ∨ (dom' = .callable ∧ q.root = .here)) :
      Modules.resolvePath pr p m f dom' q = none ∨
        (Modules.resolvePath pr p m f dom' q = some (.prelude nm dom') ∧ k = m) := by
    unfold Modules.resolvePath at h ⊢
    by_cases hr : (q.root == .here) = true
    · simp only [hr, ↓reduceIte] at h ⊢
      obtain ⟨name, single, _⟩ := Option.bind_eq_some_iff.mp h
      simp only [single, Option.bind_some] at h ⊢
      unfold Modules.resolveName at h ⊢
      cases ha : (p.view f).aliases.find? (·.name == name) with
      | some a =>
        left
        simp only [ha] at h ⊢
        cases ht : Modules.aliasTarget p m f a with
        | target t =>
          simp only [ht] at h ⊢
          split at h
          · rename_i has
            cases h
            split
            · rename_i has'
              exact absurd ((domain_of_contains has').symm.trans (domain_of_contains has)) ne
            · rfl
          · cases h
        | _ => rfl
      | none =>
        simp only [ha] at h ⊢
        split at h
        · rename_i e₁ hv
          cases h
          have mem := List.mem_of_find?_eq_some hv
          have at₁ := List.find?_some hv
          simp only [Bool.and_eq_true, beq_iff_eq] at at₁
          split
          · rename_i e₂ hv'
            exfalso
            have mem' := List.mem_of_find?_eq_some hv'
            have at₂ := List.find?_some hv'
            simp only [Bool.and_eq_true, beq_iff_eq] at at₂
            obtain ⟨g₁, i₁⟩ := visible_inventory S.record mem
            obtain ⟨g₂, i₂⟩ := visible_inventory S.record mem'
            have dom₁ := domain_of_beq at₁.2
            have dom₂ := domain_of_beq at₂.2
            have low (e : DeclView) (vis : e ∈ Modules.visibleDecls p m f) (name : e.name = nm) :
                e.kind.domain ≠ .typeName := by
              intro dom
              obtain ⟨g, hg⟩ := visible_member vis
              have := (member_kind S.source hg).mpr dom
              rw [name, lower] at this
              cases this
            have key : Names.key e = Names.key e₂ := by
              have k₁ : (e.kind.domain == .typeName) = false := by
                have := low e mem at₁.1
                cases x : e.kind.domain <;> first | rfl | exact absurd x this
              have k₂ : (e₂.kind.domain == .typeName) = false := by
                have := low e₂ mem' at₂.1
                cases x : e₂.kind.domain <;> first | rfl | exact absurd x this
              simp only [Names.key, at₁.1, at₂.1, k₁, k₂]
            have same := Names.unique (Names.keys S.inventory) i₁ i₂ key
            cases same
            exact ne (dom₂.symm.trans dom₁)
          · split
            · exact .inr ⟨rfl, rfl⟩
            · exact .inl rfl
        · split at h <;> cases h
    · have none : dom' = .typeName := by
        rcases hd' with x | ⟨_, x⟩
        · exact x
        · rw [x] at hr
          exact absurd rfl hr
      subst none
      left
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · split at h
        · rename_i may
          obtain ⟨_, _, e₁⟩ := Option.map_eq_some_iff.mp h
          cases e₁
          simp only [may, ↓reduceIte, Option.map_eq_none_iff]
          cases hl : Modules.lookupIn p m f k (q.comps.getLast?.getD "") .typeName with
          | none => rfl
          | some e₂ =>
            have := (lookupIn_kind S.source hl).mpr rfl
            rw [lower] at this
            cases this
        · cases h
      · cases h
  unfold Modules.identity
  rcases other .typeName (by rcases hd with x | ⟨x, _⟩ <;> rw [x] <;> decide) (.inl rfl) with t | ⟨t, own⟩
  · rcases hd with x | ⟨x, here⟩
    · subst x
      left
      simp only [List.findSome?, t, h]
      rfl
    · subst x
      rcases other .callable (by decide) (.inr ⟨rfl, here⟩) with c | ⟨c, own⟩
      · left
        simp only [List.findSome?, t, c, h]
        rfl
      · right
        simp only [List.findSome?, t, c]
        exact ⟨rfl, own⟩
  · right
    simp only [List.findSome?, t]
    exact ⟨rfl, own⟩

end Resolution

/-! ## The image of a name -/

theorem typeStreamNames_gens (s : Modules.Sig) : (typeStreamNames s).gens = typeGens s := rfl

/-- A type name or a group's name whose lookup finds something at `pt`. -/
def TypeRead (sc : NameScope) (pt : Point) (q : Modules.Path) : Prop :=
  SourceRecord.typePath q = true ∧
    ((∃ s x, lookup sc (groupUse q pt s) = .ok x) ∨ ∃ s x, lookup sc (typeNameUse q pt s) = .ok x)

/-- A const argument's name whose lookup finds something at `pt`. -/
def ConstRead (sc : NameScope) (pt : Point) (n : String) : Prop :=
  SourceRecord.token [.ident] n = true ∧ ∃ s x, lookup sc (constNameUse n pt s) = .ok x

section Images

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

/-- What a type name whose lookup succeeds is, beside its image. -/
inductive TypeImage (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView)
    (q : Modules.Path) (k : Nat) : NTok → Prop
  /-- A type binder of the header, by its position. -/
  | binder (n : String) : q = ⟨.here, [n]⟩ → n ∈ typeBinders d.header.generics → k = 0 →
      TypeImage pr l3 p m f d q k (.bound (Modules.indexOf n (typeGens d.header)))
  /-- A type binder that writes arguments, which `nameTok` leaves a path. -/
  | applied (n s : String) : q = ⟨.here, [n]⟩ → n ∈ typeBinders d.header.generics → k ≠ 0 →
      s = n ∨ s = "prelude::" ++ n → TypeImage pr l3 p m f d q k (.ident s)
  | decl (n : ModId) (nm : String) (e : DeclView) :
      (∀ x, q = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics) →
      Modules.resolvePath pr p m f .typeName q = some (.decl (.decl n nm) e) →
      Modules.lookupIn p m f n nm .typeName = some e →
      TypeImage pr l3 p m f d q k (.ident (Modules.declarationKey n nm))
  | prel (nm : String) : q = ⟨.here, [nm]⟩ → nm ∉ typeBinders d.header.generics →
      Modules.resolvePath pr p m f .typeName q = some (.prelude nm .typeName) →
      .nominalType ∈ prelClasses pr l3 nm → TypeImage pr l3 p m f d q k (.ident ("prelude::" ++ nm))

/-- What a const argument's name whose lookup succeeds is, beside its image. -/
inductive ConstImage (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView)
    (pt : Point) (n : String) : NTok → Prop
  | binder : n ∈ constBinders d.header.generics →
      (∀ s, ∃ l, lookup (NameScope.of pr l3 p m f d) (constNameUse n pt s) = .ok (.local l)) →
      ConstImage pr l3 p m f d pt n (.bound (Modules.indexOf n (typeGens d.header)))
  | decl (k : ModId) (nm id : String) (e : DeclView) :
      (∀ s, lookup (NameScope.of pr l3 p m f d) (constNameUse n pt s) =
        .ok (.target (.decl (.decl k nm) e) .namedConst)) →
      Modules.lookupIn p m f k nm .value = some e →
      id = Modules.declarationKey k nm ∨ (id = "prelude::" ++ nm ∧ k = m) →
      ConstImage pr l3 p m f d pt n (.ident id)

theorem Side.name_tag (S : Side pr l3 p m f d) {n : String} (h : n ∈ typeGens d.header)
    (ne : Unmarked n) : (n, some (Modules.isTypeId n)) ∈ headerTags d.header.generics := by
  rw [typeGens_tags] at h
  obtain ⟨⟨a, v⟩, he, rfl⟩ := List.mem_map.mp h
  have t := S.tags _ he
  cases v with
  | none => exact absurd (t.1 rfl) ne
  | some v =>
    have := t.2 v rfl
    dsimp only at this ⊢
    rw [this]
    exact he

/-- A type or const binder is a spelling GRAM-2 admits, so no
`functionBinder`. -/
theorem Side.tag_ne (S : Side pr l3 p m f d) {n : String} {v : Bool}
    (h : (n, some v) ∈ headerTags d.header.generics) : Unmarked n := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  unfold headerTag at h
  rcases generic_token (generic_shape S.shape S.func hg) with ⟨k, t⟩ | ⟨k, t⟩ | ⟨k, t⟩ | ⟨k, t⟩
  · simp [k] at h
    rw [h.1]
    exact upper_unmarked (typeid_kind t)
  · simp [k] at h
    rw [h.1]
    exact ident_unmarked t
  · simp [k] at h
  · simp only [k, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h
    have name := congrArg Prod.fst e
    dsimp only at name
    rw [← name]
    exact t b hb

theorem tag_name {s : Modules.Sig} {n : String} {v : Option Bool} (h : (n, v) ∈ headerTags s.generics) :
    n ∈ typeGens s := by
  rw [typeGens_tags]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

/-- The first position of a name holds a tag of the name's own class. -/
theorem Side.name_at (S : Side pr l3 p m f d) {n : String} (h : n ∈ typeGens d.header)
    (ne : Unmarked n) : (headerTags d.header.generics)[Modules.indexOf n (typeGens d.header)]? =
      some (n, some (Modules.isTypeId n)) := by
  have h' := h
  rw [typeGens_tags] at h'
  obtain ⟨v, hv⟩ := indexOf_at h'
  rw [← typeGens_tags] at hv
  have t := S.tags _ (List.mem_of_getElem? hv)
  cases v with
  | none => exact absurd (t.1 rfl) ne
  | some v =>
    have := t.2 v rfl
    dsimp only at this
    rw [hv, this]

theorem Side.typeRead (S : Side pr l3 p m f d) {pt : Point} {q : Modules.Path}
    (h : TypeRead (NameScope.of pr l3 p m f d) pt q) :
    (∃ n, q = ⟨.here, [n]⟩ ∧ n ∈ typeBinders d.header.generics) ∨
      (∀ x, q = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics) ∧
        ((∃ n nm e, Modules.resolvePath pr p m f .typeName q = some (.decl (.decl n nm) e) ∧
          Modules.lookupIn p m f n nm .typeName = some e) ∨
        ∃ nm, q = ⟨.here, [nm]⟩ ∧ Modules.resolvePath pr p m f .typeName q = some (.prelude nm .typeName) ∧
          .nominalType ∈ prelClasses pr l3 nm) := by
  by_cases b : ∃ n, q = ⟨.here, [n]⟩ ∧ n ∈ typeBinders d.header.generics
  · exact .inl b
  right
  have free : ∀ x, q = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics := fun x e mem => b ⟨x, e, mem⟩
  refine ⟨free, ?_⟩
  obtain ⟨u, x, path, dom, admits, get⟩ : ∃ (u : NameUse) (x : Found), u.path = q ∧ u.domain = .nominal ∧
      (∀ c ∈ u.admits, c.domain = .nominal) ∧ lookup (NameScope.of pr l3 p m f d) u = .ok x := by
    rcases h.2 with ⟨s, x, get⟩ | ⟨s, x, get⟩
    · exact ⟨_, x, rfl, rfl, by simp [groupUse]; decide, get⟩
    · exact ⟨_, x, rfl, rfl, by simp [typeNameUse]; decide, get⟩
  cases x with
  | «local» l =>
    exfalso
    obtain ⟨n, single, mem, name, cls, _⟩ := lookup_local (by rw [dom]; rfl) get
    have mem' : l ∈ localsOf d := mem
    have ty : l.cls = .genericType := by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem'
      have e := decl_cls y
      rw [dom, e] at cls
      rw [e]
      revert cls
      cases y.sort <;> decide
    obtain ⟨v, tag, bind⟩ := binder_of_local mem' (.inl ty)
    have hv : v = true := by
      have := bind.cls
      rw [ty] at this
      cases v
      · cases this
      · rfl
    subst hv
    rw [name] at tag
    exact free n (by rw [← path]; exact single_eq single) ((typeBinders_tag S.shape S.func).mpr tag)
  | target t c =>
    obtain ⟨res, cls, adm⟩ := PartTypes.target_source dom get
    rw [resolved_path, path] at res
    have res' : Modules.resolvePath pr p m f .typeName q = some t := res
    have nominal := admits c adm
    cases t with
    | module n => cases cls
    | variant r e v =>
      have : c = .enumVariant := List.mem_singleton.mp cls
      subst this
      cases nominal
    | decl r e =>
      obtain ⟨n, nm, rfl, hit⟩ := resolvePath_found res'
      exact .inl ⟨n, nm, e, res', hit⟩
    | prelude nm dm =>
      right
      obtain ⟨x, hq, name⟩ := resolvePath_prelude res'
      obtain ⟨same, rfl, _⟩ := resolveName_prelude name
      rw [← same] at hq
      have nominalType := prelClasses_nominal (pr := pr) (l3 := l3) cls nominal
      subst nominalType
      exact ⟨nm, hq, res', cls⟩

theorem Side.typeImage (S : Side pr l3 p m f d) {pt : Point}
    {q : Modules.Path} (h : TypeRead (NameScope.of pr l3 p m f d) pt q) (k : Nat) :
    TypeImage pr l3 p m f d q k
      (Modules.ntok (Modules.identity pr p m f) (typeStreamNames d.header) (Modules.nameTok (typeGens d.header) q k)) := by
  rcases S.typeRead h with ⟨n, rfl, hn⟩ | ⟨free, found⟩
  · have mem : n ∈ typeGens d.header := tag_name ((typeBinders_tag S.shape S.func).mp hn)
    cases k with
    | zero =>
      have tok : Modules.nameTok (typeGens d.header) ⟨.here, [n]⟩ 0 = .binder n := by
        simp [Modules.nameTok, Modules.Path.single?, mem]
      have img : Modules.ntok (Modules.identity pr p m f) (typeStreamNames d.header) (.binder n) =
          .bound (Modules.indexOf n (typeGens d.header)) := by
        simp [Modules.ntok, typeStreamNames_gens, mem]
      rw [tok, img]
      exact .binder n rfl hn rfl
    | succ k =>
      have tok : Modules.nameTok (typeGens d.header) ⟨.here, [n]⟩ (k + 1) = .path ⟨.here, [n]⟩ := by
        simp [Modules.nameTok, Modules.Path.single?]
      rw [tok, ntok_path]
      exact .applied n _ rfl hn (Nat.succ_ne_zero k) (S.binder_identity hn)
  · have tok : Modules.nameTok (typeGens d.header) q k = .path q := by
      unfold Modules.nameTok
      cases hs : q.single? with
      | none => rfl
      | some n =>
        have hq := single_eq hs
        have up : Modules.isTypeId n = true := by
          have := (Bool.and_eq_true_iff.mp h.1).2
          rw [hq] at this
          exact this
        have out : n ∉ typeGens d.header := by
          intro mem
          have tag := S.name_tag mem (upper_unmarked up)
          rw [up] at tag
          exact free n hq ((typeBinders_tag S.shape S.func).mpr tag)
        simp [out]
    rw [tok, ntok_path]
    rcases found with ⟨n, nm, e, res, hit⟩ | ⟨nm, hq, res, cls⟩
    · rw [identity_of_resolve res]
      exact .decl n nm e free res hit
    · rw [identity_of_resolve res]
      exact .prel nm hq (free nm hq) res cls

theorem Side.constImage (S : Side pr l3 p m f d) {pt : Point}
    {n : String} (h : ConstRead (NameScope.of pr l3 p m f d) pt n) :
    ConstImage pr l3 p m f d pt n
      (Modules.ntok (Modules.identity pr p m f) (typeStreamNames d.header) (termStok (typeGens d.header) (.name n))) := by
  obtain ⟨tokn, s, x, get⟩ := h
  have low := ForwardedTokens.ident_kind tokn
  have ne := ident_unmarked tokn
  have get' : ∀ s', lookup (NameScope.of pr l3 p m f d) (constNameUse n pt s') = .ok x := fun _ => get
  have admits : ∀ c ∈ (constNameUse n pt s).admits, c = .namedConst ∨ c = .constGeneric := by
    simp [constNameUse]
  cases x with
  | «local» l =>
    obtain ⟨n', single, mem, name, _, adm⟩ := lookup_local (by rfl) get
    have hn : n' = n := (Option.some.inj single).symm
    subst hn
    have mem' : l ∈ localsOf d := mem
    have cls : l.cls = .constGeneric := by
      rcases admits _ adm with e | e
      · exfalso
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem'
        have eq := decl_cls y
        rw [eq] at e
        revert e
        cases y.sort <;> decide
      · exact e
    obtain ⟨v, tag, bind⟩ := binder_of_local mem' (.inr cls)
    have hv : v = false := by
      have := bind.cls
      rw [cls] at this
      cases v
      · rfl
      · cases this
    subst hv
    rw [name] at tag
    have inNames : n' ∈ typeGens d.header := tag_name tag
    have img : Modules.ntok (Modules.identity pr p m f) (typeStreamNames d.header) (termStok (typeGens d.header) (.name n')) =
        .bound (Modules.indexOf n' (typeGens d.header)) := by
      simp [termStok, Modules.ntok, typeStreamNames_gens, inNames]
    rw [img]
    exact .binder (constBinders_tag.mpr tag) (fun s' => ⟨l, get' s'⟩)
  | target t c =>
    have out : n ∉ typeGens d.header := by
      intro mem
      have tag := S.name_tag mem ne
      rw [low] at tag
      obtain ⟨l, hl, bind⟩ := local_of_tag tag
      have cand : Found.local l ∈ (NameScope.of pr l3 p m f d).candidates (constNameUse n pt s) := by
        show Found.local l ∈ List.filter _ (List.map Found.local (List.filter _ (localsOf d)) ++ _)
        refine List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr
          ⟨hl, ?_⟩, rfl⟩), ?_⟩
        · rw [bind.name, bind.cls, bind.covers]
          simp [DeclClass.domain, constNameUse]
        · show (constNameUse n pt s).admits.contains l.cls = true
          rw [bind.cls]
          rfl
      rw [PartTypes.single_nonlabel (u := constNameUse n pt s) (n := n) (by rfl) (by rfl) get] at cand
      cases List.mem_singleton.mp cand
    have img : Modules.ntok (Modules.identity pr p m f) (typeStreamNames d.header) (termStok (typeGens d.header) (.name n)) =
        .ident (Modules.identity pr p m f ⟨.here, [n]⟩) := by
      simp [termStok, out, ntok_path]
    rw [img]
    obtain ⟨⟨md, _, res⟩, cls, adm⟩ := lexical_source (by rfl) get
    have res' : Modules.resolvePath pr p m f md ⟨.here, [n]⟩ = some t := res
    cases t with
    | module k => cases cls
    | variant r e v =>
      have : c = .enumVariant := List.mem_singleton.mp cls
      subst this
      rcases admits _ adm with e | e <;> cases e
    | prelude nm dm =>
      have cls' : c ∈ prelClasses pr l3 nm := cls
      rcases admits _ adm with e | e <;> subst e <;> cases (prelClasses_lexical cls' rfl).1
    | decl r e =>
      obtain ⟨k, nm, rfl, hit⟩ := resolvePath_found res'
      have cls' : c ∈ kindClasses e.kind := cls
      have kind : e.kind = .constDecl ∧ c = .namedConst := by
        rcases admits _ adm with x | x <;> subst x <;> revert cls' <;> cases e.kind <;> decide
      obtain ⟨kind, rfl⟩ := kind
      have dom : md = .value := by
        have := lookupIn_domain hit
        rw [kind] at this
        exact this.symm
      subst dom
      exact .decl k nm _ e get' hit (S.lower_identity res' (.inr ⟨rfl, rfl⟩))

end Images

/-! ## Statement 1: a type name and a const term -/

section Apart

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f₁ f₂ : FileId} {d₁ d₂ : DeclView}

/-- Two headers whose binders have one pattern of kinds, position by
position. -/
def TagsAgree (d₁ d₂ : DeclView) : Prop :=
  (headerTags d₁.header.generics).map Prod.snd = (headerTags d₂.header.generics).map Prod.snd

theorem tag_kinds {n₁ n₂ : String} (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂)
    (tags : TagsAgree d₁ d₂) (h₁ : n₁ ∈ typeGens d₁.header) (e₁ : Unmarked n₁)
    (h₂ : n₂ ∈ typeGens d₂.header) (e₂ : Unmarked n₂)
    (same : Modules.indexOf n₁ (typeGens d₁.header) =
      Modules.indexOf n₂ (typeGens d₂.header)) :
    Modules.isTypeId n₁ = Modules.isTypeId n₂ := by
  have a := congrArg (Option.map Prod.snd) (S₁.name_at h₁ e₁)
  have b := congrArg (Option.map Prod.snd) (S₂.name_at h₂ e₂)
  rw [← List.getElem?_map] at a b
  rw [tags, same, b] at a
  simpa using a.symm

/-- A type name of one declaration and a const argument's name of the other
never have one image. -/
theorem terms_apart (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) (tags : TagsAgree d₁ d₂)
    {pt₁ pt₂ : Point}
    {q : Modules.Path} {n : String} (ty : TypeRead (NameScope.of pr l3 p m f₁ d₁) pt₁ q)
    (co : ConstRead (NameScope.of pr l3 p m f₂ d₂) pt₂ n) (k : Nat) :
    Modules.ntok (Modules.identity pr p m f₁) (typeStreamNames d₁.header) (Modules.nameTok (typeGens d₁.header) q k) ≠
      Modules.ntok (Modules.identity pr p m f₂) (typeStreamNames d₂.header) (termStok (typeGens d₂.header) (.name n)) := by
  intro same
  have a := S₁.typeImage ty k
  have b := S₂.constImage co
  have low := ForwardedTokens.ident_kind co.1
  rw [← same] at b
  generalize Modules.ntok (Modules.identity pr p m f₁) (typeStreamNames d₁.header) (Modules.nameTok (typeGens d₁.header) q k) = t at a b
  have constLower {k nm} {e : DeclView} (hit : Modules.lookupIn p m f₂ k nm .value = some e) :
      Modules.isTypeId nm = false := by
    cases x : Modules.isTypeId nm
    · rfl
    · cases (lookupIn_kind S₂.source hit).mp x
  cases a with
  | binder x hq hx _ =>
    have tag := (typeBinders_tag S₁.shape S₁.func).mp hx
    have up : Modules.isTypeId x = true := (S₁.tags _ tag).2 true rfl
    generalize idx : Modules.indexOf x (typeGens d₁.header) = i at b
    cases b with
    | binder mem _ =>
      have := tag_kinds S₁ S₂ tags (tag_name tag) (upper_unmarked up)
        (tag_name (constBinders_tag.mp mem)) (ident_unmarked co.1) idx
      rw [up, low] at this
      cases this
  | applied x s hq hx _ hs =>
    have up : Modules.isTypeId x = true :=
      (S₁.tags _ ((typeBinders_tag S₁.shape S₁.func).mp hx)).2 true rfl
    cases b with
    | decl k nm id e _ hit hid =>
      have lower := constLower hit
      rcases hs with rfl | rfl <;> rcases hid with e | ⟨e, _⟩
      · exact decl_ne_upper up e.symm
      · exact prelude_ne_upper up e.symm
      · exact decl_ne_prelude _ _ _ e.symm
      · rw [prelude_inj e, lower] at up
        cases up
  | decl n' nm' e' _ _ hit' =>
    have up := (lookupIn_kind S₁.source hit').mpr rfl
    generalize idx : Modules.declarationKey n' nm' = i at b
    cases b with
    | decl k nm id e _ hit hid =>
      have lower := constLower hit
      rcases hid with e | ⟨e, _⟩
      · rw [(Names.key_injective (idx.trans e)).2, lower] at up
        cases up
      · exact decl_ne_prelude _ _ _ (idx.trans e)
  | prel nm' hq _ _ _ =>
    have up : Modules.isTypeId nm' = true := by
      have := (Bool.and_eq_true_iff.mp ty.1).2
      rw [hq] at this
      exact this
    generalize idx : "prelude::" ++ nm' = i at b
    cases b with
    | decl k nm id e _ hit hid =>
      have lower := constLower hit
      rcases hid with e | ⟨e, _⟩
      · exact decl_ne_prelude _ _ _ (idx.trans e).symm
      · rw [prelude_inj (idx.trans e), lower] at up
        cases up

end Apart

/-! ## Two headers MOD-15 finds equal -/

theorem pointwise_of_getElem {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    l₁.length = l₂.length → (∀ (i : Nat) a b, l₁[i]? = some a → l₂[i]? = some b → R a b) →
      Pointwise R l₁ l₂
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: l₁, b :: l₂, h, each =>
    .cons (each 0 a b rfl rfl) (pointwise_of_getElem (Nat.succ.inj h) fun i x y hx hy =>
      each (i + 1) x y (by simpa using hx) (by simpa using hy))

theorem pointwise_flatMap_eq {α β γ : Type} {f : α → List γ} {g : β → List γ} {l₁ : List α} {l₂ : List β}
    (h : Pointwise (fun a b => f a = g b) l₁ l₂) : l₁.flatMap f = l₂.flatMap g := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.flatMap_cons, List.flatMap_cons, r, ih]

theorem pointwise_flip {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : Pointwise R l₁ l₂) :
    Pointwise (fun b a => R a b) l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons r ih

/-- What MOD-15's one normal form gives two generic lists, position by
position: one kind, and for an introduction one interface read in one scope
and one pattern of type and const binders. -/
structure HeadersAgree (sc₁ sc₂ : NameScope) : Prop where
  length : sc₁.d.header.generics.length = sc₂.d.header.generics.length
  position : ∀ (i : Nat) (g₁ g₂ : Generic), sc₁.d.header.generics[i]? = some g₁ →
    sc₂.d.header.generics[i]? = some g₂ → g₁.kind = g₂.kind ∧ (g₁.kind = "interface" →
      groupScope sc₁ g₁ = groupScope sc₂ g₂ ∧
        g₁.binders.map Modules.isTypeId = g₂.binders.map Modules.isTypeId)

theorem headersAgree_of {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f₁ f₂ : FileId}
    {d₁ d₂ : DeclView} (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂)
    (h : Modules.normalize (Modules.identity pr p m f₁) d₁.header =
      Modules.normalize (Modules.identity pr p m f₂) d₂.header) :
    HeadersAgree (NameScope.of pr l3 p m f₁ d₁) (NameScope.of pr l3 p m f₂ d₂) := by
  refine ⟨generics_length h, fun i g₁ g₂ h₁ h₂ => ?_⟩
  obtain ⟨g, hg, kind, _, group⟩ := position_full S₁.once S₁.record S₂.record S₁.clean.groups S₂.clean.groups
    S₁.func S₂.func S₁.shape S₂.shape h h₁
  have h₂' : d₂.header.generics[i]? = some g₂ := h₂
  rw [hg] at h₂'
  cases h₂'
  exact ⟨kind, group⟩

section Agree

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f₁ f₂ : FileId} {d₁ d₂ : DeclView}

theorem HeadersAgree.generics (H : HeadersAgree (NameScope.of pr l3 p m f₁ d₁) (NameScope.of pr l3 p m f₂ d₂)) :
    Pointwise (fun g₁ g₂ => g₁.kind = g₂.kind ∧ (g₁.kind = "interface" →
      groupScope (NameScope.of pr l3 p m f₁ d₁) g₁ = groupScope (NameScope.of pr l3 p m f₂ d₂) g₂ ∧
        g₁.binders.map Modules.isTypeId = g₂.binders.map Modules.isTypeId))
      d₁.header.generics d₂.header.generics :=
  pointwise_of_getElem H.length H.position

theorem HeadersAgree.tags (S₁ : Side pr l3 p m f₁ d₁)
    (H : HeadersAgree (NameScope.of pr l3 p m f₁ d₁) (NameScope.of pr l3 p m f₂ d₂)) : TagsAgree d₁ d₂ := by
  unfold TagsAgree headerTags
  rw [List.map_flatMap, List.map_flatMap]
  apply pointwise_flatMap_eq
  refine H.generics.imp_mem fun g₁ m₁ g₂ _ h => ?_
  obtain ⟨kind, group⟩ := h
  rcases generic_token (generic_shape S₁.shape S₁.func m₁) with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · simp [headerTag, ← kind, k]
  · simp [headerTag, ← kind, k]
  · simp [headerTag, ← kind, k]
  · have pat := congrArg (List.map some) (group k).2
    simp only [List.map_map] at pat
    simp only [headerTag, ← kind, k, beq_self_eq_true, ↓reduceIte, List.map_map]
    exact pat

/-! ### Statement 1 -/

theorem ntok_of_stokRel {res₁ res₂ : Modules.Path → String} {s₁ s₂ : Modules.Sig} {a b : Modules.STok}
    (h : StokRel res₁ (typeGens s₁) res₂ (typeGens s₂) a b) :
    Modules.ntok res₁ (typeStreamNames s₁) a = Modules.ntok res₂ (typeStreamNames s₂) b := by
  cases h with
  | lit s => rfl
  | binder ha hb e =>
    rw [ntok_binder ha, ntok_binder hb]
    exact congrArg NTok.bound e
  | path e => exact congrArg NTok.ident e

/-- The relation of the written tokens of two headers of one module. -/
abbrev HeadTok (pr : Params) (p : Program) (m : ModId) (f₁ : FileId) (d₁ : DeclView) (f₂ : FileId)
    (d₂ : DeclView) : Modules.STok → Modules.STok → Prop :=
  StokRel (Modules.identity pr p m f₁) (typeGens d₁.header) (Modules.identity pr p m f₂) (typeGens d₂.header)

/-- `terms_apart` for the relation of the written tokens. -/
theorem names_apart (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) (tags : TagsAgree d₁ d₂)
    {pt₁ pt₂ : Point} {q : Modules.Path} {k : Nat} {n : String}
    (ty : TypeRead (NameScope.of pr l3 p m f₁ d₁) pt₁ q) (co : ConstRead (NameScope.of pr l3 p m f₂ d₂) pt₂ n) :
    ¬HeadTok pr p m f₁ d₁ f₂ d₂ (Modules.nameTok (typeGens d₁.header) q k)
      (termStok (typeGens d₂.header) (.name n)) :=
  fun rel => terms_apart S₁ S₂ tags ty co k (ntok_of_stokRel rel)

/-! ### Const terms -/

/-- Two const arguments' names that are the const binders at one position or
find one named const. -/
inductive SameConst (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f₁ : FileId) (d₁ : DeclView)
    (pt₁ : Point) (n₁ : String) (f₂ : FileId) (d₂ : DeclView) (pt₂ : Point) (n₂ : String) : Prop
  | binder : n₁ ∈ constBinders d₁.header.generics → n₂ ∈ constBinders d₂.header.generics →
      Modules.indexOf n₁ (typeGens d₁.header) = Modules.indexOf n₂ (typeGens d₂.header) →
      (∀ s, ∃ l, lookup (NameScope.of pr l3 p m f₁ d₁) (constNameUse n₁ pt₁ s) = .ok (.local l)) →
      (∀ s, ∃ l, lookup (NameScope.of pr l3 p m f₂ d₂) (constNameUse n₂ pt₂ s) = .ok (.local l)) →
      SameConst pr l3 p m f₁ d₁ pt₁ n₁ f₂ d₂ pt₂ n₂
  | decl (k : ModId) (nm : String) (e : DeclView) :
      (∀ s, lookup (NameScope.of pr l3 p m f₁ d₁) (constNameUse n₁ pt₁ s) =
        .ok (.target (.decl (.decl k nm) e) .namedConst)) →
      (∀ s, lookup (NameScope.of pr l3 p m f₂ d₂) (constNameUse n₂ pt₂ s) =
        .ok (.target (.decl (.decl k nm) e) .namedConst)) →
      SameConst pr l3 p m f₁ d₁ pt₁ n₁ f₂ d₂ pt₂ n₂

/-- Related names of const arguments name one const. -/
theorem consts_same (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) {pt₁ pt₂ : Point} {n₁ n₂ : String}
    (r₁ : ConstRead (NameScope.of pr l3 p m f₁ d₁) pt₁ n₁) (r₂ : ConstRead (NameScope.of pr l3 p m f₂ d₂) pt₂ n₂)
    (rel : HeadTok pr p m f₁ d₁ f₂ d₂ (termStok (typeGens d₁.header) (.name n₁))
      (termStok (typeGens d₂.header) (.name n₂))) :
    SameConst pr l3 p m f₁ d₁ pt₁ n₁ f₂ d₂ pt₂ n₂ := by
  have a := S₁.constImage r₁
  have b := S₂.constImage r₂
  rw [← ntok_of_stokRel rel] at b
  generalize Modules.ntok (Modules.identity pr p m f₁) (typeStreamNames d₁.header)
    (termStok (typeGens d₁.header) (.name n₁)) = t at a b
  cases a with
  | binder mem hit =>
    generalize idx : Modules.indexOf n₁ (typeGens d₁.header) = i at b
    cases b with
    | binder mem' hit' => exact .binder mem mem' idx hit hit'
  | decl k nm _ e get hit hid =>
    cases b with
    | decl k' nm' _ e' get' hit' hid' =>
      obtain ⟨rfl, rfl⟩ := lower_key hid hid'
      have eq := lookupIn_unique S₁.once S₁.record S₂.record hit hit'
      subst eq
      exact .decl k nm e get get'

/-! ### Statement 2: the heads of types -/

theorem lookup_of_candidates {sc : NameScope} {u : NameUse} {n : String} {x : Found}
    (dom : (u.domain == .label) = false) (hs : u.path.single? = some n) (cand : sc.candidates u = [x]) :
    lookup sc u = .ok x := by
  unfold lookup
  simp only [hs, dom, Bool.false_eq_true, ↓reduceIte, cand]

section Head

variable {f : FileId} {d : DeclView}

/-- A name no type binder of the header has finds what the module level
gives. -/
theorem Side.free_candidates (S : Side pr l3 p m f d) {u : NameUse} {n : String} (hs : u.path.single? = some n)
    (dom : u.domain = .nominal) (free : n ∉ typeBinders d.header.generics) :
    (NameScope.of pr l3 p m f d).candidates u =
      (moduleCandidates (NameScope.of pr l3 p m f d) .nominal n).filter (u.admits.contains ·.cls) := by
  have none : ((NameScope.of pr l3 p m f d).locals.filter fun l => l.name == n && l.cls.domain == u.domain &&
      l.region.covers (NameScope.of pr l3 p m f d).d.stmts u.point) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl bad
    simp only [Bool.and_eq_true, beq_iff_eq, dom] at bad
    have mem : l ∈ localsOf d := hl
    have ty : l.cls = .genericType := by
      have cls := bad.1.2
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem
      have e := decl_cls y
      rw [e] at cls
      rw [e]
      revert cls
      cases y.sort <;> decide
    obtain ⟨v, tag, bind⟩ := binder_of_local mem (.inl ty)
    have hv : v = true := by
      have := bind.cls
      rw [ty] at this
      cases v
      · cases this
      · rfl
    subst hv
    rw [bad.1.1] at tag
    exact free ((typeBinders_tag S.shape S.func).mpr tag)
  unfold NameScope.candidates
  simp only [hs]
  rw [none, dom]
  rfl

private theorem class_filter {k : Modules.DeclKind} {c : DeclClass} (cls : c ∈ kindClasses k)
    (nom : c.domain = .nominal) : (kindClasses k).filter (·.domain == .nominal) = [c] := by
  revert cls nom
  cases k <;> cases c <;> decide

private theorem admit_filter {k : Modules.DeclKind} {c : DeclClass} {as : List DeclClass}
    (cls : c ∈ kindClasses k) (nom : c.domain = .nominal) (adm : c ∈ as) (ctor : .structCtor ∉ as) :
    (kindClasses k).filter as.contains = [c] := by
  have yes : as.contains c = true := List.contains_iff_mem.mpr adm
  have no : as.contains .structCtor = false := by simpa using ctor
  cases k <;> simp only [kindClasses, List.mem_cons, List.not_mem_nil, or_false] at cls
  case struct =>
    rcases cls with rfl | rfl
    · simp only [kindClasses, List.filter_cons, List.filter_nil, yes, no, ↓reduceIte, Bool.false_eq_true]
    · cases nom
  all_goals
    subst cls
    simp only [kindClasses, List.filter_cons, List.filter_nil, yes, ↓reduceIte]

theorem Side.free_lookup (S : Side pr l3 p m f d) {u : NameUse} {r : DeclRef} {e : DeclView} {c : DeclClass}
    (dom : u.domain = .nominal) (free : ∀ x, u.path = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics)
    (res : Modules.resolvePath pr p m f .typeName u.path = some (.decl r e)) (cls : c ∈ kindClasses e.kind)
    (nom : c.domain = .nominal) (adm : c ∈ u.admits) (ctor : .structCtor ∉ u.admits) :
    lookup (NameScope.of pr l3 p m f d) u = .ok (.target (.decl r e) c) := by
  have res' : Modules.resolvePath (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
      (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .typeName u.path = some (.decl r e) := res
  cases hs : u.path.single? with
  | none =>
    unfold lookup
    simp only [hs, dom, NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, res',
      List.flatMap_cons, List.flatMap_nil, List.append_nil, targetClasses,
      admit_filter cls nom adm ctor, List.map_cons, List.map_nil]
  | some n =>
    refine lookup_of_candidates (by rw [dom]; rfl) hs ?_
    rw [S.free_candidates hs dom (free n (single_eq hs))]
    rw [single_eq hs, path_here] at res'
    simp only [moduleCandidates, NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, res',
      List.flatMap_cons, List.flatMap_nil, List.append_nil, targetClasses, class_filter cls nom,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.any_nil, Bool.false_eq_true,
      ↓reduceIte, List.nil_append]
    simp [Found.cls, adm]

/-- What a group use's lookup gives for a declaration. -/
def declGroup (r : DeclRef) (e : DeclView) : Option GroupTarget :=
  if e.kind == .binding then some (.binding r e)
  else if e.kind == .interface then some (.iface r e) else none

/-- The parameters of a declaration a type name or an interface names. -/
def declParams (sc : NameScope) (r : DeclRef) (e : DeclView) : List XParam :=
  if e.kind == .binding then [] else
    match scopeOf sc r e with
    | some nsc => expandParams nsc e.header.generics
    | none => []

/-- The parameters of a prelude type. -/
def preludeParams (n : String) : List XParam :=
  match Prelude.decls.find? (·.1 == .prelude n) with
  | some (_, decl) => decl.tparams.map (XParam.ty "") ++ (List.range decl.cparams).map fun _ => XParam.c "" Ty.u64
  | none => []

/-- The use `nominalParams` looks up. -/
def paramsUse (q : Modules.Path) (pt : Point) : NameUse :=
  { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits }

theorem Side.nominal_target (_ : Side pr l3 p m f d) {u : NameUse} {t : Target} {c : DeclClass}
    (dom : u.domain = .nominal) (h : lookup (NameScope.of pr l3 p m f d) u = .ok (.target t c)) :
    Modules.resolvePath pr p m f .typeName u.path = some t ∧ c ∈ targetClasses pr l3 t ∧ c ∈ u.admits := by
  obtain ⟨res, cls, adm⟩ := PartTypes.target_source dom h
  rw [resolved_path] at res
  exact ⟨res, cls, adm⟩

theorem Side.groupTarget_decl (S : Side pr l3 p m f d) {q : Modules.Path} {r : DeclRef} {e : DeclView}
    (free : ∀ x, q = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics)
    (res : Modules.resolvePath pr p m f .typeName q = some (.decl r e)) (pt : Point) (s : Modules.Site) :
    groupTarget (NameScope.of pr l3 p m f d) pt s q = declGroup r e := by
  have hit (c : DeclClass) (cls : c ∈ kindClasses e.kind) (hc : c = .interface ∨ c = .binding) :
      lookup (NameScope.of pr l3 p m f d) (groupUse q pt s) = .ok (.target (.decl r e) c) := by
    refine S.free_lookup (u := groupUse q pt s) rfl free res cls ?_ ?_ (by simp [groupUse])
    · rcases hc with rfl | rfl <;> rfl
    · rcases hc with rfl | rfl <;> simp [groupUse]
  unfold groupTarget declGroup
  cases k : e.kind
  case binding => rw [hit .binding (by rw [k]; exact List.mem_cons_self) (.inr rfl)]; simp only [k]
  case interface => rw [hit .interface (by rw [k]; exact List.mem_cons_self) (.inl rfl)]; simp only [k]
  all_goals
    split
    · rename_i r' e' c h
      obtain ⟨res', cls, adm⟩ := S.nominal_target (u := groupUse q pt s) rfl h
      have same := res'.symm.trans res
      cases same
      have cls' : c ∈ kindClasses e.kind := cls
      rw [k] at cls'
      exfalso
      have adm' : c = .interface ∨ c = .binding := by simpa [groupUse] using adm
      rcases adm' with rfl | rfl <;> exact absurd cls' (by decide)
    · rfl

theorem Side.nominalParams_decl (S : Side pr l3 p m f d) {q : Modules.Path} {r : DeclRef} {e : DeclView}
    (free : ∀ x, q = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics)
    (res : Modules.resolvePath pr p m f .typeName q = some (.decl r e)) (dom : e.kind.domain = .typeName)
    (pt : Point) :
    nominalParams (NameScope.of pr l3 p m f d) q pt = declParams (NameScope.of pr l3 p m f d) r e := by
  have hit (c : DeclClass) (cls : c ∈ kindClasses e.kind) (hc : c = .interface ∨ c = .nominalType) :
      lookup (NameScope.of pr l3 p m f d) (paramsUse q pt) = .ok (.target (.decl r e) c) := by
    refine S.free_lookup (u := paramsUse q pt) rfl free res cls ?_ ?_ (by simp [paramsUse, typeNameUse])
    · rcases hc with rfl | rfl <;> rfl
    · rcases hc with rfl | rfl <;> simp [paramsUse, typeNameUse]
  show (match lookup (NameScope.of pr l3 p m f d) (paramsUse q pt) with
    | .ok (.target (.decl r d') _) =>
      match scopeOf (NameScope.of pr l3 p m f d) r d' with
      | some nsc => expandParams nsc d'.header.generics
      | none => []
    | .ok (.target (.prelude n _) _) => preludeParams n
    | _ => []) = _
  unfold declParams
  cases k : e.kind
  case func => rw [k] at dom; cases dom
  case constDecl => rw [k] at dom; cases dom
  case binding =>
    split
    · rename_i r' e' c h
      obtain ⟨res', cls, adm⟩ := S.nominal_target (u := paramsUse q pt) rfl h
      cases res'.symm.trans res
      have cls' : c ∈ kindClasses e.kind := cls
      rw [k] at cls'
      have hc := List.mem_singleton.mp cls'
      subst hc
      exact absurd adm (by simp [paramsUse, typeNameUse])
    · rename_i n dm c h
      obtain ⟨res', _, _⟩ := S.nominal_target (u := paramsUse q pt) rfl h
      cases res'.symm.trans res
    · rfl
  case interface =>
    rw [hit .interface (by rw [k]; exact List.mem_cons_self) (.inl rfl)]
    rfl
  all_goals
    rw [hit .nominalType (by rw [k]; exact List.mem_cons_self) (.inr rfl)]
    rfl

theorem Side.groupTarget_prelude (S : Side pr l3 p m f d) {q : Modules.Path} {n : String} {dm : Modules.Domain}
    (res : ∀ t, Modules.resolvePath pr p m f .typeName q = some t → t = .prelude n dm) (pt : Point)
    (s : Modules.Site) : groupTarget (NameScope.of pr l3 p m f d) pt s q = none := by
  unfold groupTarget
  split
  · rename_i r e c h
    cases res _ (S.nominal_target (u := groupUse q pt s) rfl h).1
  · rfl

/-- A type name that finds a prelude type has that type's parameters. -/
theorem Side.nominalParams_prelude (S : Side pr l3 p m f d) {n : String} {pt : Point}
    (free : n ∉ typeBinders d.header.generics)
    (res : Modules.resolvePath pr p m f .typeName ⟨.here, [n]⟩ = some (.prelude n .typeName))
    (read : TypeRead (NameScope.of pr l3 p m f d) pt ⟨.here, [n]⟩) :
    nominalParams (NameScope.of pr l3 p m f d) ⟨.here, [n]⟩ pt = preludeParams n := by
  have cls : ∀ x ∈ moduleCandidates (NameScope.of pr l3 p m f d) .nominal n, x.cls = .nominalType := by
    intro x hx
    simp only [moduleCandidates, NameDomain.moduleDomains, List.append_nil] at hx
    have orig := (PartTypes.candidate_mem _ _ [] hx).resolve_left (by simp)
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp orig
    obtain ⟨c, inner, rfl⟩ := List.mem_map.mp hc
    obtain ⟨md, hmd, found⟩ := List.mem_filterMap.mp ht
    obtain rfl := List.mem_singleton.mp hmd
    have same : t = .prelude n .typeName := Option.some.inj (found.symm.trans res)
    subst same
    obtain ⟨mem, dom⟩ := List.mem_filter.mp inner
    have nominal : c.domain = .nominal := by simpa using dom
    exact prelClasses_nominal (pr := pr) (l3 := l3) mem nominal
  have hit : ∃ x, lookup (NameScope.of pr l3 p m f d) (typeNameUse ⟨.here, [n]⟩ pt default) = .ok x := by
    rcases read.2 with ⟨s, x, h⟩ | ⟨s, x, h⟩
    · exfalso
      have cand := PartTypes.single_nominal (u := groupUse ⟨.here, [n]⟩ pt s) (n := n) rfl rfl h
      rw [S.free_candidates (u := groupUse ⟨.here, [n]⟩ pt s) (n := n) rfl rfl free] at cand
      have mem : x ∈ [x] := List.mem_cons_self
      rw [← cand] at mem
      obtain ⟨mem, adm⟩ := List.mem_filter.mp mem
      rw [cls x mem] at adm
      exact absurd adm (by simp [groupUse])
    · exact ⟨x, h⟩
  obtain ⟨x, hit⟩ := hit
  have cand := PartTypes.single_nominal (u := typeNameUse ⟨.here, [n]⟩ pt default) (n := n) rfl rfl hit
  rw [S.free_candidates (u := typeNameUse ⟨.here, [n]⟩ pt default) (n := n) rfl rfl free] at cand
  have wide : (NameScope.of pr l3 p m f d).candidates (paramsUse ⟨.here, [n]⟩ pt) = [x] := by
    rw [S.free_candidates (u := paramsUse ⟨.here, [n]⟩ pt) (n := n) rfl rfl free, ← cand]
    apply List.filter_congr
    intro y hy
    rw [cls y hy]
    rfl
  have get := lookup_of_candidates (u := paramsUse ⟨.here, [n]⟩ pt) (n := n) rfl rfl wide
  have mem : x ∈ [x] := List.mem_cons_self
  rw [← cand] at mem
  show (match lookup (NameScope.of pr l3 p m f d) (paramsUse ⟨.here, [n]⟩ pt) with
    | .ok (.target (.decl r d') _) =>
      match scopeOf (NameScope.of pr l3 p m f d) r d' with
      | some nsc => expandParams nsc d'.header.generics
      | none => []
    | .ok (.target (.prelude n _) _) => preludeParams n
    | _ => []) = _
  rw [get]
  cases x with
  | «local» l =>
    have := cls _ (List.mem_filter.mp mem).1
    obtain ⟨_, _, src, _⟩ := lookup_local (u := paramsUse ⟨.here, [n]⟩ pt) rfl get
    exfalso
    have loc : l ∈ localsOf d := src
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp loc
    have e : (Found.local (Modules.LocalName.decl y)).cls = localClass y.sort := decl_cls y
    rw [e] at this
    revert this
    cases y.sort <;> decide
  | target t c =>
    have same := (S.nominal_target (u := paramsUse ⟨.here, [n]⟩ pt) rfl get).1
    have eq : t = .prelude n .typeName := Option.some.inj (same.symm.trans res)
    subst eq
    rfl

theorem Side.nominalParams_binder (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    (pt : Point) : nominalParams (NameScope.of pr l3 p m f d) ⟨.here, [n]⟩ pt = [] := by
  show (match lookup (NameScope.of pr l3 p m f d) (paramsUse ⟨.here, [n]⟩ pt) with
    | .ok (.target (.decl r d') _) =>
      match scopeOf (NameScope.of pr l3 p m f d) r d' with
      | some nsc => expandParams nsc d'.header.generics
      | none => []
    | .ok (.target (.prelude n _) _) => preludeParams n
    | _ => []) = _
  split
  · rename_i r e c h
    have res := (S.nominal_target (u := paramsUse ⟨.here, [n]⟩ pt) rfl h).1
    have res' : Modules.resolveName pr p m f .typeName n = some (.decl r e) := res
    rcases S.binder_resolve hn .typeName with x | x <;> rw [x] at res' <;> cases res'
  · rename_i k dm c h
    obtain ⟨res, cls, adm⟩ := S.nominal_target (u := paramsUse ⟨.here, [n]⟩ pt) rfl h
    have res' : Modules.resolveName pr p m f .typeName n = some (.prelude k dm) := res
    rcases S.binder_resolve hn .typeName with x | x <;> rw [x] at res' <;> cases res'
    have nominal : c.domain = .nominal := by
      have : c = .interface ∨ c = .genericType ∨ c = .nominalType := by
        simpa [paramsUse, typeNameUse] using adm
      rcases this with rfl | rfl | rfl <;> rfl
    have eq := prelClasses_nominal (pr := pr) (l3 := l3) cls nominal
    subst eq
    exact absurd cls (S.binder_prelude hn)
  · rfl

theorem Side.groupTarget_binder (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    (pt : Point) (s : Modules.Site) : groupTarget (NameScope.of pr l3 p m f d) pt s ⟨.here, [n]⟩ = none := by
  refine S.groupTarget_prelude (n := n) (dm := .typeName) (fun t h => ?_) pt s
  have h' : Modules.resolveName pr p m f .typeName n = some t := h
  rcases S.binder_resolve hn .typeName with x | x <;> rw [x] at h' <;> cases h'
  rfl

/-! What the image of a type name says of the other side. -/

theorem TypeImage.of_bound {q : Modules.Path} {k i : Nat} (h : TypeImage pr l3 p m f d q k (.bound i)) :
    ∃ n, q = ⟨.here, [n]⟩ ∧ n ∈ typeBinders d.header.generics := by
  generalize e : NTok.bound i = t at h
  cases h with
  | binder n hq hn _ => exact ⟨n, hq, hn⟩
  | _ => cases e

theorem TypeImage.of_binder {q : Modules.Path} {k : Nat} {x s : String}
    (h : TypeImage pr l3 p m f d q k (.ident s)) (up : Modules.isTypeId x = true)
    (hs : s = x ∨ s = "prelude::" ++ x) (no : DeclClass.nominalType ∉ prelClasses pr l3 x) :
    ∃ n, q = ⟨.here, [n]⟩ ∧ n ∈ typeBinders d.header.generics := by
  generalize e : NTok.ident s = t at h
  cases h with
  | binder => cases e
  | applied n s' hq hn _ _ => exact ⟨n, hq, hn⟩
  | decl n nm _ _ _ _ =>
    exfalso
    have e := NTok.ident.inj e
    rcases hs with rfl | rfl
    · exact decl_ne_upper up e.symm
    · exact decl_ne_prelude _ _ _ e.symm
  | prel nm _ _ _ cls =>
    exfalso
    have e := NTok.ident.inj e
    rcases hs with rfl | rfl
    · exact prelude_ne_upper up e.symm
    · rw [prelude_inj e] at no
      exact no cls

theorem TypeImage.of_decl (S : Side pr l3 p m f d) {q : Modules.Path} {k : Nat} {n : ModId} {nm : String}
    (h : TypeImage pr l3 p m f d q k (.ident (Modules.declarationKey n nm))) :
    ∃ e, (∀ x, q = ⟨.here, [x]⟩ → x ∉ typeBinders d.header.generics) ∧
      Modules.resolvePath pr p m f .typeName q = some (.decl (.decl n nm) e) ∧
      Modules.lookupIn p m f n nm .typeName = some e := by
  generalize e : NTok.ident (Modules.declarationKey n nm) = t at h
  cases h with
  | binder => cases e
  | applied x s hq hn _ hs =>
    exfalso
    have e := NTok.ident.inj e
    have up := (S.tags _ ((typeBinders_tag S.shape S.func).mp hn)).2 true rfl
    rcases hs with rfl | rfl
    · exact decl_ne_upper up e
    · exact decl_ne_prelude _ _ _ e
  | decl n' nm' e' free res hit =>
    obtain ⟨rfl, rfl⟩ := Names.key_injective (NTok.ident.inj e)
    exact ⟨e', free, res, hit⟩
  | prel nm' _ _ _ _ => exact absurd (NTok.ident.inj e) (decl_ne_prelude _ _ _)

theorem TypeImage.of_prelude (S : Side pr l3 p m f d) {q : Modules.Path} {k : Nat} {nm : String}
    (h : TypeImage pr l3 p m f d q k (.ident ("prelude::" ++ nm))) (cls : .nominalType ∈ prelClasses pr l3 nm) :
    q = ⟨.here, [nm]⟩ ∧ nm ∉ typeBinders d.header.generics ∧
      Modules.resolvePath pr p m f .typeName q = some (.prelude nm .typeName) := by
  generalize e : NTok.ident ("prelude::" ++ nm) = t at h
  cases h with
  | binder => cases e
  | applied x s hq hn _ hs =>
    exfalso
    have e := NTok.ident.inj e
    have up := (S.tags _ ((typeBinders_tag S.shape S.func).mp hn)).2 true rfl
    rcases hs with rfl | rfl
    · exact prelude_ne_upper up e
    · rw [prelude_inj e] at cls
      exact S.binder_prelude hn cls
  | decl n' nm' _ _ _ _ => exact absurd (NTok.ident.inj e).symm (decl_ne_prelude _ _ _)
  | prel nm' hq free res _ =>
    have := prelude_inj (NTok.ident.inj e)
    subst this
    exact ⟨hq, free, res⟩

end Head

/-- Two type names that are type binders or find one declaration or one
nominal type of PRE-1. -/
inductive SameType (pr : Params) (p : Program) (m : ModId) (f₁ : FileId) (d₁ : DeclView) (q₁ : Modules.Path)
    (f₂ : FileId) (d₂ : DeclView) (q₂ : Modules.Path) : Prop
  | binder (n₁ n₂ : String) : q₁ = ⟨.here, [n₁]⟩ → n₁ ∈ typeBinders d₁.header.generics →
      q₂ = ⟨.here, [n₂]⟩ → n₂ ∈ typeBinders d₂.header.generics → SameType pr p m f₁ d₁ q₁ f₂ d₂ q₂
  | decl (r : DeclRef) (e : DeclView) : e.kind.domain = .typeName →
      (∀ x, q₁ = ⟨.here, [x]⟩ → x ∉ typeBinders d₁.header.generics) →
      Modules.resolvePath pr p m f₁ .typeName q₁ = some (.decl r e) →
      (∀ x, q₂ = ⟨.here, [x]⟩ → x ∉ typeBinders d₂.header.generics) →
      Modules.resolvePath pr p m f₂ .typeName q₂ = some (.decl r e) → SameType pr p m f₁ d₁ q₁ f₂ d₂ q₂
  | prel (nm : String) : q₁ = ⟨.here, [nm]⟩ → nm ∉ typeBinders d₁.header.generics →
      Modules.resolvePath pr p m f₁ .typeName q₁ = some (.prelude nm .typeName) →
      q₂ = ⟨.here, [nm]⟩ → nm ∉ typeBinders d₂.header.generics →
      Modules.resolvePath pr p m f₂ .typeName q₂ = some (.prelude nm .typeName) → SameType pr p m f₁ d₁ q₁ f₂ d₂ q₂

/-- Related type names whose lookups succeed name one type. Of two binders
nothing more is needed: neither has a group or parameters. -/
theorem types_same (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) {pt₁ pt₂ : Point}
    {q₁ q₂ : Modules.Path} {k : Nat} (r₁ : TypeRead (NameScope.of pr l3 p m f₁ d₁) pt₁ q₁)
    (r₂ : TypeRead (NameScope.of pr l3 p m f₂ d₂) pt₂ q₂)
    (rel : HeadTok pr p m f₁ d₁ f₂ d₂ (Modules.nameTok (typeGens d₁.header) q₁ k)
      (Modules.nameTok (typeGens d₂.header) q₂ k)) : SameType pr p m f₁ d₁ q₁ f₂ d₂ q₂ := by
  have a := S₁.typeImage r₁ k
  have b := S₂.typeImage r₂ k
  rw [← ntok_of_stokRel rel] at b
  generalize Modules.ntok (Modules.identity pr p m f₁) (typeStreamNames d₁.header)
    (Modules.nameTok (typeGens d₁.header) q₁ k) = t at a b
  cases a with
  | binder x hq hx _ =>
    obtain ⟨y, hq', hy⟩ := b.of_bound
    exact .binder x y hq hx hq' hy
  | applied x s hq hx _ hs =>
    have up := (S₁.tags _ ((typeBinders_tag S₁.shape S₁.func).mp hx)).2 true rfl
    obtain ⟨y, hq', hy⟩ := b.of_binder up hs (S₁.binder_prelude hx)
    exact .binder x y hq hx hq' hy
  | decl n nm e free res hit =>
    obtain ⟨e', free', res', hit'⟩ := b.of_decl S₂
    have same := lookupIn_unique S₁.once S₁.record S₂.record hit hit'
    subst same
    exact .decl (.decl n nm) e (lookupIn_domain hit) free res free' res'
  | prel nm hq free res cls =>
    obtain ⟨hq', free', res'⟩ := b.of_prelude S₂ cls
    exact .prel nm hq free res hq' free' res'

end Agree

/-! ## Functions -/

/-- A function argument's name whose lookup finds an ordinary function. -/
def FnRead (sc : NameScope) (pt : Point) (q : Modules.Path) : Prop :=
  ∃ s t c, lookup sc (fnArgUse q pt s) = .ok (.target t c)

section FunctionNames

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

/-- TYPE-6 condition 3 on a function of the module: PRE-1 declares no
function of its spelling. -/
theorem Side.callable_free (S : Side pr l3 p m f d) {e : DeclView} (vis : e ∈ Modules.visibleDecls p m f)
    (func : e.kind = .func) : DeclClass.function ∉ prelClasses pr l3 e.name := by
  intro mem
  obtain ⟨g, inv⟩ := visible_inventory S.record vis
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_map.mpr ⟨_, inv, rfl⟩ :
    e ∈ (Modules.inventory p m).map (·.2))
  have clean := S.inventory
  unfold type6Inventory at clean
  try dsimp only at clean
  have top := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).1 (i, e) (indexed_iff.mpr hi)
  try dsimp only at top
  unfold topCondition at top
  try dsimp only at top
  split at top
  · cases top
  split at top
  · cases top
  rename_i none3
  have := preludeConflicts_nil none3 .function (by rw [func]; exact List.mem_cons_self) .function mem
  exact absurd this (by decide)

theorem lookupIn_visible {nm : String} {dom : Modules.Domain} {e : DeclView}
    (h : Modules.lookupIn p m f m nm dom = some e) : e ∈ Modules.visibleDecls p m f := by
  unfold Modules.lookupIn at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  exact List.mem_of_find?_eq_some h

/-- What a function argument's name that finds an ordinary function is,
beside its identity. -/
inductive FnImage (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView)
    (pt : Point) (q : Modules.Path) : String → Prop
  | decl (k : ModId) (nm id : String) (e : DeclView) :
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s) = .ok (.target (.decl (.decl k nm) e) c)) →
      Modules.lookupIn p m f k nm .callable = some e → e.kind = .func →
      id = Modules.declarationKey k nm ∨ (id = "prelude::" ++ nm ∧ k = m) →
      FnImage pr l3 p m f d pt q id
  | prel (nm id : String) (dm : Modules.Domain) :
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s) = .ok (.target (.prelude nm dm) c)) →
      .function ∈ prelClasses pr l3 nm →
      id = "prelude::" ++ nm ∨ (id = Modules.declarationKey m nm ∧ Modules.isTypeId nm = true) →
      FnImage pr l3 p m f d pt q id

/-- The identity of a name that finds one of PRE-1's functions. It is the
key of a type of the module where that type has the function's spelling,
which only a `Params` with an uppercase function allows. -/
theorem Side.prelude_identity (S : Side pr l3 p m f d) {q : Modules.Path} {nm : String} {dom dm : Modules.Domain}
    (h : Modules.resolvePath pr p m f dom q = some (.prelude nm dm)) (cls : .function ∈ prelClasses pr l3 nm) :
    Modules.identity pr p m f q = "prelude::" ++ nm ∨
      (Modules.identity pr p m f q = Modules.declarationKey m nm ∧ Modules.isTypeId nm = true) := by
  obtain ⟨n, hq, name⟩ := resolvePath_prelude h
  obtain ⟨last, -, free, -, -⟩ := resolveName_prelude name
  have at' (dom : Modules.Domain) : Modules.resolvePath pr p m f dom q = Modules.resolveName pr p m f dom nm := by
    rw [hq, ← last]
    exact path_here dom nm
  rw [← last] at free
  have callable : Modules.resolveName pr p m f .callable nm = some (.prelude nm .callable) := by
    unfold Modules.resolveName
    rw [free]
    dsimp only
    cases hv : (Modules.visibleDecls p m f).find? (fun e => e.name == nm && e.kind.domain == .callable) with
    | some e =>
      exfalso
      have at₁ := List.find?_some hv
      simp only [Bool.and_eq_true, beq_iff_eq] at at₁
      have func : e.kind = .func := by
        have := domain_of_beq at₁.2
        revert this
        cases e.kind <;> decide
      exact S.callable_free (List.mem_of_find?_eq_some hv) func (by rw [at₁.1]; exact cls)
    | none =>
      dsimp only
      rw [(prelClasses_lexical cls rfl).2]
      all_goals rfl
  unfold Modules.identity
  simp only [at']
  cases ty : Modules.resolveName pr p m f .typeName nm with
  | none =>
    left
    simp only [List.findSome?, ty, callable]
    rfl
  | some t =>
    simp only [List.findSome?, ty]
    unfold Modules.resolveName at ty
    rw [free] at ty
    dsimp only at ty
    split at ty
    · rename_i e hv
      cases ty
      right
      refine ⟨rfl, ?_⟩
      have at₁ := List.find?_some hv
      simp only [Bool.and_eq_true, beq_iff_eq] at at₁
      obtain ⟨g, hg⟩ := visible_member (List.mem_of_find?_eq_some hv)
      rw [← at₁.1]
      exact (member_kind S.source hg).mpr (domain_of_beq at₁.2)
    · split at ty
      · cases ty
        exact .inl rfl
      · cases ty

theorem Side.fnImage (S : Side pr l3 p m f d) {pt : Point} {q : Modules.Path}
    (h : FnRead (NameScope.of pr l3 p m f d) pt q) :
    FnImage pr l3 p m f d pt q (Modules.identity pr p m f q) := by
  obtain ⟨s, t, c, get⟩ := h
  have get' : ∀ s', ∃ c, lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s') = .ok (.target t c) :=
    fun _ => ⟨c, get⟩
  obtain ⟨⟨md, _, res⟩, cls, adm⟩ := lexical_source (by rfl) get
  have res' : Modules.resolvePath pr p m f md q = some t := res
  have adm' : c = .function ∨ c = .fnParam := by simpa [fnArgUse] using adm
  cases t with
  | module k => cases cls
  | variant r e v =>
    have : c = .enumVariant := List.mem_singleton.mp cls
    subst this
    rcases adm' with e | e <;> cases e
  | decl r e =>
    obtain ⟨k, nm, rfl, hit⟩ := resolvePath_found res'
    have cls' : c ∈ kindClasses e.kind := cls
    have func : e.kind = .func := by
      rcases adm' with x | x <;> subst x <;> revert cls' <;> cases e.kind <;> decide
    have dom : md = .callable := by
      have := lookupIn_domain hit
      rw [func] at this
      exact this.symm
    subst dom
    exact .decl k nm _ e get' hit func (S.lower_identity res' (.inl rfl))
  | prelude nm dm =>
    have cls' : c ∈ prelClasses pr l3 nm := cls
    have lex : c.domain = .lexical := by rcases adm' with x | x <;> subst x <;> rfl
    have fn := (prelClasses_lexical cls' lex).1
    subst fn
    exact .prel nm _ dm get' cls' (S.prelude_identity res' cls')

/-- A header's function parameter is a callable local of its declaration,
visible at every point of it. -/
theorem local_of_function {d : DeclView} {g : Generic} (hg : g ∈ d.header.generics) (k : g.kind = "fn") :
    ∃ l ∈ localsOf d, l.name = g.name ∧ l.cls = .fnParam ∧ ∀ stmts pt, l.region.covers stmts pt = true := by
  have mem : headerLocal d.site g.name .callable .fnParam ∈ headerLocals d.site g := by
    simp [headerLocals, k]
  obtain ⟨rest, all⟩ := localDecls_prefix d
  refine ⟨Modules.LocalName.decl (headerLocal d.site g.name .callable .fnParam), ?_, rfl, rfl, ?_⟩
  · unfold localsOf
    rw [all]
    exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, mem⟩), rfl⟩
  · intro stmts pt
    cases pt <;> rfl

/-- A function argument that finds an ordinary function names no function
parameter of the header, which would compete with it. -/
theorem Side.callable_path (S : Side pr l3 p m f d) {pt : Point} {q : Modules.Path}
    (h : FnRead (NameScope.of pr l3 p m f d) pt q) :
    Modules.callableTok (typeGens d.header) q = .path q := by
  unfold Modules.callableTok
  cases hs : q.single? with
  | none => rfl
  | some n =>
    have out : Modules.functionBinder n ∉ typeGens d.header := by
      intro mem
      rw [typeGens_tags] at mem
      obtain ⟨⟨a, v⟩, he, e⟩ := List.mem_map.mp mem
      dsimp only at e
      subst e
      cases v with
      | some v => exact S.tag_ne he (functionBinder_start n)
      | none =>
        obtain ⟨g, hg, tag⟩ := List.mem_flatMap.mp he
        have parts : g.kind = "fn" ∧ g.name = n := by
          unfold headerTag at tag
          split at tag
          · obtain ⟨_, _, e⟩ := List.mem_map.mp tag
            cases congrArg Prod.snd e
          · split at tag
            · rename_i fn
              have e := congrArg Prod.fst (List.mem_singleton.mp tag)
              exact ⟨eq_of_beq fn, (functionBinder_inj e).symm⟩
            · split at tag <;> cases congrArg Prod.snd (List.mem_singleton.mp tag)
        obtain ⟨l, hl, name, cls, covers⟩ := local_of_function hg parts.1
        obtain ⟨s, t, c, get⟩ := h
        have cand : Found.local l ∈ (NameScope.of pr l3 p m f d).candidates (fnArgUse q pt s) := by
          have single : (fnArgUse q pt s).path.single? = some n := hs
          unfold NameScope.candidates
          simp only [single]
          refine List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr
            ⟨hl, ?_⟩, rfl⟩), ?_⟩
          · rw [name, parts.2, cls, covers]
            simp [DeclClass.domain, fnArgUse]
          · show (fnArgUse q pt s).admits.contains l.cls = true
            rw [cls]
            rfl
        rw [PartTypes.single_nonlabel (u := fnArgUse q pt s) (n := n) (by rfl) hs get] at cand
        cases List.mem_singleton.mp cand
    simp [out]

/-- Two function arguments that find one function. -/
inductive SameFunction (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f₁ : FileId) (d₁ : DeclView)
    (pt₁ : Point) (q₁ : Modules.Path) (f₂ : FileId) (d₂ : DeclView) (pt₂ : Point) (q₂ : Modules.Path) : Prop
  | decl (k : ModId) (nm : String) (e : DeclView) :
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f₁ d₁) (fnArgUse q₁ pt₁ s) = .ok (.target (.decl (.decl k nm) e) c)) →
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f₂ d₂) (fnArgUse q₂ pt₂ s) = .ok (.target (.decl (.decl k nm) e) c)) →
      SameFunction pr l3 p m f₁ d₁ pt₁ q₁ f₂ d₂ pt₂ q₂
  | prel (nm : String) (dm₁ dm₂ : Modules.Domain) :
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f₁ d₁) (fnArgUse q₁ pt₁ s) = .ok (.target (.prelude nm dm₁) c)) →
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f₂ d₂) (fnArgUse q₂ pt₂ s) = .ok (.target (.prelude nm dm₂) c)) →
      SameFunction pr l3 p m f₁ d₁ pt₁ q₁ f₂ d₂ pt₂ q₂

variable {f₁ f₂ : FileId} {d₁ d₂ : DeclView}

/-- Function arguments of one identity find one function. -/
theorem functions_same (S₁ : Side pr l3 p m f₁ d₁)
    (S₂ : Side pr l3 p m f₂ d₂) {pt₁ pt₂ : Point} {q₁ q₂ : Modules.Path}
    (r₁ : FnRead (NameScope.of pr l3 p m f₁ d₁) pt₁ q₁) (r₂ : FnRead (NameScope.of pr l3 p m f₂ d₂) pt₂ q₂)
    (same : Modules.identity pr p m f₁ q₁ = Modules.identity pr p m f₂ q₂) :
    SameFunction pr l3 p m f₁ d₁ pt₁ q₁ f₂ d₂ pt₂ q₂ := by
  have a := S₁.fnImage r₁
  have b := S₂.fnImage r₂
  rw [← same] at b
  generalize Modules.identity pr p m f₁ q₁ = id at a b
  have lower {f : FileId} {k nm} {e : DeclView} (hit : Modules.lookupIn p m f k nm .callable = some e) :
      Modules.isTypeId nm = false := by
    cases x : Modules.isTypeId nm
    · rfl
    · cases (lookupIn_kind S₁.source hit).mp x
  have cross {f : FileId} {d : DeclView} (S : Side pr l3 p m f d) {k nm nm' id} {e : DeclView}
      (hit : Modules.lookupIn p m f k nm .callable = some e) (func : e.kind = .func)
      (cls : .function ∈ prelClasses pr l3 nm')
      (h : id = Modules.declarationKey k nm ∨ (id = "prelude::" ++ nm ∧ k = m))
      (h' : id = "prelude::" ++ nm' ∨ (id = Modules.declarationKey m nm' ∧ Modules.isTypeId nm' = true)) :
      False := by
    rcases h with x | ⟨x, own⟩ <;> rcases h' with y | ⟨y, up⟩ <;> have e' := x.symm.trans y
    · exact decl_ne_prelude _ _ _ e'
    · have := (Names.key_injective e').2
      rw [← this, lower hit] at up
      cases up
    · have := prelude_inj e'
      subst this own
      have name := lookupIn_name hit
      subst name
      exact S.callable_free (lookupIn_visible hit) func cls
    · exact decl_ne_prelude _ _ _ e'.symm
  cases a with
  | decl k nm _ e get hit func hid =>
    cases b with
    | decl k' nm' _ e' get' hit' _ hid' =>
      obtain ⟨rfl, rfl⟩ := lower_key hid hid'
      have eq := lookupIn_unique S₁.once S₁.record S₂.record hit hit'
      subst eq
      exact .decl k nm e get get'
    | prel nm' _ dm get' cls hid' => exact (cross S₁ hit func cls hid hid').elim
  | prel nm _ dm get cls hid =>
    cases b with
    | decl k' nm' _ e' get' hit' func hid' => exact (cross S₂ hit' func cls hid' hid).elim
    | prel nm' _ dm' get' cls' hid' =>
      have key : nm = nm' := by
        rcases hid with x | ⟨x, _⟩ <;> rcases hid' with y | ⟨y, _⟩ <;> have e' := x.symm.trans y
        · exact prelude_inj e'
        · exact absurd e'.symm (decl_ne_prelude _ _ _)
        · exact absurd e' (decl_ne_prelude _ _ _)
        · exact (Names.key_injective e').2
      subst key
      exact .prel nm dm dm' get get'

end FunctionNames

end L3
end Kernel
