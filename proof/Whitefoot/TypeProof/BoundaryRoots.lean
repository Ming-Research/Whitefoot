import Whitefoot.TypeProof.BoundaryDecode
import Whitefoot.TypeProof.BoundaryGroups
import Whitefoot.TypeProof.ConstsTraced

/-! # The roots of an interface declaration and of its definition (#1670)

MOD-15 makes the normal forms of an interface declaration and of its
definition equal. This file reads that equality back to what the two
headers write. `TokRel` relates two written tokens that name the same
things, `takeItems_rel` cuts two related streams into related items, and
`rootsCorrespond` gives each root of the interface declaration a related
root of the definition. -/

namespace Kernel
namespace L3

open Modules (WTok TyW NTok STok CTerm ConstW Params ModId FileId DeclView Program Generic Sig Param FnSigW)

/-! ## The tokens the source format admits -/

/-- What `SourceRecord.arguments` requires of one token. -/
def SourceToken : WTok → Prop
  | .prim kw => (primTy kw).isSome = true
  | .name q _ => SourceRecord.typePath q = true
  | .const c => SourceRecord.constArgument c = true
  | .fnArg q _ a => SourceRecord.callablePath q a = true
  | .run => True

/-- An operator of a const argument is one character, spelled with its mode
as `infix_op` writes it. -/
theorem SourceToken.op {c : ConstW} (h : SourceToken (.const c)) {o mode : String} {r : CTerm}
    (e : c.op = some (o, mode, r)) :
    o.length = 1 ∧ (production? "infix_op").any (fun p => p.rhs.atoms.contains (o ++ mode)) = true := by
  have h' : SourceRecord.constArgument c = true := h
  unfold SourceRecord.constArgument at h'
  rw [e] at h'
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'.2.1

theorem SourceToken.valid {t : WTok} (h : SourceToken t) : Valid t := by
  cases t with
  | prim kw => exact h
  | const c =>
    intro o mode r e
    exact op_lit (h.op e).2
  | name q k => exact True.intro
  | fnArg q k a => exact True.intro
  | run => exact True.intro

theorem arguments_tokens {w : TyW} {n : Nat} (h : SourceRecord.arguments n w = true) :
    ∀ t ∈ w, SourceToken t := by
  induction w generalizing n with
  | nil => intro t m; cases m
  | cons t w ih =>
    cases n with
    | zero => simp [SourceRecord.arguments] at h
    | succ n =>
      rw [List.forall_mem_cons]
      cases t <;> simp only [SourceRecord.arguments, Bool.and_eq_true] at h
      all_goals first
        | exact ⟨h.1, ih h.2⟩
        | contradiction

theorem typeTokens_tokens {w : TyW} (h : SourceRecord.typeTokens w = true) : ∀ t ∈ w, SourceToken t := by
  cases w with
  | nil => contradiction
  | cons t w =>
    rw [List.forall_mem_cons]
    cases t <;> simp only [SourceRecord.typeTokens, Bool.and_eq_true, List.isEmpty_iff] at h
    all_goals first
      | exact ⟨h.1, arguments_tokens h.2⟩
      | exact ⟨h.1, by rw [h.2]; intro t m; cases m⟩
      | contradiction

theorem signature_tokens {ps rs : List Param} {p : Param} (h : SourceRecord.signature ps rs = true)
    (m : p ∈ ps ++ rs) : ∀ t ∈ p.ty, SourceToken t := by
  obtain ⟨pars, results⟩ := Bool.and_eq_true_iff.mp h
  rcases List.mem_append.mp m with hp | hr
  · have good := List.all_eq_true.mp pars p hp
    unfold SourceRecord.parameter at good
    split at good
    · rename_i ts eq
      rw [eq, List.forall_mem_cons]
      exact ⟨True.intro, typeTokens_tokens (Bool.and_eq_true_iff.mp good).2⟩
    · exact typeTokens_tokens (Bool.and_eq_true_iff.mp good).2
  · exact typeTokens_tokens (Bool.and_eq_true_iff.mp (List.all_eq_true.mp results p hr)).2

/-! ## Related tokens -/

/-- Two signature tokens that normalize to one: one literal, two generic
binders at one position, or two paths of one identity. -/
inductive StokRel (res₁ : Modules.Path → String) (g₁ : List String) (res₂ : Modules.Path → String)
    (g₂ : List String) : STok → STok → Prop
  | lit (s : String) : StokRel res₁ g₁ res₂ g₂ (.lit s) (.lit s)
  | binder {a b : String} : a ∈ g₁ → b ∈ g₂ → Modules.indexOf a g₁ = Modules.indexOf b g₂ →
      StokRel res₁ g₁ res₂ g₂ (.binder a) (.binder b)
  | path {p q : Modules.Path} : res₁ p = res₂ q → StokRel res₁ g₁ res₂ g₂ (.path p) (.path q)

/-- The operations of two related const arguments: none on both sides, or
one operator with one mode and related second terms. -/
inductive OpRel (res₁ : Modules.Path → String) (g₁ : List String) (res₂ : Modules.Path → String)
    (g₂ : List String) : Option (String × String × CTerm) → Option (String × String × CTerm) → Prop
  | none : OpRel res₁ g₁ res₂ g₂ none none
  | some {o mode : String} {r s : CTerm} : StokRel res₁ g₁ res₂ g₂ (termStok g₁ r) (termStok g₂ s) →
      OpRel res₁ g₁ res₂ g₂ (some (o, mode, r)) (some (o, mode, s))

/-- Two written tokens that name the same things, the first read with the
identities `res₁` and the binders `g₁`, the second with `res₂` and `g₂`.
Identity texts and binder positions alone do not tell a type name written
alone from a const argument that is one name, so the last two constructors
relate those two forms. Neither form has arguments of its own. -/
inductive TokRel (res₁ : Modules.Path → String) (g₁ : List String) (res₂ : Modules.Path → String)
    (g₂ : List String) : WTok → WTok → Prop
  | prim (kw : String) : TokRel res₁ g₁ res₂ g₂ (.prim kw) (.prim kw)
  | name {p q : Modules.Path} {k : Nat} :
      StokRel res₁ g₁ res₂ g₂ (Modules.nameTok g₁ p k) (Modules.nameTok g₂ q k) →
      TokRel res₁ g₁ res₂ g₂ (.name p k) (.name q k)
  | const {a b : ConstW} : StokRel res₁ g₁ res₂ g₂ (termStok g₁ a.left) (termStok g₂ b.left) →
      OpRel res₁ g₁ res₂ g₂ a.op b.op → TokRel res₁ g₁ res₂ g₂ (.const a) (.const b)
  | fnArg {p q : Modules.Path} {k a : Nat} : res₁ p = res₂ q →
      TokRel res₁ g₁ res₂ g₂ (.fnArg p k a) (.fnArg q k a)
  | run : TokRel res₁ g₁ res₂ g₂ .run .run
  | nameConst {p : Modules.Path} {s : String} :
      StokRel res₁ g₁ res₂ g₂ (Modules.nameTok g₁ p 0) (termStok g₂ (.name s)) →
      TokRel res₁ g₁ res₂ g₂ (.name p 0) (.const ⟨.name s, none⟩)
  | constName {s : String} {q : Modules.Path} :
      StokRel res₁ g₁ res₂ g₂ (termStok g₁ (.name s)) (Modules.nameTok g₂ q 0) →
      TokRel res₁ g₁ res₂ g₂ (.const ⟨.name s, none⟩) (.name q 0)

/-! ## The parts of an image -/

theorem nameTok_binder {g : List String} {q : Modules.Path} {k : Nat} {x : String}
    (h : Modules.nameTok g q k = .binder x) : x ∈ g := by
  unfold Modules.nameTok at h
  split at h
  · split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true] at c
      simpa using c.2
    · cases h
  · cases h

theorem termStok_binder {g : List String} {t : CTerm} {x : String} (h : termStok g t = .binder x) :
    x ∈ g := by
  cases t with
  | num n =>
    change STok.lit _ = STok.binder x at h
    cases h
  | name s =>
    simp only [termStok] at h
    split at h
    · rename_i c
      cases h
      simpa using c
    · cases h

theorem nameTok_nonlit (g : List String) (q : Modules.Path) (k : Nat) :
    ∀ s, Modules.nameTok g q k ≠ .lit s := by
  intro s h
  unfold Modules.nameTok at h
  split at h
  · split at h <;> cases h
  · cases h

theorem ntok_binder {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = []) {b : String}
    (h : b ∈ ns.gens) : Modules.ntok res ns (.binder b) = .bound (Modules.indexOf b ns.gens) := by
  simp [Modules.ntok, Modules.ntok0, hat, h]

/-- Equal normal forms come from related tokens, where every binder is one
of the generic binders. -/
theorem stokRel_of_ntok {res₁ res₂ : Modules.Path → String} {ns₁ ns₂ : Modules.Names}
    (h₁ : ns₁.atoms = []) (h₂ : ns₂.atoms = []) {a b : STok} (wa : ∀ x, a = .binder x → x ∈ ns₁.gens)
    (wb : ∀ x, b = .binder x → x ∈ ns₂.gens) (e : Modules.ntok res₁ ns₁ a = Modules.ntok res₂ ns₂ b) :
    StokRel res₁ ns₁.gens res₂ ns₂.gens a b := by
  cases a with
  | lit s =>
    cases b with
    | lit t =>
      rw [ntok_lit, ntok_lit] at e
      cases e
      exact .lit s
    | path q =>
      rw [ntok_lit, ntok_path] at e
      cases e
    | binder y =>
      rw [ntok_lit, ntok_binder h₂ (wb y rfl)] at e
      cases e
  | path p =>
    cases b with
    | lit t =>
      rw [ntok_lit, ntok_path] at e
      cases e
    | path q =>
      rw [ntok_path, ntok_path] at e
      exact .path (NTok.ident.inj e)
    | binder y =>
      rw [ntok_path, ntok_binder h₂ (wb y rfl)] at e
      cases e
  | binder x =>
    rw [ntok_binder h₁ (wa x rfl)] at e
    cases b with
    | lit t =>
      rw [ntok_lit] at e
      cases e
    | path q =>
      rw [ntok_path] at e
      cases e
    | binder y =>
      rw [ntok_binder h₂ (wb y rfl)] at e
      exact .binder (wa x rfl) (wb y rfl) (NTok.bound.inj e)

/-- The literal that carries a type name's or function's argument count. -/
def countLit (k : Nat) : NTok := .lit s!"<{k}>"

/-- The literal that carries a function argument's qualifier count. -/
def qualifierLit (a : Nat) : NTok := .lit s!"qualifier<{a}>"

theorem countLit_inj {j k : Nat} (h : countLit j = countLit k) : j = k := by
  have h' : "<" ++ toString j ++ ">" = "<" ++ toString k ++ ">" := NTok.lit.inj h
  have l := congrArg String.toList h'
  simp only [String.toList_append] at l
  exact Nat.repr_inj.mp (String.toList_injective (List.append_cancel_left (List.append_cancel_right l)))

theorem qualifierLit_inj {j k : Nat} (h : qualifierLit j = qualifierLit k) : j = k := by
  have h' : "qualifier<" ++ toString j ++ ">" = "qualifier<" ++ toString k ++ ">" := NTok.lit.inj h
  have l := congrArg String.toList h'
  simp only [String.toList_append] at l
  exact Nat.repr_inj.mp (String.toList_injective (List.append_cancel_left (List.append_cancel_right l)))

theorem qualifierLit_ne {a k : Nat} : qualifierLit a ≠ countLit k := by
  intro h
  have h' : "qualifier<" ++ toString a ++ ">" = "<" ++ toString k ++ ">" := NTok.lit.inj h
  have l := congrArg (fun s : String => s.toList.head?) h'
  have q : "qualifier<".toList.head? = some 'q' := by decide
  have c : "<".toList.head? = some '<' := by decide
  simp only [String.toList_append, List.head?_append, q, c, Option.some_or] at l
  exact absurd l (by decide)

def countTail (k : Nat) : List NTok := if k = 0 then [] else [countLit k]

def qualifierTail (a : Nat) : List NTok := if a = 0 then [] else [qualifierLit a]

theorem angles_eq (a k : Nat) : angles a k = qualifierTail a ++ countTail k := by
  by_cases ha : a = 0 <;> by_cases hk : k = 0 <;>
    simp [angles, qualifierTail, countTail, qualifierLit, countLit, ha, hk]

theorem tails_inj {a k b j : Nat} (h : qualifierTail a ++ countTail k = qualifierTail b ++ countTail j) :
    a = b ∧ k = j := by
  unfold qualifierTail countTail at h
  by_cases ha : a = 0 <;> by_cases hk : k = 0 <;> by_cases hb : b = 0 <;> by_cases hj : j = 0 <;>
    simp only [ha, hk, hb, hj, if_true, if_false, List.nil_append, List.cons_append, List.cons.injEq,
      reduceCtorEq, and_true, and_false, true_and] at h
  all_goals first
    | contradiction
    | exact ⟨ha.trans hb.symm, hk.trans hj.symm⟩
    | exact ⟨ha.trans hb.symm, countLit_inj h⟩
    | exact ⟨qualifierLit_inj h, hk.trans hj.symm⟩
    | exact ⟨qualifierLit_inj h.1, countLit_inj h.2⟩
    | exact absurd h qualifierLit_ne
    | exact absurd h.symm qualifierLit_ne

theorem countTail_inj {j k : Nat} (h : countTail j = countTail k) : j = k :=
  (tails_inj (a := 0) (b := 0) (by rw [h])).2

theorem countTail_nil {k : Nat} (h : countTail k = []) : k = 0 := by
  unfold countTail at h
  split at h
  · assumption
  · cases h

theorem countTail_short {k : Nat} {x y : NTok} {r : List NTok} (h : countTail k = x :: y :: r) : False := by
  unfold countTail at h
  split at h <;> cases h

/-- The first token of an image. -/
def imgHead (res : Modules.Path → String) (ns : Modules.Names) : WTok → NTok
  | .prim kw => .lit kw
  | .name q k => Modules.ntok res ns (Modules.nameTok ns.gens q k)
  | .const c => Modules.ntok res ns (termStok ns.gens c.left)
  | .fnArg .. => .lit "fn"
  | .run => .lit "[]"

/-- The rest of an image. -/
def imgTail (res : Modules.Path → String) (ns : Modules.Names) : WTok → List NTok
  | .name _ k => countTail k
  | .const c => (constTail ns.gens c).map (Modules.ntok res ns)
  | .fnArg q k a => .ident (res q) :: (qualifierTail a ++ countTail k)
  | _ => []

theorem tokImg_parts (res : Modules.Path → String) (ns : Modules.Names) (t : WTok) :
    tokImg res ns t = imgHead res ns t :: imgTail res ns t := by
  cases t with
  | prim kw => rfl
  | name q k =>
    cases k with
    | zero => exact tokImg_name_zero q
    | succ k => exact tokImg_name_succ q k
  | const c => exact tokImg_cons (const_toks ns.gens c)
  | fnArg q k a =>
    rw [tokImg_fnArg, angles_eq]
    rfl
  | run => rfl

theorem primitiveTable_letters :
    primitiveTable.all (fun x => x.1.toList.any (fun c => !c.isDigit)) = true := by decide +kernel

theorem prim_ne_numeral {kw : String} (h : (primTy kw).isSome = true) (n : Nat) :
    NTok.lit kw ≠ NTok.lit (toString n) := by
  intro e
  have e' : kw = toString n := NTok.lit.inj e
  unfold primTy at h
  cases hf : primitiveTable.find? (·.1 == kw) with
  | none => simp [hf] at h
  | some x =>
    have hk : x.1 = kw := by simpa using List.find?_some hf
    have letters := List.all_eq_true.mp primitiveTable_letters x (List.mem_of_find?_eq_some hf)
    obtain ⟨c, hc, digit⟩ := List.any_eq_true.mp letters
    rw [hk, e'] at hc
    rw [digits_toList n c hc] at digit
    cases digit

theorem prim_ne_run {kw : String} (h : (primTy kw).isSome = true) : NTok.lit kw ≠ NTok.lit "[]" := by
  intro e
  have : kw = "[]" := NTok.lit.inj e
  subst this
  exact absurd h (by decide +kernel)

theorem numeral_ne_run (n : Nat) : NTok.lit (toString n) ≠ NTok.lit "[]" := by
  intro h
  have e : toString n = "[]" := NTok.lit.inj h
  have hb : '[' ∈ (toString n).toList := by
    rw [e]
    decide
  exact absurd (digits_toList n '[' hb) (by decide)

section Heads

variable {res : Modules.Path → String} {ns : Modules.Names}

theorem nameImg_nonlit (hat : ns.atoms = []) (q : Modules.Path) (k : Nat) (s : String) :
    Modules.ntok res ns (Modules.nameTok ns.gens q k) ≠ .lit s :=
  ntok_nonlit hat _ (nameTok_nonlit ns.gens q k) s

theorem termImg_ne_prim (hat : ns.atoms = []) (t : CTerm) {kw : String} (h : (primTy kw).isSome = true) :
    Modules.ntok res ns (termStok ns.gens t) ≠ .lit kw := by
  cases t with
  | num n => exact fun e => prim_ne_numeral h n e.symm
  | name s => exact ntok_nonlit hat _ (termStok_nonlit ns.gens s) _

theorem termImg_ne_run (hat : ns.atoms = []) (t : CTerm) :
    Modules.ntok res ns (termStok ns.gens t) ≠ .lit "[]" := by
  cases t with
  | num n => exact numeral_ne_run n
  | name s => exact ntok_nonlit hat _ (termStok_nonlit ns.gens s) _

end Heads

theorem op_split {o₁ o₂ m₁ m₂ : String} (h₁ : o₁.length = 1) (h₂ : o₂.length = 1)
    (e : o₁ ++ m₁ = o₂ ++ m₂) : o₁ = o₂ ∧ m₁ = m₂ := by
  have l := congrArg String.toList e
  simp only [String.toList_append] at l
  have len : o₁.toList.length = o₂.toList.length := by
    rw [String.length_toList, String.length_toList, h₁, h₂]
  obtain ⟨x, y⟩ := List.append_inj l len
  exact ⟨String.toList_injective x, String.toList_injective y⟩

/-- Two source tokens with one image are related. -/
theorem tokRel_of_images {res₁ res₂ : Modules.Path → String} {ns₁ ns₂ : Modules.Names}
    (h₁ : ns₁.atoms = []) (h₂ : ns₂.atoms = []) {a b : WTok} (sa : SourceToken a) (sb : SourceToken b)
    (e : tokImg res₁ ns₁ a = tokImg res₂ ns₂ b) : TokRel res₁ ns₁.gens res₂ ns₂.gens a b := by
  rw [tokImg_parts, tokImg_parts] at e
  obtain ⟨hh, ht⟩ := List.cons.inj e
  cases a with
  | prim kw =>
    cases b with
    | prim kw' =>
      have same : kw = kw' := NTok.lit.inj hh
      subst same
      exact .prim kw
    | name q k => exact absurd hh.symm (nameImg_nonlit h₂ q k kw)
    | const c => exact absurd hh.symm (termImg_ne_prim h₂ c.left sa)
    | fnArg q k a => exact absurd hh (prim_ne_fn sa)
    | run => exact absurd hh (prim_ne_run sa)
  | name p j =>
    cases b with
    | prim kw => exact absurd hh (nameImg_nonlit h₁ p j kw)
    | name q k =>
      have same : j = k := countTail_inj ht
      subst same
      exact .name (stokRel_of_ntok h₁ h₂ (fun _ => nameTok_binder) (fun _ => nameTok_binder) hh)
    | const c =>
      obtain ⟨l, op⟩ := c
      cases op with
      | none =>
        have zero : j = 0 := countTail_nil ht
        subst zero
        cases l with
        | num n => exact absurd hh (nameImg_nonlit h₁ p 0 (toString n))
        | name s =>
          exact .nameConst (stokRel_of_ntok h₁ h₂ (fun _ => nameTok_binder) (fun _ => termStok_binder) hh)
      | some x =>
        obtain ⟨o, mode, r⟩ := x
        exact (countTail_short ht).elim
    | fnArg q k a => exact absurd hh (nameImg_nonlit h₁ p j "fn")
    | run => exact absurd hh (nameImg_nonlit h₁ p j "[]")
  | const c =>
    cases b with
    | prim kw => exact absurd hh (termImg_ne_prim h₁ c.left sb)
    | name q k =>
      obtain ⟨l, op⟩ := c
      cases op with
      | none =>
        have zero : k = 0 := countTail_nil ht.symm
        subst zero
        cases l with
        | num n => exact absurd hh.symm (nameImg_nonlit h₂ q 0 (toString n))
        | name s =>
          exact .constName (stokRel_of_ntok h₁ h₂ (fun _ => termStok_binder) (fun _ => nameTok_binder) hh)
      | some x =>
        obtain ⟨o, mode, r⟩ := x
        exact (countTail_short ht.symm).elim
    | const c' =>
      have left := stokRel_of_ntok h₁ h₂ (fun _ => termStok_binder) (fun _ => termStok_binder) hh
      obtain ⟨l, op⟩ := c
      obtain ⟨l', op'⟩ := c'
      cases op with
      | none =>
        cases op' with
        | none => exact .const left .none
        | some x => simp [imgTail, constTail] at ht
      | some x =>
        cases op' with
        | none => simp [imgTail, constTail] at ht
        | some y =>
          obtain ⟨o, mode, r⟩ := x
          obtain ⟨o', mode', r'⟩ := y
          have ht' : [NTok.lit (o ++ mode), Modules.ntok res₁ ns₁ (termStok ns₁.gens r)] =
              [NTok.lit (o' ++ mode'), Modules.ntok res₂ ns₂ (termStok ns₂.gens r')] := ht
          obtain ⟨ho, hr⟩ := List.cons.inj ht'
          obtain ⟨eo, em⟩ := op_split (sa.op rfl).1 (sb.op rfl).1 (NTok.lit.inj ho)
          subst eo
          subst em
          exact .const left (.some (stokRel_of_ntok h₁ h₂ (fun _ => termStok_binder)
            (fun _ => termStok_binder) (List.cons.inj hr).1))
    | fnArg q k a => exact absurd hh (termImg_ne_fn h₁ c.left)
    | run => exact absurd hh (termImg_ne_run h₁ c.left)
  | fnArg p j a =>
    cases b with
    | prim kw => exact absurd hh.symm (prim_ne_fn sb)
    | name q k => exact absurd hh.symm (nameImg_nonlit h₂ q k "fn")
    | const c => exact absurd hh.symm (termImg_ne_fn h₂ c.left)
    | fnArg q k b =>
      obtain ⟨hi, tails⟩ := List.cons.inj ht
      obtain ⟨ea, ek⟩ := tails_inj tails
      subst ea
      subst ek
      exact .fnArg (NTok.ident.inj hi)
    | run => exact absurd hh (by decide : NTok.lit "fn" ≠ NTok.lit "[]")
  | run =>
    cases b with
    | prim kw => exact absurd hh.symm (prim_ne_run sb)
    | name q k => exact absurd hh.symm (nameImg_nonlit h₂ q k "[]")
    | const c => exact absurd hh.symm (termImg_ne_run h₂ c.left)
    | fnArg q k a => exact absurd hh (by decide : NTok.lit "[]" ≠ NTok.lit "fn")
    | run => exact .run

/-! ## Lists related element by element -/

namespace Pointwise

variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem imp_mem {R' : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : Pointwise R l₁ l₂)
    (f : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b → R' a b) : Pointwise R' l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons (f _ List.mem_cons_self _ List.mem_cons_self r)
      (ih fun a ha b hb => f a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem length_eq {l₁ : List α} {l₂ : List β} (h : Pointwise R l₁ l₂) : l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

theorem append {l₁ m₁ : List α} {l₂ m₂ : List β} (h : Pointwise R l₁ l₂) (k : Pointwise R m₁ m₂) :
    Pointwise R (l₁ ++ m₁) (l₂ ++ m₂) := by
  induction h with
  | nil => exact k
  | cons r _ ih => exact .cons r ih

theorem flatMap {f : α → List γ} {g : β → List δ} {l₁ : List α} {l₂ : List β} (h : Pointwise R l₁ l₂)
    (each : ∀ a b, R a b → Pointwise S (f a) (g b)) : Pointwise S (l₁.flatMap f) (l₂.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (each _ _ r).append ih

theorem flatten {l₁ : List (List α)} {l₂ : List (List β)} (h : Pointwise (Pointwise R) l₁ l₂) :
    Pointwise R l₁.flatten l₂.flatten := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    rw [List.flatten_cons, List.flatten_cons]
    exact r.append ih

theorem map {f : α → γ} {g : β → δ} {l₁ : List α} {l₂ : List β} (h : Pointwise R l₁ l₂)
    (each : ∀ a b, R a b → S (f a) (g b)) : Pointwise S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (each _ _ r) ih

theorem of_map {f : α → γ} {g : β → γ} : ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g →
    Pointwise (fun a b => f a = g b) l₁ l₂
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l₁, b :: l₂, h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨x, y⟩ := List.cons.inj h
    exact .cons x (of_map y)

theorem getElem? {l₁ : List α} {l₂ : List β} (h : Pointwise R l₁ l₂) {i : Nat} {a : α}
    (ha : l₁[i]? = some a) : ∃ b, l₂[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons r _ ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at ha
      cases ha
      exact ⟨_, List.getElem?_cons_zero, r⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at ha
      obtain ⟨b, hb, rel⟩ := ih ha
      exact ⟨b, by rw [List.getElem?_cons_succ]; exact hb, rel⟩

end Pointwise

/-- Two written types with one normalized stream are related token by token. -/
theorem tokRel_of_toks {res₁ res₂ : Modules.Path → String} {ns₁ ns₂ : Modules.Names}
    (h₁ : ns₁.atoms = []) (h₂ : ns₂.atoms = []) {w₁ w₂ : TyW} (s₁ : ∀ t ∈ w₁, SourceToken t)
    (s₂ : ∀ t ∈ w₂, SourceToken t)
    (e : (w₁.toks ns₁.gens).map (Modules.ntok res₁ ns₁) = (w₂.toks ns₂.gens).map (Modules.ntok res₂ ns₂)) :
    Pointwise (TokRel res₁ ns₁.gens res₂ ns₂.gens) w₁ w₂ := by
  rw [toks_map, toks_map] at e
  exact (decode_images h₁ h₂ w₁ w₂ (fun t m => (s₁ t m).valid) (fun t m => (s₂ t m).valid) e).imp_mem
    fun a ha b hb same => tokRel_of_images h₁ h₂ (s₁ a ha) (s₂ b hb) same

/-! ## Taking items from related streams -/

open Traced (innerOf take_cons)

/-- Related tokens are followed by equally many items of their own. -/
theorem TokRel.inner_eq {res₁ res₂ : Modules.Path → String} {g₁ g₂ : List String} {a b : WTok}
    (h : TokRel res₁ g₁ res₂ g₂ a b) : innerOf a = innerOf b := by
  cases h <;> rfl

/-- Both results of `takeItems` are `none`, or both are items and a rest
related token by token. -/
inductive TakeRel (R : WTok → WTok → Prop) : Option (List TyW × TyW) → Option (List TyW × TyW) → Prop
  | none : TakeRel R none none
  | some {xs ys : List TyW} {r s : TyW} : Pointwise (Pointwise R) xs ys → Pointwise R r s →
      TakeRel R (some (xs, r)) (some (ys, s))

/-- `takeItems` cuts related streams at the same places, for every relation
that keeps the child count. -/
theorem takeItems_rel {R : WTok → WTok → Prop} (count : ∀ a b, R a b → innerOf a = innerOf b) :
    ∀ (fuel n : Nat) {w₁ w₂ : TyW}, Pointwise R w₁ w₂ →
      TakeRel R (takeItems fuel n w₁) (takeItems fuel n w₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n w₁ w₂ h
    cases n with
    | zero =>
      simp only [takeItems]
      exact .some .nil h
    | succ n =>
      simp only [takeItems]
      exact .none
  | succ fuel ih =>
    intro n w₁ w₂ h
    cases n with
    | zero =>
      simp only [takeItems]
      exact .some .nil h
    | succ n =>
      cases h with
      | nil =>
        simp only [takeItems]
        exact .none
      | cons r tail =>
        rename_i a b l₁ l₂
        rw [take_cons, take_cons, ← count _ _ r]
        have first := ih (innerOf a) tail
        generalize takeItems fuel (innerOf a) l₁ = x at first ⊢
        generalize takeItems fuel (innerOf a) l₂ = y at first ⊢
        cases first with
        | none => exact .none
        | some subs rest =>
          rename_i xs ys r₁ r₂
          have next := ih n rest
          simp only
          generalize takeItems fuel n r₁ = x at next ⊢
          generalize takeItems fuel n r₂ = y at next ⊢
          cases next with
          | none => exact .none
          | some more rest' => exact .some (.cons (.cons r subs.flatten) more) rest'

/-- The readers of written applications take items at the fuel one more than
the length of the stream, which related streams share. -/
theorem takeItems_rel_length {R : WTok → WTok → Prop} (count : ∀ a b, R a b → innerOf a = innerOf b)
    (n : Nat) {w₁ w₂ : TyW} (h : Pointwise R w₁ w₂) :
    TakeRel R (takeItems (w₁.length + 1) n w₁) (takeItems (w₂.length + 1) n w₂) := by
  rw [← h.length_eq]
  exact takeItems_rel count _ n h

/-! ## The types MOD-15 compares -/

/-- The binders `normalize` reads a written type with: a function parameter
is masked at its position. -/
def typeGens (s : Sig) : List String :=
  s.generics.flatMap fun g =>
    if g.kind == "interface" then g.binders else if g.kind == "fn" then [""] else [g.name]

/-- The names `normalize` reads a written type with. -/
def typeStreamNames (s : Sig) : Modules.Names :=
  { Modules.contractNames (Modules.genericBinders s.generics) ((s.params ++ s.results).map (·.name)) s.clauses with
    gens := typeGens s, atoms := [] }

/-- A written type's normalized stream in the signature `s`. -/
def typeStream (res : Modules.Path → String) (s : Sig) (w : TyW) : List NTok :=
  (w.toks (typeGens s)).map (Modules.ntok res (typeStreamNames s))

/-- A generic parameter's normal form in the signature `s`. -/
def normalGeneric (res : Modules.Path → String) (s : Sig) (g : Generic) : Modules.NGeneric :=
  let ty (ts : List STok) := ts.map (Modules.ntok res (typeStreamNames s))
  { kind := g.kind, bounds := g.ntoks (typeGens s) ty,
    sig := g.nsig res (Modules.genericBinders s.generics) (typeGens s) ty }

theorem normalize_params (res : Modules.Path → String) (s : Sig) :
    (Modules.normalize res s).params =
      s.params.map fun x => { name := x.name, kind := x.kind, ty := typeStream res s x.ty } := rfl

theorem normalize_results (res : Modules.Path → String) (s : Sig) :
    (Modules.normalize res s).results =
      s.results.map fun x => { name := x.name, kind := "", ty := typeStream res s x.ty } := rfl

theorem normalize_generics (res : Modules.Path → String) (s : Sig) :
    (Modules.normalize res s).generics = s.generics.map (normalGeneric res s) := rfl

/-- The relation of the tokens of two signatures' written types. -/
abbrev SigTokRel (res₁ : Modules.Path → String) (s₁ : Sig) (res₂ : Modules.Path → String) (s₂ : Sig) :
    WTok → WTok → Prop :=
  TokRel res₁ (typeGens s₁) res₂ (typeGens s₂)

/-- Two roots of a header: source tokens written at no statement, related
token by token. -/
structure RootRel (res₁ : Modules.Path → String) (s₁ : Sig) (res₂ : Modules.Path → String) (s₂ : Sig)
    (a b : ConstRoot) : Prop where
  point₁ : a.1 = none
  point₂ : b.1 = none
  tokens₁ : ∀ t ∈ a.2.1, SourceToken t
  tokens₂ : ∀ t ∈ b.2.1, SourceToken t
  related : Pointwise (SigTokRel res₁ s₁ res₂ s₂) a.2.1 b.2.1

section Signatures

variable {res₁ res₂ : Modules.Path → String} {s₁ s₂ : Sig}

theorem rootRel_of_stream {w₁ w₂ : TyW} (t₁ : ∀ t ∈ w₁, SourceToken t) (t₂ : ∀ t ∈ w₂, SourceToken t)
    (e : typeStream res₁ s₁ w₁ = typeStream res₂ s₂ w₂) (x y : Modules.Site) :
    RootRel res₁ s₁ res₂ s₂ (none, w₁, x) (none, w₂, y) :=
  ⟨rfl, rfl, t₁, t₂,
    tokRel_of_toks (ns₁ := typeStreamNames s₁) (ns₂ := typeStreamNames s₂) rfl rfl t₁ t₂ e⟩

/-- The roots of a parameter list and a result list. -/
def paramRoots (site : Modules.Site) (ps : List Param) : List ConstRoot := ps.map fun p => (none, p.ty, site)

theorem paramRoots_rel {ps₁ ps₂ : List Param} {f g : Param → Modules.NParam}
    (hf : ∀ p, (f p).ty = typeStream res₁ s₁ p.ty) (hg : ∀ p, (g p).ty = typeStream res₂ s₂ p.ty)
    (t₁ : ∀ p ∈ ps₁, ∀ t ∈ p.ty, SourceToken t) (t₂ : ∀ p ∈ ps₂, ∀ t ∈ p.ty, SourceToken t)
    (e : ps₁.map f = ps₂.map g) (x y : Modules.Site) :
    Pointwise (RootRel res₁ s₁ res₂ s₂) (paramRoots x ps₁) (paramRoots y ps₂) := by
  have pairs := (Pointwise.of_map e).imp_mem
    (R' := fun p q => RootRel res₁ s₁ res₂ s₂ (none, p.ty, x) (none, q.ty, y)) fun p hp q hq same =>
      rootRel_of_stream (t₁ p hp) (t₂ q hq)
        (by rw [← hf, ← hg]; exact congrArg Modules.NParam.ty same) x y
  exact pairs.map fun _ _ h => h

/-- The roots a generic writes: its function parameter's signature types. -/
def signatureRoots (site : Modules.Site) (g : Generic) : List ConstRoot :=
  match g.fnSig with
  | some s => paramRoots site s.params ++ paramRoots site s.results
  | none => []

/-- The root of a const parameter's type. -/
def constTypeRoot (site : Modules.Site) (g : Generic) : List ConstRoot :=
  if g.kind == "const" then [(none, g.ty, site)] else []

theorem signature_param {g : Generic} (h : SourceRecord.genericParam g = true) {s : FnSigW}
    (e : g.fnSig = some s) : SourceRecord.signature s.params s.results = true := by
  unfold SourceRecord.genericParam at h
  split at h <;> simp_all

theorem const_param_parts {g : Generic} (h : SourceRecord.genericParam g = true) (k : g.kind = "const") :
    g.bound = none ∧ g.group = none ∧ g.binders = [] ∧ SourceRecord.typeTokens g.ty = true := by
  unfold SourceRecord.genericParam at h
  split at h <;> simp_all

theorem signatureRoots_rel {g₁ g₂ : Generic} (p₁ : SourceRecord.genericParam g₁ = true)
    (p₂ : SourceRecord.genericParam g₂ = true) (e : normalGeneric res₁ s₁ g₁ = normalGeneric res₂ s₂ g₂)
    (x y : Modules.Site) :
    Pointwise (RootRel res₁ s₁ res₂ s₂) (signatureRoots x g₁) (signatureRoots y g₂) := by
  have sigs := congrArg Modules.NGeneric.sig e
  simp only [normalGeneric, Modules.Generic.nsig] at sigs
  unfold signatureRoots
  cases h₁ : g₁.fnSig with
  | none =>
    cases h₂ : g₂.fnSig with
    | none => exact .nil
    | some b => simp [h₁, h₂] at sigs
  | some a =>
    cases h₂ : g₂.fnSig with
    | none => simp [h₁, h₂] at sigs
    | some b =>
      rw [h₁, h₂, Option.map_some, Option.map_some] at sigs
      have same := Option.some.inj sigs
      have q₁ := signature_param p₁ h₁
      have q₂ := signature_param p₂ h₂
      refine Pointwise.append ?_ ?_
      · exact paramRoots_rel (fun _ => rfl) (fun _ => rfl)
          (fun p m => signature_tokens q₁ (List.mem_append_left _ m))
          (fun p m => signature_tokens q₂ (List.mem_append_left _ m))
          (congrArg Modules.NFnSig.params same) x y
      · exact paramRoots_rel (fun _ => rfl) (fun _ => rfl)
          (fun p m => signature_tokens q₁ (List.mem_append_right _ m))
          (fun p m => signature_tokens q₂ (List.mem_append_right _ m))
          (congrArg Modules.NFnSig.results same) x y

/-- A const parameter's normal form holds its type's stream alone. -/
theorem const_bounds {res : Modules.Path → String} {s : Sig} {g : Generic}
    (h : SourceRecord.genericParam g = true) (k : g.kind = "const") :
    (normalGeneric res s g).bounds = typeStream res s g.ty := by
  obtain ⟨bound, group, binders, _⟩ := const_param_parts h k
  simp [normalGeneric, Modules.Generic.ntoks, bound, group, binders, typeStream]

theorem constTypeRoot_rel {g₁ g₂ : Generic} (p₁ : SourceRecord.genericParam g₁ = true)
    (p₂ : SourceRecord.genericParam g₂ = true) (e : normalGeneric res₁ s₁ g₁ = normalGeneric res₂ s₂ g₂)
    (x y : Modules.Site) :
    Pointwise (RootRel res₁ s₁ res₂ s₂) (constTypeRoot x g₁) (constTypeRoot y g₂) := by
  have kinds : g₁.kind = g₂.kind := congrArg Modules.NGeneric.kind e
  unfold constTypeRoot
  by_cases k : g₁.kind = "const"
  · have k' : g₂.kind = "const" := kinds.symm.trans k
    rw [ite_eq_left (beq_iff_eq.mpr k), ite_eq_left (beq_iff_eq.mpr k')]
    have stream := congrArg Modules.NGeneric.bounds e
    rw [const_bounds p₁ k, const_bounds p₂ k'] at stream
    exact .cons (rootRel_of_stream (typeTokens_tokens (const_param_parts p₁ k).2.2.2)
      (typeTokens_tokens (const_param_parts p₂ k').2.2.2) stream x y) .nil
  · have k' : g₂.kind ≠ "const" := fun h => k (kinds.trans h)
    rw [ite_eq_right (fun h => k (beq_iff_eq.mp h)), ite_eq_right (fun h => k' (beq_iff_eq.mp h))]
    exact .nil

end Signatures

/-! ## The roots of a function's header -/

/-- The roots of a function's parameters, results and function parameters. -/
def headerRoots (d : DeclView) : List ConstRoot :=
  (paramRoots d.site d.header.params ++ paramRoots d.site d.header.results) ++
    d.header.generics.flatMap (signatureRoots d.site)

/-- The roots of a header's const parameter types. -/
def constTypes (d : DeclView) : List ConstRoot := d.header.generics.flatMap (constTypeRoot d.site)

theorem signatureRoots_flat (site : Modules.Site) : ∀ gs : List Generic,
    ((gs.filterMap (·.fnSig)).flatMap fun sig =>
      (sig.params.map fun p => ((none : Point), p.ty, site)) ++ sig.results.map fun p => (none, p.ty, site)) =
      gs.flatMap (signatureRoots site)
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, ← signatureRoots_flat site gs]
    cases h : g.fnSig with
    | none => simp [signatureRoots, h]
    | some s => simp [signatureRoots, paramRoots, h]

theorem constTypes_flat (site : Modules.Site) : ∀ gs : List Generic,
    (gs.filter (·.kind == "const")).map (fun g => ((none : Point), g.ty, site)) =
      gs.flatMap (constTypeRoot site)
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, ← constTypes_flat site gs]
    cases h : g.kind == "const" with
    | false => simp [constTypeRoot, h]
    | true => simp [constTypeRoot, h]

/-- What GRAM-2 leaves empty in a function declaration. -/
theorem function_parts {d : DeclView} (h : SourceRecord.kindShape d = true) (func : d.kind = .func) :
    d.fields = [] ∧ d.members = [] ∧ d.bindsTo = none ∧ d.entries = [] ∧ d.constTy = [] ∧ d.cvalue = [] ∧
      (d.body = false → d.stmts = []) := by
  have parts := (Bool.and_eq_true_iff.mp h).2
  unfold SourceRecord.formParts at parts
  simp only [func, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at parts
  obtain ⟨⟨⟨⟨⟨_, stmts⟩, ⟨⟨fields, _⟩, _⟩, _⟩, members⟩, binds, entries⟩, ty, value⟩ := parts
  refine ⟨fields, members, binds, entries, ty, value, fun body => stmts.resolve_left ?_⟩
  rw [body]
  exact Bool.false_ne_true

theorem function_header {d : DeclView} (h : SourceRecord.kindShape d = true) (func : d.kind = .func) :
    d.constHeader = headerRoots d := by
  obtain ⟨fields, members, binds, _, ty, _, _⟩ := function_parts h func
  unfold headerRoots
  rw [← signatureRoots_flat]
  simp [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, Modules.DeclView.signatureTypeRoots,
    fields, members, binds, ty, paramRoots, List.map_flatMap, Function.comp_def]

/-- A function declaration without a body writes its header's roots alone. -/
theorem bodiless_roots {d : DeclView} (h : SourceRecord.kindShape d = true) (func : d.kind = .func)
    (body : d.body = false) : d.constRoots = d.constHeader ++ constTypes d := by
  obtain ⟨_, _, _, entries, _, value, stmts⟩ := function_parts h func
  have none := stmts body
  have calls : d.writtenCalls = [] := by simp [Modules.DeclView.writtenCalls, none, Modules.indexed]
  have inits : d.initializerCalls = [] := by simp [Modules.DeclView.initializerCalls, value, Modules.indexed]
  have apps : d.applicationRoots = [] := by
    simp [Modules.DeclView.applicationRoots, calls, inits, none, entries, Modules.indexed]
  unfold constTypes
  rw [← constTypes_flat]
  simp [Modules.DeclView.constRoots, apps, none, Modules.indexed]

/-- The const parameter types follow the applications a body writes. -/
theorem root_after {d : DeclView} {i : Nat} {r : ConstRoot} (h : (constTypes d)[i]? = some r) :
    d.constRoots[d.constHeader.length + d.applicationRoots.length + i]? = some r := by
  unfold constTypes at h
  rw [← constTypes_flat] at h
  have lt := (List.getElem?_eq_some_iff.mp h).1
  unfold Modules.DeclView.constRoots
  rw [List.append_assoc, ← List.length_append, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left lt]
  exact h

theorem root_header {d : DeclView} {i : Nat} {r : ConstRoot} (h : d.constHeader[i]? = some r) :
    d.constRoots[i]? = some r := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  unfold Modules.DeclView.constRoots
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left lt]
  exact h

/-- Each root of an interface declaration has a root of its definition that
is related to it token by token: a parameter's, a result's or a function
parameter's type at the same index, and a const parameter's type after the
applications the definition's body writes. Every token of both roots is one
the source format admits. -/
theorem rootsCorrespond {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program}
    {u : Modules.BoundUnit} {m : ModId} {f : FileId} {d dI : DeclView}
    (pair : InterfacePair pr l3 sel p u m f d dI) {root : Nat} {pt : Point} {w : TyW} {s : Modules.Site}
    (h : dI.constRoots[root]? = some (pt, w, s)) :
    pt = none ∧ ∃ w' s',
      d.constRoots[if root < dI.constHeader.length then root else root + d.applicationRoots.length]? =
        some (none, w', s') ∧
      Pointwise (TokRel (Modules.identity pr p m m.interfaceFile) (typeGens dI.header)
        (Modules.identity pr p m f) (typeGens d.header)) w w' ∧
      (∀ t ∈ w, SourceToken t) ∧ ∀ t ∈ w', SourceToken t := by
  have inI := decl_of_decl pair.declared
  have inD := decl_of_decl pair.defined
  have shapeI := pair.pass.source.shape _ _ inI
  have shapeD := pair.pass.source.shape _ _ inD
  have kindI := pair.pass.source.kinds _ _ inI
  have kindD := pair.pass.source.kinds _ _ inD
  have sigOf : ∀ {x : DeclView}, SourceRecord.shape x = true →
      SourceRecord.signature x.header.params x.header.results = true := by
    intro x hx
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at hx
    exact hx.2.1
  have sigI := sigOf shapeI
  have sigD := sigOf shapeD
  have same := pair.headers
  have generics := (Pointwise.of_map (congrArg Modules.NSig.generics same)).imp_mem
    (R' := fun g₁ g₂ => SourceRecord.genericParam g₁ = true ∧ SourceRecord.genericParam g₂ = true ∧
      normalGeneric (Modules.identity pr p m m.interfaceFile) dI.header g₁ =
        normalGeneric (Modules.identity pr p m f) d.header g₂)
    fun g₁ m₁ g₂ m₂ e =>
      ⟨generic_shape shapeI pair.declaredFunc m₁, generic_shape shapeD pair.func m₂, e⟩
  have params := paramRoots_rel (res₁ := Modules.identity pr p m m.interfaceFile) (s₁ := dI.header)
    (res₂ := Modules.identity pr p m f) (s₂ := d.header) (fun _ => rfl) (fun _ => rfl)
    (fun x hx => signature_tokens sigI (List.mem_append_left _ hx))
    (fun x hx => signature_tokens sigD (List.mem_append_left _ hx))
    (congrArg Modules.NSig.params same) dI.site d.site
  have results := paramRoots_rel (res₁ := Modules.identity pr p m m.interfaceFile) (s₁ := dI.header)
    (res₂ := Modules.identity pr p m f) (s₂ := d.header) (fun _ => rfl) (fun _ => rfl)
    (fun x hx => signature_tokens sigI (List.mem_append_right _ hx))
    (fun x hx => signature_tokens sigD (List.mem_append_right _ hx))
    (congrArg Modules.NSig.results same) dI.site d.site
  have header : Pointwise (RootRel (Modules.identity pr p m m.interfaceFile) dI.header
      (Modules.identity pr p m f) d.header) dI.constHeader d.constHeader := by
    rw [function_header kindI pair.declaredFunc, function_header kindD pair.func]
    exact (params.append results).append
      (generics.flatMap fun _ _ g => signatureRoots_rel g.1 g.2.1 g.2.2 dI.site d.site)
  have consts : Pointwise (RootRel (Modules.identity pr p m m.interfaceFile) dI.header
      (Modules.identity pr p m f) d.header) (constTypes dI) (constTypes d) :=
    generics.flatMap fun _ _ g => constTypeRoot_rel g.1 g.2.1 g.2.2 dI.site d.site
  rw [bodiless_roots kindI pair.declaredFunc pair.bodyless] at h
  by_cases lt : root < dI.constHeader.length
  · rw [List.getElem?_append_left lt] at h
    obtain ⟨⟨pt', w', s'⟩, hit, rel⟩ := header.getElem? h
    have none' : pt' = none := rel.point₂
    subst none'
    rw [ite_eq_left lt]
    exact ⟨rel.point₁, w', s', root_header hit, rel.related, rel.tokens₁, rel.tokens₂⟩
  · have le := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right le] at h
    obtain ⟨⟨pt', w', s'⟩, hit, rel⟩ := consts.getElem? h
    have none' : pt' = none := rel.point₂
    subst none'
    have index : d.constHeader.length + d.applicationRoots.length + (root - dI.constHeader.length) =
        root + d.applicationRoots.length := by
      rw [← header.length_eq]
      omega
    have at' := root_after hit
    rw [index] at at'
    rw [ite_eq_right lt]
    exact ⟨rel.point₁, w', s', at', rel.related, rel.tokens₁, rel.tokens₂⟩

end L3
end Kernel
