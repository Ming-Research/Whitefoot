import Whitefoot.TypeProof.BoundaryConsts

/-! # Decoding a normalized type stream (#1659)

MOD-15 compares each written type as the stream of tokens `TyW.toks` writes
and `ntok` normalizes. The slot cover of an interface declaration and its
definition (`InterfaceSlotsCovered`) needs the written tokens of the two
sides to correspond one by one, so this file reads the correspondence off
the equality of two normalized streams.

Each written token has an image: the normalized tokens it writes. A
continuation literal (`<k>`, `qualifier<a>` or an operator of `infix_op`)
never starts an image, so a stream splits into images at the only places a
head token can stand. `decode_images` takes equal streams of valid tokens to
pointwise equal images. -/

namespace Kernel
namespace L3

open Modules (WTok TyW NTok STok CTerm ConstW Path)

/-! ## Continuation literals -/

/-- The first characters of the operators of `infix_op`. -/
def opHead (c : Char) : Bool := c == '+' || c == '-' || c == '*' || c == '/' || c == '%'

/-- A literal that holds a `<`: `<k>` and `qualifier<a>`. -/
def angleLit (s : String) : Bool := s.toList.any (· == '<')

/-- A literal that starts as an operator of `infix_op`. -/
def opLit (s : String) : Bool := (s.toList.head?.map opHead).getD false

def isAngle : NTok → Bool
  | .lit s => angleLit s
  | _ => false

def isOp : NTok → Bool
  | .lit s => opLit s
  | _ => false

/-- A token that can start an image. -/
def isHead (t : NTok) : Bool := !isAngle t && !isOp t

/-- A stream that is empty or starts with a token that can start an image. -/
def Starts (l : List NTok) : Prop := ∀ t, l.head? = some t → isHead t = true

theorem starts_nil : Starts [] := fun _ h => by cases h

theorem starts_cons {t : NTok} {r : List NTok} (h : Starts (t :: r)) :
    isAngle t = false ∧ isOp t = false := by
  have := h t rfl
  simp only [isHead, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

theorem isHead_of {t : NTok} (a : isAngle t = false) (o : isOp t = false) : isHead t = true := by
  simp [isHead, a, o]

/-! ## The literals of the images -/

private theorem digits_toList (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit = true := by
  intro c h
  have h' : c ∈ n.repr.toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

private theorem opHead_digit {c : Char} (h : c.isDigit = true) : opHead c = false := by
  cases hc : opHead c
  · rfl
  · exfalso
    unfold opHead at hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ((((e | e) | e) | e) | e) <;> subst e <;> exact absurd h (by decide)

private theorem noAngle_of_digits {s : String} (h : ∀ c ∈ s.toList, c.isDigit = true) :
    angleLit s = false := by
  cases hb : angleLit s
  · rfl
  · exfalso
    unfold angleLit at hb
    obtain ⟨c, hc, e⟩ := List.any_eq_true.mp hb
    have hd := h c hc
    have : c = '<' := beq_iff_eq.mp e
    subst this
    exact absurd hd (by decide)

private theorem noOp_of_digits {s : String} (h : ∀ c ∈ s.toList, c.isDigit = true) :
    opLit s = false := by
  unfold opLit
  cases hh : s.toList.head? with
  | none => rfl
  | some c => simp [opHead_digit (h c (List.mem_of_mem_head? hh))]

/-- A numeral is neither an angle literal nor an operator. -/
theorem numeral_plain (n : Nat) : angleLit (toString n) = false ∧ opLit (toString n) = false :=
  ⟨noAngle_of_digits (digits_toList n), noOp_of_digits (digits_toList n)⟩

theorem primitiveTable_plain :
    primitiveTable.all (fun x => !angleLit x.1 && !opLit x.1) = true := by decide +kernel

/-- A primitive keyword is neither an angle literal nor an operator. -/
theorem prim_plain {kw : String} (h : (primTy kw).isSome = true) :
    angleLit kw = false ∧ opLit kw = false := by
  unfold primTy at h
  cases hf : primitiveTable.find? (·.1 == kw) with
  | none => simp [hf] at h
  | some x =>
    have hm := List.mem_of_find?_eq_some hf
    have hk : x.1 = kw := beq_iff_eq.mp (List.find?_some hf)
    have := List.all_eq_true.mp primitiveTable_plain x hm
    rw [hk] at this
    simpa using this

/-- The fixed atoms of `infix_op`. -/
def infixAtoms : List String := ((production? "infix_op").map fun p => p.rhs.atoms).getD []

theorem infixAtoms_op : infixAtoms.all (fun s => opLit s && !angleLit s) = true := by decide +kernel

/-- An operator the source format admits starts as one. -/
theorem op_lit {o mode : String} (h : (production? "infix_op").any (fun p => p.rhs.atoms.contains (o ++ mode)) = true) :
    opLit (o ++ mode) = true ∧ angleLit (o ++ mode) = false := by
  obtain ⟨p, hp, hc⟩ := Option.any_eq_true_iff_get.mp h
  have mem : (o ++ mode) ∈ infixAtoms := by
    unfold infixAtoms
    simp only [Option.map, hp]
    simpa using hc
  have := List.all_eq_true.mp infixAtoms_op _ mem
  simpa using this

theorem angle_lt (k : Nat) : angleLit s!"<{k}>" = true := by
  unfold angleLit
  apply List.any_eq_true.mpr
  refine ⟨'<', ?_, rfl⟩
  simp [String.toList_append, show "<".toList = ['<'] by decide]

theorem angle_qualifier (a : Nat) : angleLit s!"qualifier<{a}>" = true := by
  unfold angleLit
  apply List.any_eq_true.mpr
  refine ⟨'<', ?_, rfl⟩
  simp [String.toList_append]
  right
  left
  decide +kernel

theorem op_lt (k : Nat) : opLit s!"<{k}>" = false := by
  unfold opLit
  simp [String.toList_append, show "<".toList = ['<'] by decide, opHead]

theorem fn_plain : angleLit "fn" = false ∧ opLit "fn" = false := by decide +kernel

theorem run_plain : angleLit "[]" = false ∧ opLit "[]" = false := by decide +kernel

/-! ## Images -/

/-- The tokens a written token writes, as `TyW.toks` writes them. -/
def stoks (gens : List String) : WTok → List STok
  | .prim kw => [.lit kw]
  | .name q k => Modules.nameTok gens q k :: (if k == 0 then [] else [.lit s!"<{k}>"])
  | .const c => c.toks gens
  | .fnArg q k a =>
    [.lit "fn", .path q] ++ (if a == 0 then [] else [.lit s!"qualifier<{a}>"]) ++
      (if k == 0 then [] else [.lit s!"<{k}>"])
  | .run => [.lit "[]"]

theorem toks_eq (gens : List String) (w : TyW) : w.toks gens = w.flatMap (stoks gens) := by
  unfold Modules.TyW.toks
  congr 1
  funext t
  cases t <;> rfl

/-- The image of a written token: the normalized tokens it writes. -/
def tokImg (res : Path → String) (ns : Modules.Names) (t : WTok) : List NTok :=
  (stoks ns.gens t).map (Modules.ntok res ns)

theorem toks_map (res : Path → String) (ns : Modules.Names) (w : TyW) :
    (w.toks ns.gens).map (Modules.ntok res ns) = w.flatMap (tokImg res ns) := by
  rw [toks_eq, List.map_flatMap]
  rfl

/-- The first token of an image is not a continuation literal. -/
theorem ntok_head {res : Path → String} {ns : Modules.Names} (hat : ns.atoms = []) (t : STok)
    (h : ∀ s, t ≠ .lit s) : isHead (Modules.ntok res ns t) = true := by
  cases t with
  | lit s => exact absurd rfl (h s)
  | path q => rfl
  | binder b =>
    unfold Modules.ntok
    simp only [hat, List.lookup, Option.getD_none]
    unfold Modules.ntok0
    split
    · rfl
    · split <;> rfl

theorem ntok_lit {res : Path → String} {ns : Modules.Names} (s : String) :
    Modules.ntok res ns (.lit s) = .lit s := rfl

theorem ntok_path {res : Path → String} {ns : Modules.Names} (q : Path) :
    Modules.ntok res ns (.path q) = .ident (res q) := rfl

/-- A written token the images below can be read for. -/
def Valid : WTok → Prop
  | .prim kw => (primTy kw).isSome = true
  | .const c => ∀ o mode r, c.op = some (o, mode, r) → opLit (o ++ mode) = true ∧ angleLit (o ++ mode) = false
  | _ => True

def TermHead (res : Path → String) (ns : Modules.Names) (t : CTerm) : Prop := True

theorem termImg_head {res : Path → String} {ns : Modules.Names} (hat : ns.atoms = []) (t : CTerm) :
    isHead (Modules.ntok res ns (match t with
      | .num n => STok.lit (toString n)
      | .name s => if ns.gens.contains s then .binder s else .path ⟨.here, [s]⟩)) = true := by
  cases t with
  | num n =>
    obtain ⟨a, o⟩ := numeral_plain n
    exact isHead_of (by simpa [isAngle, ntok_lit] using a) (by simpa [isOp, ntok_lit] using o)
  | name s =>
    split
    · exact ntok_head hat _ (fun s' h => by cases h)
    · exact ntok_head hat _ (fun s' h => by cases h)

/-- The first token of the image of a valid token starts an image. -/
theorem tokImg_head {res : Path → String} {ns : Modules.Names} (hat : ns.atoms = []) {t : WTok}
    (v : Valid t) : ∃ h tl, tokImg res ns t = h :: tl ∧ isHead h = true := by
  cases t with
  | prim kw =>
    obtain ⟨a, o⟩ := prim_plain v
    exact ⟨.lit kw, [], rfl, isHead_of a o⟩
  | name q k =>
    refine ⟨Modules.ntok res ns (Modules.nameTok ns.gens q k), _, rfl, ?_⟩
    apply ntok_head hat
    intro s h
    unfold Modules.nameTok at h
    split at h
    · split at h <;> cases h
    · cases h
  | const c =>
    refine ⟨Modules.ntok res ns (match c.left with
      | .num n => STok.lit (toString n)
      | .name s => if ns.gens.contains s then .binder s else .path ⟨.here, [s]⟩), _, ?_, termImg_head hat c.left⟩
    unfold tokImg stoks Modules.ConstW.toks
    rfl
  | fnArg q k a =>
    exact ⟨.lit "fn", _, rfl, isHead_of fn_plain.1 fn_plain.2⟩
  | run => exact ⟨.lit "[]", [], rfl, isHead_of run_plain.1 run_plain.2⟩

theorem tokImg_ne_nil {res : Path → String} {ns : Modules.Names} (hat : ns.atoms = []) {t : WTok}
    (v : Valid t) : tokImg res ns t ≠ [] := by
  obtain ⟨h, tl, e, _⟩ := tokImg_head hat v
  rw [e]
  exact List.cons_ne_nil _ _

/-! ## Splitting a stream into images -/

/-- The angle literals at the front of a stream, and the rest. -/
def takeAngle : List NTok → List NTok × List NTok
  | [] => ([], [])
  | t :: r => if isAngle t = true then ((t :: (takeAngle r).1), (takeAngle r).2) else ([], t :: r)

/-- The first image of a stream and the rest of it. -/
def splitImg : List NTok → List NTok × List NTok
  | [] => ([], [])
  | t :: r =>
    if t = NTok.lit "fn" then
      match r with
      | [] => ([t], [])
      | id :: r' => (t :: id :: (takeAngle r').1, (takeAngle r').2)
    else
      match r with
      | o :: t2 :: r' =>
        if isOp o = true then ([t, o, t2], r') else (t :: (takeAngle r).1, (takeAngle r).2)
      | _ => (t :: (takeAngle r).1, (takeAngle r).2)

theorem takeAngle_append : ∀ (cs r : List NTok), (∀ x ∈ cs, isAngle x = true) → Starts r →
    takeAngle (cs ++ r) = (cs, r)
  | [], r, _, hr => by
    cases r with
    | nil => rfl
    | cons t r' => simp [takeAngle, (starts_cons hr).1]
  | c :: cs, r, hc, hr => by
    have h1 : isAngle c = true := hc c (by simp)
    have ih := takeAngle_append cs r (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hr
    simp [takeAngle, h1, ih]

theorem splitImg_plain {t : NTok} {r : List NTok} (ne : t ≠ NTok.lit "fn") (hr : Starts r) :
    splitImg (t :: r) = ([t], r) := by
  cases r with
  | nil => simp [splitImg, ne, takeAngle]
  | cons o r' =>
    obtain ⟨na, no⟩ := starts_cons hr
    cases r' with
    | nil => simp [splitImg, ne, takeAngle, na]
    | cons t2 r'' => simp [splitImg, ne, takeAngle, na, no]

end L3
end Kernel
