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

open Modules (WTok TyW NTok STok CTerm ConstW)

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

theorem isHead_nonlit {t : NTok} (h : ∀ s, t ≠ .lit s) : isHead t = true := by
  cases t with
  | lit s => exact absurd rfl (h s)
  | _ => rfl

/-! ## The literals of the images -/

theorem digits_toList (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit = true := by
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

theorem numeral_ne_fn (n : Nat) : NTok.lit (toString n) ≠ NTok.lit "fn" := by
  intro h
  have e : toString n = "fn" := NTok.lit.inj h
  have hf : 'f' ∈ (toString n).toList := by
    rw [e]
    decide
  exact absurd (digits_toList n 'f' hf) (by decide)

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
    have hk : x.1 = kw := by
      have := List.find?_some hf
      simpa using this
    have := List.all_eq_true.mp primitiveTable_plain x hm
    rw [hk] at this
    simpa using this

theorem prim_ne_fn {kw : String} (h : (primTy kw).isSome = true) : NTok.lit kw ≠ NTok.lit "fn" := by
  intro e
  have : kw = "fn" := NTok.lit.inj e
  subst this
  exact absurd h (by decide +kernel)

/-- The fixed atoms of `infix_op`. -/
def infixAtoms : List String := ((production? "infix_op").map fun p => p.rhs.atoms).getD []

theorem infixAtoms_op : infixAtoms.all (fun s => opLit s && !angleLit s) = true := by decide +kernel

/-- An operator the source format admits starts as one. -/
theorem op_lit {s : String}
    (h : (production? "infix_op").any (fun p => p.rhs.atoms.contains s) = true) :
    opLit s = true ∧ angleLit s = false := by
  cases hp : production? "infix_op" with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.any_some] at h
    have hm : s ∈ p.rhs.atoms := by
      first
        | exact List.mem_of_elem_eq_true h
        | simpa using h
    have mem : s ∈ infixAtoms := by
      unfold infixAtoms
      simpa [hp] using hm
    have := List.all_eq_true.mp infixAtoms_op _ mem
    simpa using this

theorem angle_lt (k : Nat) : angleLit s!"<{k}>" = true := by
  change angleLit ("<" ++ toString k ++ ">") = true
  unfold angleLit
  apply List.any_eq_true.mpr
  refine ⟨'<', ?_, rfl⟩
  rw [String.toList_append, String.toList_append]
  exact List.mem_append_left _ (List.mem_append_left _ (by decide))

theorem angle_qualifier (a : Nat) : angleLit s!"qualifier<{a}>" = true := by
  change angleLit ("qualifier<" ++ toString a ++ ">") = true
  unfold angleLit
  apply List.any_eq_true.mpr
  refine ⟨'<', ?_, rfl⟩
  rw [String.toList_append, String.toList_append]
  exact List.mem_append_left _ (List.mem_append_left _ (by decide))

theorem op_lt (k : Nat) : opLit s!"<{k}>" = false := by
  change opLit ("<" ++ toString k ++ ">") = false
  have h1 : "<".toList.head? = some '<' := by decide
  have h2 : opHead '<' = false := by decide
  unfold opLit
  rw [String.toList_append, String.toList_append, List.head?_append, List.head?_append, h1]
  simp [h2]

theorem op_qualifier (a : Nat) : opLit s!"qualifier<{a}>" = false := by
  change opLit ("qualifier<" ++ toString a ++ ">") = false
  have h1 : "qualifier<".toList.head? = some 'q' := by decide
  have h2 : opHead 'q' = false := by decide
  unfold opLit
  rw [String.toList_append, String.toList_append, List.head?_append, List.head?_append, h1]
  simp [h2]

theorem fn_plain : angleLit "fn" = false ∧ opLit "fn" = false := by decide +kernel

theorem run_plain : angleLit "[]" = false ∧ opLit "[]" = false := by decide +kernel

/-! ## Images -/

/-- A const argument's term as `ConstW.toks` writes it. -/
def termStok (gens : List String) : CTerm → STok
  | .num n => .lit (toString n)
  | .name s => if gens.contains s then .binder s else .path ⟨.here, [s]⟩

/-- A const argument's tokens: its term, and its operator and second term. -/
def constTail (gens : List String) (c : ConstW) : List STok :=
  match c.op with
  | none => []
  | some (o, mode, r) => [.lit (o ++ mode), termStok gens r]

theorem const_toks (gens : List String) (c : ConstW) :
    c.toks gens = termStok gens c.left :: constTail gens c := by
  rcases c with ⟨l, _ | ⟨o, mode, r⟩⟩ <;> cases l <;> (try cases r) <;> rfl

/-- The tokens a written token writes, as `TyW.toks` writes them. -/
def stoks (gens : List String) : WTok → List STok
  | .prim kw => [.lit kw]
  | .name q k => Modules.nameTok gens q k :: (if k == 0 then [] else [.lit s!"<{k}>"])
  | .const c => c.toks gens
  | .fnArg q k a =>
    [.lit "fn", Modules.callableTok gens q] ++ (if a == 0 then [] else [.lit s!"qualifier<{a}>"]) ++
      (if k == 0 then [] else [.lit s!"<{k}>"])
  | .run => [.lit "[]"]

theorem toks_eq (gens : List String) (w : TyW) : w.toks gens = w.flatMap (stoks gens) := by
  unfold Modules.TyW.toks
  congr 1

/-- The image of a written token: the normalized tokens it writes. -/
def tokImg (res : Modules.Path → String) (ns : Modules.Names) (t : WTok) : List NTok :=
  (stoks ns.gens t).map (Modules.ntok res ns)

theorem toks_map (res : Modules.Path → String) (ns : Modules.Names) (w : TyW) :
    (w.toks ns.gens).map (Modules.ntok res ns) = w.flatMap (tokImg res ns) := by
  rw [toks_eq, List.map_flatMap]
  rfl

theorem tokImg_cons {res : Modules.Path → String} {ns : Modules.Names} {t : WTok} {x : STok}
    {xs : List STok} (h : stoks ns.gens t = x :: xs) :
    tokImg res ns t = Modules.ntok res ns x :: xs.map (Modules.ntok res ns) := by
  unfold tokImg
  rw [h]
  rfl

theorem ntok_lit {res : Modules.Path → String} {ns : Modules.Names} (s : String) :
    Modules.ntok res ns (.lit s) = .lit s := rfl

theorem ntok_path {res : Modules.Path → String} {ns : Modules.Names} (q : Modules.Path) :
    Modules.ntok res ns (.path q) = .ident (res q) := rfl

/-- A name or a path is not a literal after normalization. -/
theorem ntok_nonlit {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    (t : STok) (h : ∀ s, t ≠ .lit s) : ∀ s, Modules.ntok res ns t ≠ .lit s := by
  intro s
  cases t with
  | lit s' => exact absurd rfl (h s')
  | path q => intro e; cases e
  | binder b =>
    have : Modules.ntok res ns (.binder b) = Modules.ntok0 res ns (.binder b) := by
      simp [Modules.ntok, hat]
    rw [this]
    simp only [Modules.ntok0]
    repeat' split
    all_goals (intro e; cases e)

theorem ntok_head {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    (t : STok) (h : ∀ s, t ≠ .lit s) : isHead (Modules.ntok res ns t) = true :=
  isHead_nonlit (ntok_nonlit hat t h)

/-- A written token the images below can be read for. -/
def Valid : WTok → Prop
  | .prim kw => (primTy kw).isSome = true
  | .const c => ∀ o mode r, c.op = some (o, mode, r) → opLit (o ++ mode) = true ∧ angleLit (o ++ mode) = false
  | _ => True

theorem termStok_nonlit (gens : List String) (n : String) : ∀ s, termStok gens (.name n) ≠ .lit s := by
  intro s e
  simp only [termStok] at e
  split at e <;> cases e

theorem termImg_head {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    (t : CTerm) : isHead (Modules.ntok res ns (termStok ns.gens t)) = true := by
  cases t with
  | num n =>
    obtain ⟨a, o⟩ := numeral_plain n
    exact isHead_of (by simpa [isAngle, termStok, ntok_lit] using a) (by simpa [isOp, termStok, ntok_lit] using o)
  | name s => exact ntok_head hat _ (termStok_nonlit ns.gens s)

theorem termImg_ne_fn {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    (t : CTerm) : Modules.ntok res ns (termStok ns.gens t) ≠ NTok.lit "fn" := by
  cases t with
  | num n => exact numeral_ne_fn n
  | name s => exact ntok_nonlit hat _ (termStok_nonlit ns.gens s) _

/-- The first token of the image of a valid token starts an image. -/
theorem tokImg_head {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    {t : WTok} (v : Valid t) : ∃ h tl, tokImg res ns t = h :: tl ∧ isHead h = true := by
  cases t with
  | prim kw =>
    obtain ⟨a, o⟩ := prim_plain v
    exact ⟨.lit kw, [], rfl, isHead_of a o⟩
  | name q k =>
    refine ⟨_, _, tokImg_cons (x := Modules.nameTok ns.gens q k) rfl, ?_⟩
    apply ntok_head hat
    intro s h
    unfold Modules.nameTok at h
    split at h
    · split at h <;> cases h
    · cases h
  | const c =>
    exact ⟨Modules.ntok res ns (termStok ns.gens c.left), (constTail ns.gens c).map (Modules.ntok res ns),
      tokImg_cons (t := WTok.const c) (const_toks ns.gens c), termImg_head hat c.left⟩
  | fnArg q k a =>
    exact ⟨.lit "fn", _, rfl, isHead_of fn_plain.1 fn_plain.2⟩
  | run => exact ⟨.lit "[]", [], rfl, isHead_of run_plain.1 run_plain.2⟩

theorem tokImg_ne_nil {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    {t : WTok} (v : Valid t) : tokImg res ns t ≠ [] := by
  obtain ⟨h, tl, e, _⟩ := tokImg_head hat v
  rw [e]
  exact List.cons_ne_nil _ _

theorem starts_flatMap {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = []) :
    ∀ {w : TyW}, (∀ t ∈ w, Valid t) → Starts (w.flatMap (tokImg res ns))
  | [], _ => starts_nil
  | t :: w, v => by
    obtain ⟨h, tl, e, hh⟩ := tokImg_head (res := res) hat (v t (by simp))
    intro x hx
    simp only [List.flatMap_cons, e, List.cons_append, List.head?_cons, Option.some.injEq] at hx
    rw [← hx]
    exact hh

/-! ## Splitting a stream into images -/

/-- The angle literals at the front of a stream, and the rest. -/
def takeAngle : List NTok → List NTok × List NTok
  | [] => ([], [])
  | t :: r => if isAngle t = true then ((t :: (takeAngle r).1), (takeAngle r).2) else ([], t :: r)

/-- The first image of a stream and the rest of it: after the head token, a
function argument's name and its angle literals, an operator and the second
term of a const argument, or the angle literals of a type name. -/
def splitImg : List NTok → List NTok × List NTok
  | [] => ([], [])
  | t :: r =>
    if t = NTok.lit "fn" then
      (t :: (r.take 1 ++ (takeAngle (r.drop 1)).1), (takeAngle (r.drop 1)).2)
    else if (r.head?.map isOp).getD false = true then (t :: r.take 2, r.drop 2)
    else (t :: (takeAngle r).1, (takeAngle r).2)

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
    simp [splitImg, ne, takeAngle, na, no]

theorem splitImg_angles {t : NTok} (ne : t ≠ NTok.lit "fn") {cs r : List NTok}
    (hcs : ∀ x ∈ cs, isAngle x = true ∧ isOp x = false) (hr : Starts r) :
    splitImg (t :: (cs ++ r)) = (t :: cs, r) := by
  cases cs with
  | nil => simpa using splitImg_plain ne hr
  | cons c cs' =>
    have hc := hcs c (by simp)
    have ta := takeAngle_append (c :: cs') r (fun x hx => (hcs x hx).1) hr
    simp only [List.cons_append] at ta
    simp [splitImg, ne, hc.2, ta]

theorem splitImg_op {t o t2 : NTok} {r : List NTok} (ne : t ≠ NTok.lit "fn") (ho : isOp o = true) :
    splitImg (t :: o :: t2 :: r) = ([t, o, t2], r) := by
  simp [splitImg, ne, ho]

theorem splitImg_fn {id : NTok} {cs r : List NTok} (hcs : ∀ x ∈ cs, isAngle x = true) (hr : Starts r) :
    splitImg (NTok.lit "fn" :: id :: (cs ++ r)) = (NTok.lit "fn" :: id :: cs, r) := by
  have ta := takeAngle_append cs r hcs hr
  simp [splitImg, ta]

/-- The angle literals a function argument writes. -/
def angles (a k : Nat) : List NTok :=
  (if a == 0 then [] else [.lit s!"qualifier<{a}>"]) ++ (if k == 0 then [] else [.lit s!"<{k}>"])

theorem angles_ok (a k : Nat) : ∀ x ∈ angles a k, isAngle x = true ∧ isOp x = false := by
  intro x hx
  unfold angles at hx
  by_cases ha : a = 0 <;> by_cases hk : k = 0 <;> simp [ha, hk] at hx
  · rcases hx with rfl
    exact ⟨angle_lt k, op_lt k⟩
  · rcases hx with rfl
    exact ⟨angle_qualifier a, op_qualifier a⟩
  · rcases hx with rfl | rfl
    · exact ⟨angle_qualifier a, op_qualifier a⟩
    · exact ⟨angle_lt k, op_lt k⟩

theorem tokImg_fnArg {res : Modules.Path → String} {ns : Modules.Names} (q : Modules.Path) (k a : Nat) :
    tokImg res ns (.fnArg q k a) =
      NTok.lit "fn" :: Modules.ntok res ns (Modules.callableTok ns.gens q) :: angles a k := by
  unfold tokImg stoks angles
  by_cases ha : a = 0 <;> by_cases hk : k = 0 <;> simp [ha, hk, ntok_lit]

theorem tokImg_name_zero {res : Modules.Path → String} {ns : Modules.Names} (q : Modules.Path) :
    tokImg res ns (.name q 0) = [Modules.ntok res ns (Modules.nameTok ns.gens q 0)] := by
  simp [tokImg, stoks]

theorem tokImg_name_succ {res : Modules.Path → String} {ns : Modules.Names} (q : Modules.Path) (k : Nat) :
    tokImg res ns (.name q (k + 1)) =
      [Modules.ntok res ns (Modules.nameTok ns.gens q (k + 1)), NTok.lit s!"<{k + 1}>"] := by
  simp [tokImg, stoks, ntok_lit]

/-- A valid token's image, followed by a stream that starts an image, is split off. -/
theorem split_tokImg {res : Modules.Path → String} {ns : Modules.Names} (hat : ns.atoms = [])
    {t : WTok} (v : Valid t) {r : List NTok} (hr : Starts r) :
    splitImg (tokImg res ns t ++ r) = (tokImg res ns t, r) := by
  cases t with
  | prim kw =>
    have e : tokImg res ns (.prim kw) = [NTok.lit kw] := rfl
    rw [e]
    exact splitImg_plain (prim_ne_fn v) hr
  | name q k =>
    have hne : Modules.ntok res ns (Modules.nameTok ns.gens q k) ≠ NTok.lit "fn" := by
      apply ntok_nonlit hat
      intro s h
      unfold Modules.nameTok at h
      split at h
      · split at h <;> cases h
      · cases h
    cases k with
    | zero =>
      rw [tokImg_name_zero]
      exact splitImg_plain hne hr
    | succ k =>
      rw [tokImg_name_succ]
      have := splitImg_angles (t := Modules.ntok res ns (Modules.nameTok ns.gens q (k + 1)))
        (cs := [NTok.lit s!"<{k + 1}>"]) hne
        (by intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨angle_lt _, op_lt _⟩) hr
      simpa using this
  | const c =>
    have e : tokImg res ns (.const c) =
        Modules.ntok res ns (termStok ns.gens c.left) :: (constTail ns.gens c).map (Modules.ntok res ns) :=
      tokImg_cons (const_toks ns.gens c)
    rw [e]
    have hne := termImg_ne_fn (res := res) hat c.left
    rcases c with ⟨l, _ | ⟨o, mode, r'⟩⟩
    · simpa [constTail] using splitImg_plain hne hr
    · have ho := v o mode r' rfl
      have := splitImg_op (t := Modules.ntok res ns (termStok ns.gens l))
        (o := NTok.lit (o ++ mode)) (t2 := Modules.ntok res ns (termStok ns.gens r')) (r := r) hne
        (by simpa [isOp] using ho.1)
      simpa [constTail, ntok_lit] using this
  | fnArg q k a =>
    rw [tokImg_fnArg]
    have := splitImg_fn (id := Modules.ntok res ns (Modules.callableTok ns.gens q)) (cs := angles a k) (r := r)
      (fun x hx => (angles_ok a k x hx).1) hr
    simpa using this
  | run =>
    have e : tokImg res ns .run = [NTok.lit "[]"] := rfl
    rw [e]
    exact splitImg_plain (by decide) hr

/-- Equal streams of valid tokens come from tokens with equal images. -/
theorem decode_images {res₁ res₂ : Modules.Path → String} {ns₁ ns₂ : Modules.Names}
    (h₁ : ns₁.atoms = []) (h₂ : ns₂.atoms = []) :
    ∀ (w₁ w₂ : TyW), (∀ t ∈ w₁, Valid t) → (∀ t ∈ w₂, Valid t) →
      w₁.flatMap (tokImg res₁ ns₁) = w₂.flatMap (tokImg res₂ ns₂) →
      Pointwise (fun a b => tokImg res₁ ns₁ a = tokImg res₂ ns₂ b) w₁ w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ _ v₂ e
    cases w₂ with
    | nil => exact .nil
    | cons b w₂ =>
      exfalso
      simp only [List.flatMap_nil, List.flatMap_cons] at e
      exact tokImg_ne_nil h₂ (v₂ b (by simp)) (List.append_eq_nil_iff.mp e.symm).1
  | cons a w₁ ih =>
    intro w₂ v₁ v₂ e
    cases w₂ with
    | nil =>
      exfalso
      simp only [List.flatMap_nil, List.flatMap_cons] at e
      exact tokImg_ne_nil h₁ (v₁ a (by simp)) (List.append_eq_nil_iff.mp e).1
    | cons b w₂ =>
      simp only [List.flatMap_cons] at e
      have vt₁ : ∀ t ∈ w₁, Valid t := fun t ht => v₁ t (List.mem_cons_of_mem _ ht)
      have vt₂ : ∀ t ∈ w₂, Valid t := fun t ht => v₂ t (List.mem_cons_of_mem _ ht)
      have s₁ := split_tokImg (res := res₁) h₁ (v₁ a (by simp)) (starts_flatMap (res := res₁) h₁ vt₁)
      have s₂ := split_tokImg (res := res₂) h₂ (v₂ b (by simp)) (starts_flatMap (res := res₂) h₂ vt₂)
      rw [e] at s₁
      obtain ⟨he, hf⟩ := Prod.mk.inj (s₁.symm.trans s₂)
      exact .cons he (ih w₂ vt₁ vt₂ hf)

end L3
end Kernel
