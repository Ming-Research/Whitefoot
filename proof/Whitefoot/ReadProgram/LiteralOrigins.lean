module

public import Whitefoot.SyntaxProof.Lexer
public import Whitefoot.SyntaxProof.RenderInverseTree
public import Whitefoot.ReadProgram.Admission
public import Whitefoot.TypeProof.ConstArgs
public import Whitefoot.OpProof.Values

/-! # The two sources of integer bounds, FORM-7 and CONST-1 -/

@[expose] public section


namespace Kernel.ReadProgram.Laws

private theorem finite {s : String} {neg : Bool} {whole frac : List Char}
    {exp : Option (Bool × List Char)} {v : Owned}
    (ok : floatLiteralValue? (.float neg whole frac exp s) = some v) : InFormat v = true := by
  have fits (f : FloatFmt) (x : Nat) (h : isFloatValue f x = true) : InFormat (f.val x) = true := by
    unfold FloatFmt.val InFormat
    apply List.any_eq_true.mpr
    exact ⟨f,by cases f <;> simp, Bool.and_eq_true_iff.mpr ⟨by cases f <;> rfl,h⟩⟩
  cases fmt : floatFormat? s with
  | none => simp [floatLiteralValue?,fmt] at ok
  | some f =>
    rw [floatLiteralValue?, fmt] at ok
    split at ok <;> try contradiction
    · rename_i same _
      cases same
      cases ok
      exact fits _ _ (Values.zeroBits_value _ _)
    · rename_i same denoted
      cases same
      cases ok
      simp only [floatDenotes,fmt] at denoted
      split at denoted
      · cases denoted
      obtain ⟨b,rounded,eq⟩ := Option.map_eq_some_iff.mp denoted
      cases eq
      have den (n : Nat) (e : Int) : 0 < (Ratio.ofDecimal n e).den := by
        unfold Ratio.ofDecimal
        split
        · exact Nat.zero_lt_one
        · exact Nat.pow_pos (by decide : 0 < 10)
      exact fits _ _ (Values.finBits_value (Values.roundBinary_m_lt (den _ _) rounded))

theorem writtenLiteral {t : Tok} {v : Owned} (read : literalValue t = .ok v)
    (legal : (literalShape? t).any LiteralShape.legal = true) : InFormat v = true := by
  obtain ⟨shape,found,form⟩ := (Option.any_eq_true _ _).mp legal
  unfold literalValue at read
  rw [found] at read
  cases shape with
  | unit => cases read; rfl
  | generic => cases read
  | char item suffix =>
    cases read
    simp only [LiteralShape.legal,TextItem.legal,isScalar,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,bne_iff_ne] at form
    simp only [InFormat,inRange,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    split
    · rename_i h
      have bound := form.2.resolve_left (fun ne => ne (eq_of_beq h))
      omega
    · have bound := form.1.1.1
      omega
  | float =>
    dsimp only at read
    split at read <;> try contradiction
    cases read
    exact finite (by assumption)
  | int neg digits suffix =>
    dsimp only at read
    split at read <;> try contradiction
    rename_i name bits signed h
    cases read
    simp only [LiteralShape.legal,h,Bool.and_eq_true,decide_eq_true_eq] at form
    have pos (n : Nat) : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    have cast (n : Nat) : (((2:Nat)^n : Nat) : Int) = (2:Int)^n := Int.natCast_pow 2 n
    cases signed <;>
      simp only [InFormat,inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, pow2] at * <;>
      simp only [← cast] <;> first | (have := pos bits; omega) | (have := pos (bits-1); omega)

open Modules

/-- The closed argument and the width selected at the instantiation.
No range proof of the expanded value is part of the link. -/
def ConstOrigin (v : Owned) : Prop :=
  ∃ sc, ∃ (c : ConstW) (ty : Ty), ∃ pt site a n bits signed,
    (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic sc pt site) = false ∧
    const1Faults sc c (some ty) pt site = [] ∧ elabConst sc pt site c = .ok a ∧
    a.value (constNameInt sc pt site) = some (.ok n) ∧ ty.intRange? = some (bits,signed) ∧
    v = .int bits signed n

theorem constFormat {v : Owned} (h : ConstOrigin v) : InFormat v = true := by
  obtain ⟨sc,c,ty,pt,site,a,n,b,s,closed,checked,elaborated,eval,width,word⟩ := h
  obtain ⟨m,ok,range⟩ := constArgInRange sc c ty pt site a (.ok n) closed checked elaborated eval
  cases ok
  rw [word]
  exact range b s width

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I

theorem StateReading.literals
    (origins : ∀ d ∈ b.source.decls, ∀ t ∈ d.tokens, ∀ v, literalValue t = .ok v →
      (literalShape? t).any LiteralShape.legal = true ∨ ConstOrigin v)
    (d : Tree) (hd : d ∈ b.source.decls) (t : Tok) (ht : t ∈ d.tokens) (v : Owned) (ty : MT)
    (read : literalValue t = .ok v) (lit : (sp).litTy v = some ty) : I.typed v ty = true :=
  StateReading.literals_of_format b o p I
    (fun d hd t ht v h => (origins d hd t ht v h).elim (writtenLiteral h) constFormat)
    d hd t ht v ty read lit

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws

/-- An unchanged token, before the new offsets of the expanded program.
The record identity is part of the span. -/
def Copied (b : Built) (p : SourceProgram) (t : Tok) : Prop :=
  ∃ recd ∈ p.records, ∃ tree ts, judgeRecord recd.2.1 recd.2.2 = .derived tree ts ∧
    ∃ u ∈ ts, b.origin t.start t.stop = some (ReadRecords.tokSpan recd.1 u) ∧
      t.shape = u.shape ∧ t.text = u.text

theorem copiedLegal {b : Built} {p : SourceProgram} {t : Tok} {v : Owned}
    (src : Copied b p t) (read : literalValue t = .ok v) :
    (literalShape? t).any LiteralShape.legal = true := by
  obtain ⟨_,_,_,_,derived,u,mem,_,shape,spelling⟩ := src
  obtain ⟨pass,flat,_⟩ := RenderInv.judgeRecord_derived derived
  have legal : valueLegal t = true := by
    rw [RenderInv.valueLegal_of_shape_text shape spelling]
    exact (RenderInv.judged_tokens lexShaped pass u (flat.symm ▸ mem)).2.2
  unfold valueLegal at legal
  unfold literalValue at read
  cases e : literalShape? t with
  | none => rw [e] at read; cases read
  | some s => rw [e] at legal; exact legal

end Kernel.ReadProgram.Laws
