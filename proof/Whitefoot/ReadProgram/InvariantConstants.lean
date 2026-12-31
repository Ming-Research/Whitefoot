module

public import Whitefoot.ReadProgram.InvariantPaths

/-! Constant substitution inside a type may replace an identifier with
digits. In an invariant place the same identifier stays a name. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof Ebnf

def operand := Ebnf.alt [.term .digits,.term .ident]
def constShape := Ebnf.seq [operand,.opt (.seq [r "infix_op",operand])]

theorem value (m : Nominal) (a : Around) (i : Nat) {ks : List Tree} (h : Shapes operand ks) :
    Derives operand (ks.flatMap (render m i "const" a)) := by
  obtain ⟨x,hx,h⟩ := inv_alt h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · obtain ⟨t,rfl,ok⟩ := inv_term h
    have num : t.shape = .num := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have no : satisfies t .ident = false := by simp [satisfies,num]
    simp [render,leafChange,no,leafOut_eq]
    exact .alt List.mem_cons_self (.term (plainToken ok rfl))
  · obtain ⟨t,rfl,ok⟩ := inv_term h
    simp [render,leafChange,ok,valueOut]
    split
    · rename_i z _
      split
      · have digits := nat_chars z.toNat
        apply Derives.alt (x := .term .digits) List.mem_cons_self
        apply Derives.term
        simp [canon,Tok.given,satisfies]
        simpa using digits.2
      · exact .alt (List.mem_cons_of_mem _ List.mem_cons_self) (.term (plainToken ok rfl))
    · exact .alt (List.mem_cons_of_mem _ List.mem_cons_self) (.term (plainToken ok rfl))

theorem constant {m : Nominal} {i : Nat} {a : Around} {ks : List Tree}
    (kids : BuiltKids (feed m i a) "const" ks) (sh : Shapes (.ref "const") [.node "const" ks]) :
    Written (.node "const" ks) (ks.flatMap (render m i "const" a)) := by
  obtain ⟨xs,ys,rfl,hx,hy⟩ := inv_seqCons (Header.rhs sh (e := constShape) (by decide +kernel))
  rw [List.flatMap_append]
  apply fromSyntax (by decide)
  apply refOf (e := constShape) (by decide +kernel)
  refine .seqCons (value m a i hx) ?_
  obtain ⟨l,r,rfl,h,hn⟩ := inv_seqCons hy
  obtain rfl := inv_seqNil hn
  rw [List.append_nil] at kids ⊢
  rcases inv_opt h with rfl | h
  · exact .seqCons .optNone .seqNil
  obtain ⟨op,rest,rfl,tailShape⟩ := seq_ref h
  obtain ⟨v,tail,rfl,hv,hn⟩ := inv_seqCons tailShape
  obtain rfl := inv_seqNil hn
  rw [List.append_nil] at kids ⊢
  have first := kidsWrite kids (n := .node "infix_op" op) (by simp) (r := "infix_op") rfl (by decide) (by decide)
  have second := value m a i hv
  rw [List.flatMap_cons]
  have full := Derives.optSome (Derives.seqCons first (Derives.seqCons second .seqNil))
  simpa [render,r] using Derives.seqCons full .seqNil

theorem ownTerms :
    ∀ q ∈ ["type","pbase","epsuffix","erange"], onRhs q (fun e => (termsE e).all fun x =>
      match x with
      | .ident => q != "type"
      | .typeid => true
      | .fixed word => !L3.SourceRecord.token [.ident,.typeid] word
      | _ => false) = true := by decide +kernel

theorem terminalOut (m : Nominal) (a : Around) {q : String} {p : Production}
    (hp : production? q = some p) (ne : q ≠ "const") {x : Terminal} (term : x ∈ termsE p.rhs)
    {t : Tok} (shaped : t.shaped = true) (sat : satisfies t x = true) :
    ∃ u, leafChange m q a t = [u] ∧ satisfies u x = true ∧ key q (.leaf t) = key q (.leaf u) := by
  have pt := plainGrammar p (production_mem hp).1 x term
  have plain : leafChange m q a t = [canon t] →
      ∃ u, leafChange m q a t = [u] ∧ satisfies u x = true ∧ key q (.leaf t) = key q (.leaf u) :=
    fun eq => ⟨_,eq,plainToken sat pt,leafKey q t⟩
  by_cases change : q ∈ ["type","pbase","epsuffix","erange"]
  · have info := List.all_eq_true.mp (onRhs_of (ownTerms q change) hp) x term
    cases x with
    | ident =>
      have colon := ReadRecords.Word.ne (x := .ident) (s := ":") ⟨shaped,sat⟩ (by decide +kernel)
      have other : q ≠ "type" := by simpa using info
      have what : (q == "pbase" || q == "epsuffix" || q == "erange") = true := by simpa [other,or_assoc] using change
      obtain ⟨u,h,ok,e⟩ := changeIdent m a (q == "pbase") sat colon
      exact ⟨u,by simpa [leafChange,other,ne,sat,what] using h,ok,by simp [key,form,e]⟩
    | typeid =>
      by_cases ty : q = "type"
      · subst q
        simp only [leafChange,sat,typeNameOut,beq_self_eq_true,Bool.true_and,↓reduceIte]
        split
        · exact ⟨_,rfl,canonUpper rfl,by simp [key,live]⟩
        · exact ⟨_,rfl,plainToken sat pt,by simp [key,live]⟩
      · apply plain
        simp [leafChange,ty,typeid_ident sat,leafOut_eq]
    | fixed word =>
      have non : L3.SourceRecord.token [.ident,.typeid] word = false := by simpa using info
      have low : satisfies t .ident = false := by
        apply Bool.eq_false_iff.mpr
        intro ok
        have bad := token_of (x := .ident) (roles := [.ident,.typeid]) ⟨shaped,ok⟩ List.mem_cons_self
        rw [show t.text = word from eq_of_beq sat,non] at bad;cases bad
      have high : satisfies t .typeid = false := by
        apply Bool.eq_false_iff.mpr
        intro ok
        have bad := token_of (x := .typeid) (roles := [.ident,.typeid]) ⟨shaped,ok⟩ (by simp)
        rw [show t.text = word from eq_of_beq sat,non] at bad;cases bad
      apply plain
      simp [leafChange,low,high,leafOut_eq]
    | _ => cases info
  · simp at change
    apply plain
    simp [leafChange,ne,change,leafOut_eq]

end Kernel.ReadProgram.Declarations.Transfer
