module

public import Whitefoot.ReadProgram.InvariantRewrite
public import Whitefoot.DescribeProof.Forms.Params
/-! A rewritten type path can become a single type name. Both `type`
and an interface parameter have an alternative for the shorter spelling. -/

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open DeliveryProof ReadRecords Ebnf

theorem oldSyntax {q : String} {ks : List Tree} (sh : Shapes (.ref q) [.node q ks]) :
    Derives (.ref q) ((Tree.node q ks).tokens.map canon) := by
  obtain ⟨u,e,h,_⟩ := sameRaw sh
  exact derives_iff_shapes.mpr ⟨[u],h,by simp [Tree.tokensList,e]⟩

def namedType (ts : List Tok) :=
  Derives (.seq [r "type_path",.opt (r "targs")]) ts ∨
  Derives (.seq [.term .typeid,.opt (r "targs")]) ts

theorem path {m : Nominal} {i : Nat} {a : Around} {ks : List Tree} (sh : Shapes (.ref "type_path") [.node "type_path" ks]) :
    Derives (.ref "type_path") (feed m i a (.node "type_path" ks)) ∨
    Derives (.term .typeid) (feed m i a (.node "type_path" ks)) := by
  cases i with
  | zero => exact .inl (oldSyntax sh)
  | succ i =>
    change _ ∨ Derives _ ((typeNameOut m.e (leaves (.node "type_path" ks))).toks.map canon)
    have flat : leaves (.node "type_path" ks) = (Tree.node "type_path" ks).tokens := by
      obtain ⟨p,hp,hs⟩ := ReadTrees.shapes_kids sh
      have no := onRhs_of (q := "type_path") (test := fun e => (refsE e).isEmpty) (by decide +kernel) hp
      have all : ∀ n ∈ ks, ∃ t, n = Tree.leaf t := by
        intro n hn
        rcases kid_of hs n hn with ⟨t,_,rfl,_⟩ | ⟨q,_,_,mem,_⟩
        · exact ⟨t,rfl⟩
        · simp [show refsE p.rhs = [] from List.isEmpty_iff.mp no] at mem
      clear hs sh
      induction ks with
      | nil => rfl
      | cons k l ih =>
        obtain ⟨t,rfl⟩ := all k List.mem_cons_self
        specialize ih (fun n hn => all n (List.mem_cons_of_mem _ hn))
        change t :: leaves (.node "type_path" l) = t :: (Tree.node "type_path" l).tokens
        rw [ih]
    change Derives _ ((typeNameOut m.e (leaves (.node "type_path" ks))).toks.map canon) ∨ _
    unfold typeNameOut
    split
    · exact .inr (.term (canonUpper rfl))
    · rw [flat];exact .inl (oldSyntax sh)

theorem withPath {m : Nominal} {i : Nat} {a : Around} {q : String} {ks : List Tree}
    (kids : BuiltKids (feed m i a) q ks) {xs : List Tree} (sub : ∀ n ∈ xs, n ∈ ks)
    (h : Shapes (.seq [r "type_path",.opt (r "targs")]) xs) :
    namedType (xs.flatMap (feed m i a)) := by
  obtain ⟨ts,l,rfl,ht,tailShape⟩ := inv_seqCons h
  obtain ⟨_,ts,rfl,hp,hs⟩ := inv_ref ht
  obtain ⟨a',b,rfl,ho,hn⟩ := inv_seqCons tailShape
  obtain rfl := inv_seqNil hn
  rw [List.append_nil] at sub ⊢
  have tail : Derives (.opt (r "targs")) (a'.flatMap (feed m i a)) := by
    rcases inv_opt ho with rfl | ho
    · exact .optNone
    obtain ⟨_,l,rfl,_,_⟩ := inv_ref ho
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact .optSome (kidsWrite kids (sub _ (by simp)) (r := "targs") rfl (by decide) (by decide))
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have seq : Derives (.seq [.opt (r "targs")]) (a'.flatMap (feed m i a)) := by
    simpa using Derives.seqCons tail .seqNil
  exact (path (m := m) (i := i) (a := a) (.ref hp hs)).imp (fun x => .seqCons x seq) (fun x => .seqCons x seq)

def leafChange (m : Nominal) (q : String) (a : Around) (t : Tok) : List Tok :=
  let out := if q == "type" && satisfies t .typeid then typeNameOut m.e [t]
    else if q == "const" && satisfies t .ident then valueOut m.e t
    else if (q == "pbase" || q == "epsuffix" || q == "erange") && satisfies t .ident then
      constantOut m.e a (q == "pbase") t
    else leafOut m.e t
  out.toks.map canon

def render (m : Nominal) (i : Nat) (q : String) (a : Around) : Tree → List Tok
  | .leaf t => leafChange m q a t
  | n => feed m i a n

def idPath := Ebnf.seq [.term .typeid,.opt (r "targs")]
def viaPath := Ebnf.seq [r "type_path",.opt (r "targs")]
def typeShape := Ebnf.alt [k "i8",k "i16",k "i32",k "i64",k "u8",k "u16",k "u32",k "u64",k "f32",k "f64",k "unit",
  idPath,viaPath]
def iface := Ebnf.seq [k "interface",.alt [r "pack_use",viaPath]]
def genericShape := Ebnf.alt [.seq [.term .typeid,.opt (.seq [k ":",.alt [.term .typeid,r "capability_bound"]])],
  .seq [k "const",.term .ident,k ":",r "type"],r "fn_sig",iface]

theorem usesPath {e : Ebnf} {ks : List Tree} (sh : Shapes e ks)
    (mem : ∃ n ∈ ks, n.prod = "type_path") : "type_path" ∈ refsE e := by
  obtain ⟨n,hn,eq⟩ := mem
  rcases kid_of sh n hn with ⟨_,_,rfl,_⟩ | ⟨q,_,rfl,h,_⟩
  · simp [Tree.prod] at eq
  · exact (show q = "type_path" from eq) ▸ h

theorem pathNodes {ks : List Tree} (h : Shapes viaPath ks) (m : Nominal) (i : Nat) (a : Around)
    (q : String) : ks.flatMap (render m i q a) = ks.flatMap (feed m i a) := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro n hn
  rcases kid_of h n hn with ⟨_,_,_,hy,_⟩ | ⟨_,_,rfl,_⟩
  · simp [viaPath,r,termsE,termsL] at hy
  · rfl

theorem pathParent {m : Nominal} {i : Nat} {a : Around} {q : String} {ks : List Tree}
    (kids : BuiltKids (feed m i a) q ks) (sh : Shapes (.ref q) [.node q ks])
    (kind : q = "type" ∨ q = "gparam") (has : ∃ n ∈ ks, n.prod = "type_path") :
    Written (.node q ks) (ks.flatMap (render m i q a)) := by
  rcases kind with rfl | rfl
  · obtain ⟨e,he,h⟩ := inv_alt (Header.rhs sh (e := typeShape) (by decide +kernel))
    have chosen : e = viaPath := by
      have only : ∀ x ∈ [k "i8",k "i16",k "i32",k "i64",k "u8",k "u16",k "u32",k "u64",k "f32",k "f64",k "unit",
          idPath,viaPath], "type_path" ∈ refsE x → x = viaPath := by
        intro x hx mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | rfl | exact absurd mem (by decide)
      exact only e he (usesPath h has)
    subst e
    rw [pathNodes h]
    apply fromSyntax (by decide)
    apply refOf (e := typeShape) (by decide +kernel)
    rcases withPath kids (fun _ hn => hn) h with d | d
    · exact .alt (x := viaPath) (by simp) d
    · exact .alt (x := idPath) (by simp) d
  · obtain ⟨e,he,h⟩ := inv_alt (Header.rhs sh (e := genericShape) (by decide +kernel))
    have pathMem := usesPath h has
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact absurd pathMem (by decide)
    · exact absurd pathMem (by decide)
    · exact absurd pathMem (by decide)
    obtain ⟨t,l,rfl,ht,h⟩ := seq_term h
    obtain ⟨a',b,rfl,ha,hb⟩ := inv_seqCons h
    obtain rfl := inv_seqNil hb
    rw [List.append_nil] at kids has ⊢
    obtain ⟨e,he,h⟩ := inv_alt ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨_,_,rfl,_,_⟩ := inv_ref h
      simp [Tree.prod] at has
    rw [List.flatMap_cons,pathNodes h]
    apply fromSyntax (by decide)
    apply refOf (e := genericShape) (by decide +kernel)
    apply Derives.alt (x := iface) (by simp)
    have front : Derives (k "interface") (render m i "gparam" a (.leaf t)) := by
      simp [render,leafChange,leafOut_eq]
      exact .term (plainToken ht (by decide))
    have back : Derives (.alt [r "pack_use",viaPath]) (a'.flatMap (feed m i a)) := by
      rcases withPath kids (fun n hn => List.mem_cons_of_mem _ hn) h with d | d
      · exact .alt (x := viaPath) (by simp) d
      · exact .alt (x := r "pack_use") (by simp) (refOf (e := idPath) (by decide +kernel) d)
    exact .seqCons front (by simpa using Derives.seqCons back .seqNil)

end Kernel.ReadProgram.Declarations.Transfer
