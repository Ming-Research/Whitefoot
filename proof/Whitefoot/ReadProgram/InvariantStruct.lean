module

public import Whitefoot.ReadProgram.InvariantWalk
public import Whitefoot.ReadProgram.SignatureNames

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof Ebnf

def headParts := [Ebnf.opt (k "opaque"),.opt (.alt [k "nocopy",k "nodrop"]),k "struct"]
def restParts := [Ebnf.opt (r "generics"),k "{",.opt (r "doc"),.star (r "field"),.star (r "type_invariant"),k "}"]
def structureShape := Ebnf.seq (headParts ++ .term .typeid :: restParts)

theorem combine {xs ys : List Ebnf} {a b : List Tree} (h : Shapes (.seq xs) a)
    (s : Shapes (.seq ys) b) : Shapes (.seq (xs ++ ys)) (a ++ b) := by
  induction xs generalizing a with
  | nil => rw [inv_seqNil h];exact s
  | cons x xs ih =>
    obtain ⟨_,_,rfl,h,t⟩ := inv_seqCons h
    rw [List.append_assoc]
    exact .seqCons h (ih t)

def beforeName : Tree → Bool
  | .leaf t => !satisfies t .typeid
  | .node .. => true

theorem beforeStruct {xs : List Tree} (h : Shapes (.seq headParts) xs)
    (valid : ∀ t : Tok, Tree.leaf t ∈ xs → t.shaped = true) :
    ∀ n ∈ xs, beforeName n = true := by
  intro n hn
  rcases kid_of h n hn with ⟨t,x,rfl,mem,s⟩ | ⟨_,_,rfl,_⟩
  · have fixed : ∀ x ∈ termsE (.seq headParts), ∃ w, x = .fixed w ∧
        L3.SourceRecord.token [.typeid] w = false := by
      simp only [headParts,k,termsE,termsL,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false]
      intro x h
      rcases h with rfl | (rfl | rfl) | rfl <;> exact ⟨_,rfl,by decide +kernel⟩
    obtain ⟨w,rfl,no⟩ := fixed x mem
    simp [beforeName,unsat (valid _ hn) (eq_of_beq s) no]
  · rfl

theorem remaining (m : Nominal) (i : Nat) {ks : List Tree} (shape : Shapes (.seq restParts) ks)
    (good : ∀ n ∈ ks, n.prod ≠ "" → ReadRecords.Good n)
    (clear : (Out.join (ks.map (rewrite m.e i {}))).unread = []) :
    ∃ ys, ks.flatMap (feed m i {}) = Tree.tokensList ys ∧ Shapes (.seq restParts) ys ∧
      ks.map mark = ys.map mark := by
  apply replace shape _ _
  · intro t x _ term sat
    have plain : ∀ x ∈ termsE (.seq restParts), plainTerm x = true := by decide +kernel
    exact ⟨_,feedLeaf _ _ _ _,plainToken sat (plain _ term),by simp [mark,Tree.prod,live]⟩
  · intro x l mem hx _
    have all : ∀ x ∈ refsE (.seq restParts), x ∈ group ∧ x ≠ "" ∧ x ≠ "type_path" ∧
        (active x = true → (context x {}).clause = true) := by decide +kernel
    obtain ⟨g,n,t,a⟩ := all x hx
    exact walk m i {} g (good _ mem n) t a (joined clear _ mem)

theorem normalMark (xs : List Tree) : (normals xs).map mark = xs.map mark := by
  rw [normal_map,List.map_map]
  apply List.map_congr_left
  intro n _
  have p : (normal n).prod = n.prod := by cases n <;> rfl
  simp only [Function.comp_apply,mark,p,form_normal]

theorem structNamed (m : Nominal) (name : String) {ks : List Tree}
    (good : ReadRecords.Good (.node "struct_decl" ks))
    (clear : (ReadProgram.named m.e (.node "struct_decl" ks) .typeid (.upper,name)).unread = []) :
    ∃ ys, (ReadProgram.named m.e (.node "struct_decl" ks) .typeid (.upper,name)).toks.map canon =
      Tree.tokensList ys ∧ Shapes (.ref "struct_decl") [.node "struct_decl" ys] ∧
      ks.map mark = ys.map mark := by
  obtain ⟨p,hp,_⟩ := ReadTrees.shapes_kids (n := "struct_decl") good.shapes
  have rhs := rhs_of (n := "struct_decl") (e := structureShape) (by decide +kernel) hp
  obtain ⟨xs,tail,rfl,hx,ht⟩ := inv_seqApp (xs := headParts) (ys := .term .typeid :: restParts)
    (Header.rhs (q := "struct_decl") good.shapes (e := structureShape) (by decide +kernel))
  obtain ⟨t,zs,rfl,sat,hs⟩ := seq_term ht
  have before := beforeStruct hx (fun t ht => good.tokens _ (ReadTrees.tokens_kid
    (List.mem_append_left _ ht) (by simp [Tree.tokens])))
  have pre := upToFirst before (y := .leaf t) (by simp [beforeName,sat]) zs
  let i := steps (.node "struct_decl" (xs ++ .leaf t :: zs))
  let u : Tok := ⟨.upper,name,t.start,t.stop⟩
  have output : ReadProgram.named m.e (.node "struct_decl" (xs ++ .leaf t :: zs)) .typeid (.upper,name) =
      prefixOut xs ++ inPlace [t] [(.upper,name)] ++ Out.join (zs.map (rewrite m.e i {})) := by
    unfold ReadProgram.named
    change (match (xs ++ Tree.leaf t :: zs).drop ((xs ++ Tree.leaf t :: zs).takeWhile beforeName).length with
      | own :: rest => prefixOut ((xs ++ Tree.leaf t :: zs).takeWhile beforeName) ++ inPlace own.tokens [(.upper,name)] ++
        Out.join ((if m.e.inst.isSome then rest.filter (fun x : Tree => x.prod != "generics") else rest).map (rewrite m.e i {}))
      | [] => m.e.report .unbuiltDeclaration (.node "struct_decl" (xs ++ Tree.leaf t :: zs))) = _
    rw [pre,List.drop_left]
    simp [m.plain,Tree.tokens]
  rw [output] at clear ⊢
  obtain ⟨ys,eq,h,marks⟩ := remaining m i hs (fun n mem => good.kid (by simp [Tree.kids,mem])) clear
  refine ⟨normals xs ++ .leaf (canon u) :: ys,?_,.ref hp ?_,?_⟩
  · change ((xs.flatMap Tree.tokens ++ [u]) ++ (Out.join (zs.map (rewrite m.e i {}))).toks).map canon = _
    rw [List.map_append,List.map_append,join,Tree.tokensList_append,normTokensList,Header.flatten xs]
    change _ ++ zs.flatMap (feed m i {}) = _
    rw [eq,List.append_assoc];rfl
  · rw [rhs]
    exact combine (by rw [normal_map];exact normal_shapes hx (by decide +kernel))
      (.seqCons (.term (canonUpper (t := u) rfl)) h)
  · rw [List.map_append,List.map_append,normalMark,List.map_cons,List.map_cons,marks]
    simp [mark,Tree.prod,live]

end Kernel.ReadProgram.Declarations.Transfer
