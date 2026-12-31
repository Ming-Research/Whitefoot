module

public import Whitefoot.ReadProgram.InvariantSums

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open RelRead DeliveryProof Ebnf

theorem Sound.rhs {n : Tree} (h : Sound n) {q : String} (e : n.prod = q) (ne : q ≠ "")
    {x : Ebnf} (known : rhsIs q x = true) : Shapes x n.kids := by
  obtain ⟨ks,rfl⟩ := FormsProof.node_of_prod ne e
  exact Header.rhs (h.shape _ _ rfl) known

def Ending : List Tree → Prop
  | [] => True
  | [k] => text k = "unchanged"
  | [op,f] => (op.prod = "clause_op" ∧ f.prod = "affine_expr") ∨ (op.prod = "" ∧ text op = "is")
  | [_,_,_] => True
  | _ => False

theorem relationShape {n : Tree} (s : Sound n) (q : n.prod = "relation") :
    ∃ e rest, n.kids = e::rest ∧ ((e.prod = "truth_call" ∧ rest = []) ∨
      e.prod = "affine_expr" ∧ Ending rest) := by
  have sh := s.rhs q (by decide) (x := .alt [r "truth_call", .seq [r "affine_expr",
    .opt (.alt [.seq [r "clause_op",r "affine_expr"],.seq [k "is",.opt (k "not"),.term .typeid],k "unchanged"])]])
    (by decide +kernel)
  obtain ⟨a,ha,h⟩ := inv_alt sh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨_,ks,e,_,_⟩ := inv_ref h
    exact ⟨_,[],e,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨ks,l,e,h⟩ := ReadRecords.seq_ref h
  refine ⟨_,_,e,.inr ⟨rfl,?_⟩⟩
  obtain ⟨xs,ys,rfl,ho,hn⟩ := inv_seqCons h
  rw [inv_seqNil hn,List.append_nil]
  rcases inv_opt ho with rfl | ho
  · exact True.intro
  obtain ⟨a,ha,h⟩ := inv_alt ho
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨_,_,rfl,h1⟩ := ReadRecords.seq_ref h
    obtain ⟨_,_,rfl,h2⟩ := ReadRecords.seq_ref h1
    rw [inv_seqNil h2]
    exact Or.inl ⟨rfl,rfl⟩
  · obtain ⟨t,_,rfl,ok,h⟩ := ReadRecords.seq_term h
    obtain ⟨a,b,rfl,ha,hb⟩ := inv_seqCons h
    obtain ⟨v,_,rfl,_,h⟩ := ReadRecords.seq_term hb
    rw [inv_seqNil h]
    rcases inv_opt ha with rfl | h
    · have eq : t.text = "is" := eq_of_beq ok
      exact Or.inr ⟨rfl,by simp [text,Tree.tokens,eq]⟩
    obtain ⟨_,rfl,_⟩ := inv_term h
    exact True.intro
  · obtain ⟨t,rfl,word⟩ := inv_term h
    exact show text (.leaf t) = "unchanged" by simp [text,Tree.tokens,show t.text = "unchanged" from eq_of_beq word]

theorem firstExpr {n x : Tree} {l : List Tree} (s : Sound n) (q : n.prod = "relation")
    (e : n.kids = x :: l) (no : x.prod ≠ "truth_call" ∨ l ≠ []) :
    Among exprs x ∧ Ending l := by
  obtain ⟨a,b,h,kind⟩ := relationShape s q
  rw [e] at h
  cases h
  rcases kind with ⟨p,h⟩ | ⟨p,h⟩
  · exact absurd no (by simp [p,h])
  · exact ⟨.inr (List.mem_singleton.mpr p),h⟩

theorem truthFirst {n x : Tree} {l : List Tree} (s : Sound n) (q : n.prod = "truth_call")
    (e : n.kids = x :: l) : (truthRowOf (text x)).isSome = true := by
  have sh := s.rhs q (by decide) (x := .seq [r "truth_row",k "(",r "relation",
    .opt (.seq [k ",",r "relation"]),k ")"]) (by decide +kernel)
  obtain ⟨a,b,eq,ha,_⟩ := inv_seqCons sh
  obtain ⟨_,ks,rfl,hp,hs⟩ := inv_ref ha
  rw [e] at eq
  cases eq
  have rows := Header.rhs (.ref hp hs) (e := .alt [k "band",k "bor",k "bxor",k "bnot"]) (by decide +kernel)
  obtain ⟨a,ha,h⟩ := inv_alt rows
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    obtain ⟨t,rfl,ok⟩ := inv_term h <;>
    simp only [satisfies,beq_iff_eq] at ok <;>
    simp [text,Tree.tokens,Tree.tokensList,ok] <;> rfl

theorem Alike.filtered {xs ys : List Tree} (_h : Alike xs ys) (q : String) :
    (∀ k ∈ ys.filter (·.prod == q), k.prod = q) ∧ size (ys.filter (·.prod == q)) ≤ size ys :=
  ⟨fun _ hk => eq_of_beq (List.mem_filter.mp hk).2, subsize (List.filter_sublist ..)⟩

mutual
theorem relationOK {a b : Tree} (s : Same a b) (q : b.prod = "relation") (i j : Nat)
    (room : 4 * weight b + 6 ≤ j) (ok : (relation i a).isSome = true) :
    (relation j b).isSome = true := by
  have h := s.kids (by rw [s.prodEq,q]; decide)
  have sub := kids_size b
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [relation] at ok ⊢
      generalize a.kids = xs at ok h
      generalize e : b.kids = ys at h sub ⊢
      split at ok
      · obtain ⟨y,rfl,u⟩ := h.one
        rw [u.prodEq] at ok
        simp at sub
        split at ok
        · rename_i yes
          simpa [yes] using truthOK u (eq_of_beq yes) i j (by omega) ok
        · rename_i no
          have role := (firstExpr s.good q e (.inl (by simpa using no))).1
          rw [Option.isSome_map] at ok
          simpa [no] using exprOK u role i j (by omega) ok
      · obtain ⟨y,_,rfl,u,h⟩ := h.cons
        obtain ⟨t,rfl⟩ := h.endLeaf
        obtain ⟨role,end_⟩ := firstExpr s.good q e (.inr (by simp))
        have word : t.text = "unchanged" := by simpa [Ending,text,Tree.tokens] using end_
        split at ok
        · simp at sub
          rw [Option.isSome_map] at ok
          simpa [word] using exprOK u role i j (by omega) ok
        · cases ok
      · obtain ⟨x,y,z,rfl,u,v,w⟩ := h.three
        obtain ⟨role,end_⟩ := firstExpr s.good q e (.inr (by simp))
        simp at sub
        rw [v.prodEq] at ok
        split at ok
        · rename_i yes
          have right : z.prod = "affine_expr" := by
            rcases end_ with pair | other
            · exact pair.2
            simp [other.1] at yes
          split at ok
          · rename_i _ _ left right'
            obtain ⟨_,l⟩ := Option.isSome_iff_exists.mp (exprOK u role i j (by omega) (by rw [left];rfl))
            obtain ⟨_,r⟩ := Option.isSome_iff_exists.mp (exprOK w (.inr (List.mem_singleton.mpr right)) i j
              (by omega) (by rw [right'];rfl))
            simp [yes,l,r]; split <;> rfl
          · cases ok
        · rename_i no
          have yes : text y = "is" := by
            rcases end_ with pair | other
            · simp [pair.1] at no
            exact other.2
          split at ok
          · rw [Option.isSome_map] at ok
            simpa [no,yes] using exprOK u role i j (by omega) ok
          · cases ok
      · obtain ⟨x,_,rfl,u,h⟩ := h.cons
        obtain ⟨_,_,rfl,_,h⟩ := h.cons
        obtain ⟨_,_,rfl,_,h⟩ := h.cons
        obtain ⟨_,rfl⟩ := h.endLeaf
        have role := (firstExpr s.good q e (.inr (by simp))).1
        rw [Option.isSome_map] at ok
        simp at sub
        simpa using exprOK u role i j (by omega) ok
      · cases ok
termination_by i

theorem truthOK {a b : Tree} (s : Same a b) (q : b.prod = "truth_call") (i j : Nat)
    (room : 4 * weight b + 5 ≤ j) (ok : (truthCall i a).isSome = true) :
    (truthCall j b).isSome = true := by
  have h := s.kids (by rw [s.prodEq,q]; decide)
  have sub := kids_size b
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [truthCall] at ok ⊢
      generalize a.kids = xs at ok h
      generalize e : b.kids = ys at h sub ⊢
      cases xs with
      | nil => cases ok
      | cons x xs =>
        obtain ⟨y,l,rfl,u,h⟩ := h.cons
        have pos := u.good.positive
        rw [size_cons] at sub
        obtain ⟨row,hr⟩ := Option.isSome_iff_exists.mp (truthFirst s.good q e)
        obtain ⟨each,sm⟩ := h.filtered "relation"
        have all := h.filter "relation"
        dsimp only at ok ⊢
        rw [hr]
        generalize xs.filter (·.prod == "relation") = vs at all ok
        generalize l.filter (·.prod == "relation") = ws at all sm each ⊢
        split at ok
        · obtain ⟨z,rfl,t⟩ := all.one
          simp at sm
          rw [Option.isSome_map] at ok
          simpa using relationOK t (each _ List.mem_cons_self) i j (by omega) ok
        · obtain ⟨f,_,rfl,t,rest⟩ := all.cons
          obtain ⟨g,rfl,v⟩ := rest.one
          simp at sm
          split at ok
          · rename_i _ _ l r
            obtain ⟨_,lf⟩ := Option.isSome_iff_exists.mp
              (relationOK t (each _ List.mem_cons_self) i j (by omega) (by rw [l]; rfl))
            obtain ⟨_,rg⟩ := Option.isSome_iff_exists.mp
              (relationOK v (each _ (by simp)) i j (by omega) (by rw [r];rfl))
            simp [lf,rg]
          · cases ok
        · cases ok
termination_by i
end

end Kernel.ReadProgram.Declarations.Transfer
