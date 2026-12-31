module

public import Whitefoot.ReadProgram.InvariantRelations

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open RelRead DeliveryProof

theorem Alike.colon {xs ys : List Tree} (h : Alike xs ys) :
    xs.findIdx? (·.isLeafOf ":") = ys.findIdx? (·.isLeafOf ":") := by
  induction xs generalizing ys with
  | nil => rw [h.nil]
  | cons x xs ih =>
    obtain ⟨y,l,rfl,u,h⟩ := h.cons
    rw [List.findIdx?_cons,List.findIdx?_cons,ih h]
    cases x with
    | node =>
      obtain ⟨_,rfl⟩ := u.node
      rfl
    | leaf t =>
      obtain ⟨v,rfl,e⟩ := u.leaf
      have eq : t.text = ":" ↔ v.text = ":" := (sameWord (.inr rfl) (by decide) t).symm.trans (by rw [e];exact sameWord (.inr rfl) (by decide) v)
      have word : (t.text == ":") = (v.text == ":") := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using eq)
      simp only [Tree.isLeafOf,word] <;> rfl

theorem Alike.take {xs ys : List Tree} (h : Alike xs ys) (n : Nat) : Alike (xs.take n) (ys.take n) := by
  have eq := h.eq
  rw [forms_map,forms_map] at eq
  exact ⟨by rw [forms_map,forms_map,List.map_take,List.map_take,eq],
    fun k hk => h.good k (List.mem_of_mem_take hk)⟩

theorem Alike.drop {xs ys : List Tree} (h : Alike xs ys) (n : Nat) : Alike (xs.drop n) (ys.drop n) := by
  have eq := h.eq
  rw [forms_map,forms_map] at eq
  exact ⟨by rw [forms_map,forms_map,List.map_drop,List.map_drop,eq],
    fun k hk => h.good k (List.mem_of_mem_drop hk)⟩

theorem collect {α : Type} {xs ys : List Tree} (h : Alike xs ys) (q : String) (f g : Tree → Option α)
    (each : ∀ a b, Same a b → b.prod = q → weight b ≤ size ys → (f a).isSome = true → (g b).isSome = true)
    (ok : ((xs.filter (·.prod == q)).mapM f).isSome = true) :
    ((ys.filter (·.prod == q)).mapM g).isSome = true := by
  have paired := h.filter q
  obtain ⟨roles,sub⟩ := h.filtered q
  generalize size ys = bound at each sub
  generalize xs.filter (·.prod == q) = l at paired ok
  generalize ys.filter (·.prod == q) = r at paired roles sub ⊢
  clear h
  induction l generalizing r with
  | nil => rw [paired.nil]; rfl
  | cons a l ih =>
    obtain ⟨b,r,rfl,u,v⟩ := paired.cons
    rw [size_cons] at sub
    rw [List.mapM_cons] at ok ⊢
    obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨x,first,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_,hb⟩ := Option.isSome_iff_exists.mp (each _ _ u (roles _ List.mem_cons_self) (by omega)
      (by rw [first]; rfl))
    have more : (l.mapM f).isSome = true := by rw [rest]; rfl
    have tail := ih more r v (fun k hk => roles k (List.mem_cons_of_mem _ hk)) (by omega)
    obtain ⟨_,hr⟩ := Option.isSome_iff_exists.mp tail
    rw [hb,hr]; rfl

theorem binderOK {a b : Tree} (s : Same a b) (q : b.prod = "range_binder") (i j : Nat)
    (room : 4 * weight b + 5 ≤ j) (ok : (binder i a).isSome = true) : (binder j b).isSome = true := by
  have h := s.kids (by rw [s.prodEq,q]; decide)
  have sub := kids_size b
  have each := s.good.down (xs := ["range_binder"]) (.inr (List.mem_singleton.mpr q)) exprs
    (by unfold Leads; decide +kernel)
  unfold binder at ok ⊢
  generalize a.kids = xs at h ok
  generalize b.kids = ys at h sub each ⊢
  split at ok
  · obtain ⟨_,_,rfl,h1⟩ := h.pre
    obtain ⟨_,_,rfl,_,h2⟩ := h1.cons
    obtain ⟨x,_,y,rfl,u,_,v⟩ := h2.three
    simp at sub
    split at ok
    · rename_i _ _ l r
      obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp
        (exprOK u (each _ (by simp)) i j (by omega) (by rw [l];rfl))
      obtain ⟨_,hy⟩ := Option.isSome_iff_exists.mp
        (exprOK v (each _ (by simp)) i j (by omega) (by rw [r];rfl))
      simp [hx,hy]
    · cases ok
  · cases ok

theorem rangeOK {a b : Tree} (s : Same a b) (q : b.prod = "range_clause")
    (ok : (rangeClause a).isSome = true) : (rangeClause b).isSome = true := by
  have h := s.kids (by rw [s.prodEq,q];decide)
  have room : 4 * size b.kids + 6 ≤ fuelOf b := by
    have bound := kids_size b
    unfold fuelOf
    unfold weight at bound
    omega
  unfold rangeClause at ok ⊢
  dsimp only at ok ⊢
  rw [h.colon] at ok
  generalize a.kids = xs at ok h
  generalize b.kids = ys at ok h room ⊢
  cases e : ys.findIdx? (·.isLeafOf ":") with
  | none => rw [e] at ok; split at ok <;> contradiction
  | some n =>
    rw [e] at ok
    split at ok
    · rename_i colon heq
      cases heq
      have pair := h.take n
      have tail := h.drop (n+1)
      have sm := subsize (List.take_sublist n ys)
      have sm' := subsize (List.drop_sublist (n+1) ys)
      obtain ⟨_,_,rfl,_,h⟩ := h.cons
      obtain ⟨_,_,rfl,h⟩ := h.pre
      dsimp only at ok ⊢
      split at ok
      · rename_i _ _ _ bs gs cs
        obtain ⟨_,hbs⟩ := Option.isSome_iff_exists.mp
          (collect pair "range_binder" (binder (fuelOf a)) (binder (fuelOf b))
            (fun _ _ t r sub => binderOK t r _ _ (by omega)) (by rw [bs];rfl))
        unfold relations at gs cs
        obtain ⟨_,hgs⟩ := Option.isSome_iff_exists.mp
          (collect pair "relation" (relation (fuelOf a)) (relation (fuelOf b))
            (fun _ _ t r sub => relationOK t r _ _ (by omega)) (by rw [gs];rfl))
        obtain ⟨_,hcs⟩ := Option.isSome_iff_exists.mp
          (collect tail "relation" (relation (fuelOf a)) (relation (fuelOf b))
            (fun _ _ t r sub => relationOK t r _ _ (by omega)) (by rw [cs];rfl))
        simp only [relations,hbs,hgs,hcs]; rfl
      · cases ok
    · cases ok

theorem invariantOK {a b : Tree} (s : Same a b) (q : b.prod = "type_invariant")
    (ok : (typeInvariant a).isSome = true) : (typeInvariant b).isSome = true := by
  have h := s.kids (by rw [s.prodEq,q];decide)
  have shape := s.good.rhs q (by decide) (x := .seq [Ebnf.k "invariant", .alt [
    .seq [.term .ident,Ebnf.k "(",.term .ident,Ebnf.k ")",Ebnf.k ":",.ref "relation"],
    .seq [Ebnf.k "(",.term .ident,Ebnf.k ")",Ebnf.k ":",.ref "range_clause"]], Ebnf.k ";"])
    (by decide +kernel)
  have cases_ : (∃ a b' c d e f g z, b.kids = [a,b',c,d,e,f,g,z] ∧ g.prod = "relation") ∨
      ∃ a b' c d e f z, b.kids = [a,b',c,d,e,f,z] ∧ f.prod = "range_clause" := by
    obtain ⟨x,l,eq,_,sh⟩ := ReadRecords.seq_term shape
    obtain ⟨ys,tail,rfl,hy,ht⟩ := inv_seqCons sh
    obtain ⟨z,_,rfl,_,hn⟩ := ReadRecords.seq_term ht
    rw [eq,inv_seqNil hn]
    obtain ⟨r,hr,sh⟩ := inv_alt hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · repeat obtain ⟨_,_,rfl,_,sh⟩ := ReadRecords.seq_term sh
      obtain ⟨_,_,rfl,done_⟩ := ReadRecords.seq_ref sh
      rw [inv_seqNil done_]
      exact .inl ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩
    · repeat obtain ⟨_,_,rfl,_,sh⟩ := ReadRecords.seq_term sh
      obtain ⟨_,_,rfl,done_⟩ := ReadRecords.seq_ref sh
      rw [inv_seqNil done_]
      exact .inr ⟨_,_,_,_,_,_,_,rfl,rfl⟩
  unfold typeInvariant at ok ⊢
  generalize a.kids = xs at h ok
  generalize b.kids = ys at h cases_ ⊢
  split at ok
  · obtain ⟨_,_,rfl,_,h1⟩ := h.cons
    obtain ⟨_,_,rfl,h2⟩ := h1.pre
    obtain ⟨_,_,rfl,_,h3⟩ := h2.cons
    obtain ⟨_,_,rfl,h4⟩ := h3.pre
    obtain ⟨_,_,rfl,_,h5⟩ := h4.cons
    obtain ⟨_,y,_,rfl,_,u,_⟩ := h5.three
    have eq : y.prod = "relation" := by simp at cases_; grind
    rw [Option.isSome_map] at ok
    simpa using relationOK u eq _ (fuelOf y) (by unfold weight fuelOf;omega) ok
  · obtain ⟨_,_,rfl,_,h1⟩ := h.cons
    obtain ⟨_,_,rfl,_,h2⟩ := h1.cons
    obtain ⟨_,_,rfl,h3⟩ := h2.pre
    obtain ⟨_,_,rfl,_,h4⟩ := h3.cons
    obtain ⟨_,y,_,rfl,_,u,_⟩ := h4.three
    have eq : y.prod = "range_clause" := by simp at cases_; grind
    rw [Option.isSome_map] at ok
    simpa using rangeOK u eq ok
  · cases ok

end Kernel.ReadProgram.Declarations.Transfer
