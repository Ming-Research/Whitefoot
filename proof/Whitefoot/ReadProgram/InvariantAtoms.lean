module

public import Whitefoot.ReadProgram.InvariantTransport

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open DeliveryProof RelRead

def atomNames := ["atom","atom_list","place","pbase","borrow_expr","psuffix","range_tail"]
def AtomPart (n : Tree) := n.prod = "" ∨ n.prod ∈ atomNames

theorem AtomPart.down {n : Tree} (h : AtomPart n) (good : Sound n) : ∀ k ∈ n.kids, AtomPart k := by
  cases n with
  | leaf => simp [Tree.kids]
  | node q ks =>
    obtain ⟨p,hp,hs⟩ := ReadTrees.shapes_kids (good.shape q ks rfl)
    have closure : ∀ x ∈ "" :: atomNames, x = "" ∨
        ReadRecords.onRhs x (fun e => (refsE e).all atomNames.contains) = true := by decide +kernel
    have valid := closure q (List.mem_cons.mpr h)
    rcases valid with rfl | valid
    · change none = some p at hp; cases hp
    have kids := ReadRecords.onRhs_of valid hp
    intro k hk
    rcases ReadRecords.kid_of hs k hk with ⟨_,_,rfl,_⟩ | ⟨r,l,rfl,mem,_⟩
    · exact .inl rfl
    · exact .inr (List.contains_iff_mem.mp (List.all_eq_true.mp kids r mem))

theorem AtomPart.kids {a b : Tree} (h : AtomPart b) (s : Same a b) : Alike a.kids b.kids := by
  apply s.kids
  rw [s.prodEq]
  have all : ∀ q ∈ "" :: atomNames, q ≠ "callee" ∧ q ≠ "targs" := by decide
  exact all _ (List.mem_cons.mpr h)

theorem Alike.pre {t : Tok} {xs ys : List Tree} (h : Alike (.leaf t :: xs) ys) :
    ∃ u rest, ys = .leaf u :: rest ∧ Alike xs rest := by
  obtain ⟨y,rest,rfl,a,b⟩ := h.cons
  obtain ⟨u,rfl,_⟩ := a.leaf
  exact ⟨u,rest,rfl,b⟩

theorem Alike.endLeaf {t : Tok} {ys : List Tree} (h : Alike [.leaf t] ys) :
    ∃ u, ys = [.leaf u] := by
  obtain ⟨u,l,rfl,tail⟩ := h.pre
  exact ⟨u,by rw [tail.nil]⟩

@[simp] theorem leaf_weight (t : Tok) : weight (.leaf t) = 1 := rfl

-- Each index surrounds the next atom with two tokens. A list consumes
-- at least one token per step, even after a change of callee spelling.
mutual
theorem atomOK {a b : Tree} (s : Same a b) (p : AtomPart b) (i j : Nat)
    (room : 4 * weight b ≤ j) (ok : (atom i a).isSome = true) : (atom j b).isSome = true := by
  have kids := p.kids s
  have pos := s.good.positive
  have sub := kids_size b
  have each := p.down s.good
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [atom] at ok ⊢
      generalize a.kids = xs at ok kids
      generalize b.kids = ys at kids sub each ⊢
      split at ok
      · obtain ⟨u,rfl,h⟩ := kids.one
        obtain ⟨t,rfl,e⟩ := h.leaf
        have same := ((literal _).symm.trans (congrArg Kernel.literalValue e)).trans (literal _)
        rw [same] at ok
        exact ok
      · rename_i x _
        obtain ⟨u,rfl,h⟩ := kids.one
        split at ok
        · rename_i eq
          rw [h.prodEq] at eq
          have result := placeOK h (each u List.mem_cons_self) i j (by simp at sub; omega) ok
          cases u with
          | leaf => cases eq
          | node => simp only [eq,↓reduceIte]; exact result
        · cases ok
      · cases ok
termination_by i

theorem placeOK {a b : Tree} (s : Same a b) (p : AtomPart b) (i j : Nat)
    (room : 4 * weight b ≤ j + 1) (ok : (place i a).isSome = true) : (place j b).isSome = true := by
  have kids := p.kids s
  have pos := s.good.positive
  have sub := kids_size b
  have each := p.down s.good
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [place] at ok ⊢
      generalize a.kids = xs at ok kids
      generalize b.kids = ys at kids sub each ⊢
      cases xs with
      | nil => cases ok
      | cons x xs =>
        obtain ⟨u,l,rfl,h,t⟩ := kids.cons
        rw [size_cons] at sub
        dsimp only at ok ⊢
        split at ok
        · rename_i a read
          have pu := each u List.mem_cons_self
          have width := h.good.positive
          have got := baseOK (pu.kids h) (pu.down h.good) i j
            (by have := kids_size u; omega) (by rw [read]; rfl)
          obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp got
          rw [hv]
          exact stepsOK t (fun k hk => each k (List.mem_cons_of_mem _ hk)) i j a v (by omega) ok
        · cases ok
termination_by i

theorem baseOK {xs ys : List Tree} (s : Alike xs ys) (p : ∀ n ∈ ys, AtomPart n) (i j : Nat)
    (room : 4 * size ys ≤ j + 2) (ok : (pbase i xs).isSome = true) : (pbase j ys).isSome = true := by
  cases i with
  | zero => cases ok
  | succ i =>
    rw [pbase.eq_def] at ok
    split at ok
    · cases ok
    · rename_i fuel heq
      cases heq
      obtain ⟨t,rfl⟩ := s.endLeaf
      simp at room
      cases j with
      | zero => omega
      | succ => rfl
    · rename_i fuel heq
      cases heq
      obtain ⟨_,_,rfl,s1⟩ := s.pre
      obtain ⟨_,_,rfl,s2⟩ := s1.pre
      obtain ⟨u,l,rfl,s3⟩ := s2.pre
      simp at room
      cases j with
      | zero => omega
      | succ j =>
        rw [pbase,Option.isSome_map]
        rw [Option.isSome_map] at ok
        have sub := subsize (List.filter_sublist (p := fun k : Tree => k.prod == "psuffix") (l := l))
        exact stepsOK (s3.filter "psuffix") (fun k hk => p k (by simp [(List.mem_filter.mp hk).1])) i j _ _
          (by omega) ok
    · cases ok
termination_by i

theorem stepsOK {xs ys : List Tree} (s : Alike xs ys) (p : ∀ n ∈ ys, AtomPart n) (i j : Nat)
    (a b : Term) (room : 4 * size ys + 1 ≤ j) (ok : (stepsOn i a xs).isSome = true) :
    (stepsOn j b ys).isSome = true := by
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs with
      | nil => rw [s.nil]; rfl
      | cons x xs =>
        obtain ⟨u,l,rfl,h,t⟩ := s.cons
        have w := h.good.positive
        rw [size_cons] at room
        have rest := stepsOK t (fun k hk => p k (List.mem_cons_of_mem _ hk)) i j
        have pu := p u List.mem_cons_self
        have kids := pu.kids h
        have each := pu.down h.good
        have sub := kids_size u
        rw [stepsOn] at ok ⊢
        generalize x.kids = vs at ok kids
        generalize u.kids = ws at kids sub each ⊢
        split at ok
        case h_2 => cases ok
        rename_i next step
        split at step
        · obtain ⟨_,_,rfl,h1⟩ := kids.pre
          obtain ⟨_,rfl⟩ := h1.endLeaf
          exact rest _ _ (by omega) ok
        · obtain ⟨_,_,rfl,h1⟩ := kids.pre
          obtain ⟨_,_,rfl,h2⟩ := h1.pre
          obtain ⟨_,_,rfl,h3⟩ := h2.pre
          obtain ⟨_,rfl⟩ := h3.endLeaf
          exact rest _ _ (by omega) ok
        · obtain ⟨_,rfl⟩ := kids.endLeaf
          exact rest _ _ (by omega) ok
        · obtain ⟨_,_,rfl,h1⟩ := kids.pre
          obtain ⟨y,_,rfl,hy,h2⟩ := h1.cons
          obtain ⟨_,rfl⟩ := h2.endLeaf
          simp at sub
          obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp step
          have got := atomOK hy (each y (by simp)) i j (by omega) (by rw [e]; rfl)
          obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp got
          simp only [hz,Option.map_some]
          exact rest _ _ (by omega) ok
        · cases step
termination_by i
end

end Kernel.ReadProgram.Declarations.Transfer
