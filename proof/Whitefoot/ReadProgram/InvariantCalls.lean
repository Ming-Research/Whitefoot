module

public import Whitefoot.ReadProgram.InvariantAtoms

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open RelRead

theorem atomsOK {xs ys : List Tree} (s : Alike xs ys) (p : ∀ n ∈ ys, AtomPart n) (i j : Nat)
    (room : 4 * size ys + 1 ≤ j) (ok : (atoms i xs).isSome = true) :
    (atoms j ys).isSome = true := by
  induction xs generalizing ys i j with
  | nil => rw [s.nil]; cases j with
           | zero => omega
           | succ => rfl
  | cons x xs ih =>
    obtain ⟨y,l,rfl,h,s⟩ := s.cons
    have w := h.good.positive
    rw [size_cons] at room
    cases i with
    | zero => cases ok
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [atoms] at ok ⊢
        split at ok
        · rename_i a args first tail
          have fst := atomOK h (p y List.mem_cons_self) i j (by omega) (by rw [first]; rfl)
          have snd := ih s (fun k hk => p k (List.mem_cons_of_mem _ hk)) i j (by omega) (by rw [tail]; rfl)
          obtain ⟨_,f⟩ := Option.isSome_iff_exists.mp fst
          obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp snd
          rw [f,t]; rfl
        · cases ok

theorem Alike.hasNodeEq {xs ys : List Tree} (h : Alike xs ys) (q : String) :
    hasNode xs q = hasNode ys q := by
  have eq := h.eq
  rw [forms_map,forms_map] at eq
  simpa [hasNode, List.any_map, Function.comp_def,prod] using congrArg (fun ks => hasNode ks q) eq

theorem callOK {a b : Tree} (s : Same a b) (q : a.prod = "call") (i j : Nat)
    (room : 4 * weight b + 2 ≤ j) (ok : (call i a).isSome = true) : (call j b).isSome = true := by
  have h := s.kids (by rw [q]; decide)
  have marker : hasLeaf a.kids "musttail" = hasLeaf b.kids "musttail" := h.has (by decide +kernel) (by decide)
  have other : hasLeaf a.kids "spawn" = hasLeaf b.kids "spawn" := h.has (by decide +kernel) (by decide)
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [call] at ok ⊢
      dsimp only at ok ⊢
      rw [marker,other,h.hasNodeEq] at ok
      split at ok
      · cases ok
      rename_i no
      rw [ite_eq_right no]
      rcases h.find "callee" with ⟨ha,_⟩ | ⟨_,_,ha,hb,_⟩
      · rw [ha] at ok; cases ok
      rw [ha] at ok
      rw [hb]
      dsimp only at ok ⊢
      rw [Option.isSome_map] at ok ⊢
      rcases h.find "atom_list" with ⟨_,hb⟩ | ⟨x,y,ha,hb,u,prod,w⟩
      · rw [hb]
        cases j with
        | zero => omega
        | succ => rfl
      rw [ha] at ok
      rw [hb]
      have p : AtomPart y := by unfold AtomPart; rw [← u.prodEq,prod]; decide
      have smaller := subsize (List.filter_sublist (p := fun k : Tree => k.prod == "atom") (l := y.kids))
      exact atomsOK ((p.kids u).filter "atom") (fun n hn => p.down u.good n (List.mem_filter.mp hn).1) i j
        (by have := kids_size b; have := kids_size y; omega) ok

end Kernel.ReadProgram.Declarations.Transfer
