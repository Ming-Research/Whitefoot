module

public import Whitefoot.ReadProgram.InvariantCalls
public import Whitefoot.DescribeProof.Forms.Params

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open RelRead DeliveryProof

def Among (ns : List String) (k : Tree) := k.prod = "" ∨ k.prod ∈ ns

def Leads (xs ys : List String) : Prop := ∀ q ∈ xs, ReadRecords.onRhs q (fun e =>
  (refsE e).all ys.contains) = true

theorem Sound.down {n : Tree} (s : Sound n) {xs : List String} (h : Among xs n) (ys : List String)
    (flow : Leads xs ys) : ∀ k ∈ n.kids, Among ys k := by
  cases n with
  | leaf => simp [Tree.kids]
  | node q ks =>
    obtain ⟨p,hp,hs⟩ := ReadTrees.shapes_kids (s.shape q ks rfl)
    rcases h with empty | mem
    · change q = "" at empty; subst q; change none = some p at hp; cases hp
    have kids := ReadRecords.onRhs_of (flow q mem) hp
    intro k hk
    rcases ReadRecords.kid_of hs k hk with ⟨_,_,rfl,_⟩ | ⟨r,l,rfl,mem,_⟩
    · exact .inl rfl
    exact .inr (List.contains_iff_mem.mp (List.all_eq_true.mp kids r mem))

theorem Among.kids {ns : List String} {a b : Tree} (h : Among ns b) (s : Same a b)
    (out : ∀ q ∈ "" :: ns, q ≠ "callee" ∧ q ≠ "targs") : Alike a.kids b.kids := by
  apply s.kids
  rw [s.prodEq]
  exact out _ (List.mem_cons.mpr h)

theorem Alike.three {a b c : Tree} {ys : List Tree} (h : Alike [a,b,c] ys) :
    ∃ x y z, ys = [x,y,z] ∧ Same a x ∧ Same b y ∧ Same c z := by
  obtain ⟨_,_,rfl,s,h⟩ := h.cons
  obtain ⟨_,_,rfl,t,h⟩ := h.cons
  obtain ⟨_,rfl,u⟩ := h.one
  exact ⟨_,_,_,rfl,s,t,u⟩

def sums := ["affine_term","affine_add_op"]
def factors := ["affine_factor"]
def exprs := ["affine_expr"]

theorem factorExpr {a b c : Tree} {n : Tree} (h : Sound n) (p : Among factors n)
    (eq : n.kids = [a,b,c]) : Among exprs b := by
  rcases p with empty | mem
  · cases n with
    | leaf => cases eq
    | node q ks =>
      obtain ⟨_,hp,_⟩ := ReadTrees.shapes_kids (h.shape q ks rfl)
      change q = "" at empty; subst q; change none = some _ at hp; cases hp
  have e := List.mem_singleton.mp mem
  obtain ⟨ks,rfl⟩ := FormsProof.node_of_prod (by decide) e
  have shape := Header.rhs (h.shape _ _ rfl)
    (e := .alt [.ref "atom",.ref "call",.seq [Ebnf.k "(",.ref "affine_expr",Ebnf.k ")"]]) (by decide +kernel)
  obtain ⟨y,hy,der⟩ := inv_alt shape
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl
  · obtain ⟨_,_,rfl,_,_⟩ := inv_ref der; cases eq
  · obtain ⟨_,_,rfl,_,_⟩ := inv_ref der; cases eq
  obtain ⟨_,_,rfl,_,tail⟩ := ReadRecords.seq_term der
  obtain ⟨_,_,rfl,_⟩ := ReadRecords.seq_ref tail
  cases eq
  exact .inr List.mem_cons_self

mutual
theorem exprOK {a b : Tree} (s : Same a b) (p : Among exprs b) (i j : Nat)
    (room : 4 * weight b + 5 ≤ j) (ok : (affineExpr i a).isSome = true) :
    (affineExpr j b).isSome = true := by
  have h := p.kids s (by decide)
  have each := s.good.down p sums (by unfold Leads; decide +kernel)
  have sub := kids_size b
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [affineExpr] at ok ⊢
      generalize a.kids = xs at ok h
      generalize b.kids = ys at h each sub ⊢
      cases xs with
      | nil => cases ok
      | cons x xs =>
        obtain ⟨y,l,rfl,t,rest⟩ := h.cons
        rw [size_cons] at sub
        dsimp only at ok ⊢
        cases e : affineTerm i x with
        | none => rw [e] at ok; cases ok
        | some first =>
          rw [e] at ok
          have got := termOK t (each y List.mem_cons_self) i j (by omega) (by rw [e]; rfl)
          obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp got
          rw [hv]
          have pos := t.good.positive
          exact tailOK rest (fun k hk => each k (List.mem_cons_of_mem _ hk)) i j first v (by omega) ok
termination_by i

theorem tailOK {xs ys : List Tree} (h : Alike xs ys) (p : ∀ n ∈ ys, Among sums n) (i j : Nat)
    (a b : Term) (room : 4 * size ys + 1 ≤ j) (ok : (addTail i a xs).isSome = true) :
    (addTail j b ys).isSome = true := by
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs with
      | nil => rw [h.nil]; rfl
      | cons op xs =>
        cases xs with
        | nil => cases ok
        | cons x xs =>
          obtain ⟨op',_,rfl,h1,h⟩ := h.cons
          obtain ⟨y,l,rfl,h2,rest⟩ := h.cons
          rw [size_cons,size_cons] at room
          have pos := h1.good.positive
          rw [addTail] at ok ⊢
          cases e : affineTerm i x with
          | none => rw [e] at ok; cases ok
          | some first =>
            rw [e] at ok
            have got := termOK h2 (p y (by simp)) i j (by omega) (by rw [e]; rfl)
            obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp got
            rw [hv]
            exact tailOK rest (fun k hk => p k (by simp [hk])) i j _ _ (by omega) ok
termination_by i

theorem termOK {a b : Tree} (s : Same a b) (p : Among sums b) (i j : Nat)
    (room : 4 * weight b + 4 ≤ j) (ok : (affineTerm i a).isSome = true) :
    (affineTerm j b).isSome = true := by
  have h := p.kids s (by decide)
  have each := s.good.down p factors (by unfold Leads; decide +kernel)
  have sub := kids_size b
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [affineTerm] at ok ⊢
      generalize a.kids = xs at ok h
      generalize b.kids = ys at h each sub ⊢
      split at ok
      · obtain ⟨y,rfl,t⟩ := h.one
        exact factorOK t (each _ List.mem_cons_self) i j (by simp at sub; omega) ok
      · obtain ⟨x,y,z,rfl,u,_,v⟩ := h.three
        simp at sub
        split at ok
        · rename_i _ _ left right
          have l := factorOK u (each _ List.mem_cons_self) i j (by omega) (by rw [left]; rfl)
          have r := factorOK v (each _ (by simp)) i j (by omega) (by rw [right]; rfl)
          obtain ⟨_,l⟩ := Option.isSome_iff_exists.mp l
          obtain ⟨_,r⟩ := Option.isSome_iff_exists.mp r
          simp [l,r]
        · cases ok
      · cases ok
termination_by i

theorem factorOK {a b : Tree} (s : Same a b) (p : Among factors b) (i j : Nat)
    (room : 4 * weight b + 3 ≤ j) (ok : (affineFactor i a).isSome = true) :
    (affineFactor j b).isSome = true := by
  have h := p.kids s (by decide)
  have sub := kids_size b
  cases i with
  | zero => cases ok
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [affineFactor] at ok ⊢
      generalize a.kids = xs at ok h
      generalize e : b.kids = ys at h sub ⊢
      split at ok
      · obtain ⟨y,rfl,u⟩ := h.one
        simp at sub
        rw [u.prodEq] at ok
        split at ok
        · rename_i yes
          have q : y.prod = "atom" := eq_of_beq yes
          simpa [yes] using atomOK u (by unfold AtomPart; rw [q]; decide) i j (by omega) ok
        rename_i no
        split at ok
        · rename_i yes
          simpa [yes,no] using callOK u (u.prodEq.trans (eq_of_beq yes)) i j (by omega) ok
        · cases ok
      · obtain ⟨x,y,z,rfl,u,v,w⟩ := h.three
        have l := u.good.positive
        have r := w.good.positive
        simp at sub
        exact exprOK v (factorExpr s.good p e) i j (by omega) ok
      · cases ok
termination_by i
end

end Kernel.ReadProgram.Declarations.Transfer
