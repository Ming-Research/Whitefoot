module

public import Whitefoot.DerivationProof.Affine
public import Whitefoot.DerivationStatements

/-!
# The proof of DER-1 steps 1 and 2

The first part of the proof of `DerElaborationSound` (the naming of the
combinations is `Names.lean`): a valuation that makes a well-formed
problem and its obligation's use true extends to one that makes the problem
steps 1 and 2 complete true.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

The valuation is extended one atom at a time, as the derivation introduces
atoms: a read it registers takes the content of its version along its path
(`register_ext`), and a bound variable of an owed range clause's negation
takes the value of a tuple at which the clause fails (`goalNeg_ext`). Each
atom the derivation introduces is fresh: every atom the completed problem
names lies below its next atom (`Bnd`), so an extension leaves every literal
already there as it was (`holds_of_agree`). Each step of steps 1 and 2 keeps
the invariant `Inv`, from the problem before them (`init_ext`) through every
opening of step 2 (`openRead_ext`, `openTruth_inv`, `openValue_inv`,
`openAll_ext`) and every
round of step 1 (`instRound_ext`) to the completed problem
(`complete_ext`). A definition and a join choice hold in the case the
version's definition and the join's taken case select; an instance holds
because its range fact holds at the tuple its expressions take, which
`bindSchema` writes as a substitution whose values are those REL-1's meaning
gives the fact's atoms there (`bindSchema_ext`). The helpers live in
`Kernel.Der.Elaborate`.
-/

@[expose] public section


namespace Kernel.Der.Elaborate

/-! ## Lists -/

theorem foldl_flat {α β : Type} (F : List β → α → List β) (g : α → List β)
    (hF : ∀ acc x, F acc x = acc ++ g x) :
    ∀ (l : List α) (acc : List β), l.foldl F acc = acc ++ l.flatMap g
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_flat F g hF l, hF, List.flatMap_cons, List.append_assoc]

theorem foldl_app {α β : Type} (g : α → List β) (l : List α) (acc : List β) :
    l.foldl (fun acc x => acc ++ g x) acc = acc ++ l.flatMap g :=
  foldl_flat _ g (fun _ _ => rfl) l acc

theorem mem_foldl_app {α β : Type} (g : α → List β) {l : List α} {x : α} {b : β}
    (acc : List β) (hx : x ∈ l) (hb : b ∈ g x) :
    b ∈ l.foldl (fun acc x => acc ++ g x) acc := by
  rw [foldl_app]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hb⟩)

theorem foldl_all {α β : Type} {F : List β → α → List β} {Q : β → Prop}
    (hF : ∀ acc x, (∀ b ∈ acc, Q b) → ∀ b ∈ F acc x, Q b) :
    ∀ (l : List α) (acc : List β), (∀ b ∈ acc, Q b) → ∀ b ∈ l.foldl F acc, Q b
  | [], _, h => h
  | x :: l, acc, h => foldl_all hF l (F acc x) (hF acc x h)

theorem foldl_inv {α β : Type} {F : β → α → β} {Q : β → Prop} {R : α → Prop}
    (hF : ∀ b x, R x → Q b → Q (F b x)) :
    ∀ (l : List α), (∀ x ∈ l, R x) → ∀ b, Q b → Q (l.foldl F b)
  | [], _, _, h => h
  | x :: l, hl, b, h =>
    foldl_inv hF l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (F b x)
      (hF b x (hl x List.mem_cons_self) h)

theorem mem_foldl_keep {α β : Type} {F : List β → α → List β}
    (hm : ∀ acc y c, c ∈ acc → c ∈ F acc y) :
    ∀ (l : List α) (acc : List β) (c : β), c ∈ acc → c ∈ l.foldl F acc
  | [], _, _, h => h
  | y :: l, acc, c, h => mem_foldl_keep hm l (F acc y) c (hm acc y c h)

theorem mem_foldl_of {α β : Type} {F : List β → α → List β} {x : α} {b : β}
    (hb : ∀ acc, b ∈ F acc x) (hm : ∀ acc y c, c ∈ acc → c ∈ F acc y) :
    ∀ (l : List α) (acc : List β), x ∈ l → b ∈ l.foldl F acc
  | [], _, h => by simp at h
  | y :: l, acc, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact mem_foldl_keep hm l (F acc _) b (hb acc)
    · exact mem_foldl_of hb hm l (F acc y) h

theorem mem_dedup_aux {α : Type} [DecidableEq α] (l0 : List α) :
    ∀ (l acc : List α), (∀ y ∈ acc, y ∈ l0) → (∀ y ∈ l, y ∈ l0) →
      ∀ y ∈ l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc, y ∈ l0
  | [], _, hacc, _ => hacc
  | x :: l, acc, hacc, hl => by
    refine mem_dedup_aux l0 l (if acc.contains x then acc else acc ++ [x]) ?_
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    intro y hy
    by_cases hc : acc.contains x = true
    · rw [ite_eq_left hc] at hy
      exact hacc y hy
    · rw [ite_eq_right hc] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hacc y hy
      · rw [List.mem_singleton] at hy
        subst hy
        exact hl _ List.mem_cons_self

theorem mem_dedup {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ dedup l) : x ∈ l :=
  mem_dedup_aux l l [] (fun _ hy => by simp at hy) (fun _ hy => hy) x h

theorem mem_of_getElem? {α : Type} : ∀ (l : List α) (k : Nat) (a : α), l[k]? = some a → a ∈ l
  | [], _, _, h => by simp at h
  | x :: l, 0, a, h => by
    simp at h
    subst h
    exact List.mem_cons_self
  | _ :: l, k + 1, a, h => by
    simp at h
    exact List.mem_cons_of_mem _ (mem_of_getElem? l k a h)

theorem mem_getD_nil {β : Type} {l : List (List β)} {i : Nat} {b : β}
    (h : b ∈ l.getD i []) : ∃ c ∈ l, b ∈ c := by
  rw [List.getD_eq_getElem?_getD] at h
  cases h' : l[i]? with
  | none => rw [h'] at h; simp at h
  | some c =>
    rw [h'] at h
    exact ⟨c, mem_of_getElem? l i c h', by simpa using h⟩

theorem getD_none_some {α : Type} {l : List (Option α)} {i : Nat} {x : α}
    (h : l.getD i none = some x) : l[i]? = some (some x) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases h' : l[i]? with
  | none => rw [h'] at h; simp at h
  | some o =>
    rw [h'] at h
    simp only [Option.getD_some] at h
    rw [h]

theorem mem_of_mem_zip {α β : Type} {a : α} {b : β} :
    ∀ (l₁ : List α) (l₂ : List β), (a, b) ∈ l₁.zip l₂ → a ∈ l₁ ∧ b ∈ l₂
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    rw [List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_of_mem_zip l₁ l₂ h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem exists_mem_zip {α β : Type} {a : α} :
    ∀ (l₁ : List α) (l₂ : List β), l₂.length = l₁.length → a ∈ l₁ → ∃ b, (a, b) ∈ l₁.zip l₂
  | [], _, _, h => by simp at h
  | _ :: _, [], hl, _ => by simp at hl
  | x :: l₁, y :: l₂, hl, h => by
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨y, List.mem_cons_self⟩
    · have hl' : l₂.length = l₁.length := by simpa using hl
      obtain ⟨b, hb⟩ := exists_mem_zip l₁ l₂ hl' h
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

theorem mem_of_mem_drop {α : Type} {a : α} : ∀ (k : Nat) (l : List α), a ∈ l.drop k → a ∈ l
  | 0, _, h => h
  | _ + 1, [], h => h
  | k + 1, _ :: l, h => List.mem_cons_of_mem _ (mem_of_mem_drop k l h)

/-- The entry of a list at an index, zero past its end. -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n

theorem range_map_nth : ∀ xs : List Int, (List.range xs.length).map (nth xs) = xs
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h : (nth (x :: xs) ∘ Nat.succ) = nth xs := rfl
    rw [h]
    exact congrArg (List.cons x) (range_map_nth xs)

/-! ## The atoms of expressions -/

theorem atoms_iff {P : Atom → Prop} {e : Affine} :
    (∀ a ∈ e.atoms, P a) ↔ ∀ t ∈ e.coeffs, P t.1 := by
  constructor
  · intro h t ht
    exact h t.1 (List.mem_map_of_mem ht)
  · intro h a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact h t ht

theorem ap_foldl_addTerm {P : Atom → Prop} :
    ∀ (q l : List (Atom × Int)), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1
  | [], _, hl, _ => hl
  | u :: q, l, hl, hq =>
    ap_foldl_addTerm q _ (Affine.addTerm_keys P l u.1 u.2 (hq u List.mem_cons_self) hl)
      (fun v hv => hq v (List.mem_cons_of_mem _ hv))

theorem ap_ofConst {P : Atom → Prop} (c : Int) : ∀ a ∈ (Affine.ofConst c).atoms, P a := by
  intro a ha
  simp [Affine.ofConst, Affine.atoms] at ha

theorem ap_var {P : Atom → Prop} {x : Atom} (h : P x) : ∀ a ∈ (Affine.var x).atoms, P a := by
  intro a ha
  have : a = x := by simpa [Affine.var, Affine.atoms] using ha
  subst this
  exact h

theorem ap_add {P : Atom → Prop} {p q : Affine} (hp : ∀ a ∈ p.atoms, P a)
    (hq : ∀ a ∈ q.atoms, P a) : ∀ a ∈ (Affine.add p q).atoms, P a :=
  atoms_iff.mpr (ap_foldl_addTerm q.coeffs p.coeffs (atoms_iff.mp hp) (atoms_iff.mp hq))

theorem ap_scale {P : Atom → Prop} {p : Affine} (k : Int) (hp : ∀ a ∈ p.atoms, P a) :
    ∀ a ∈ (Affine.scale k p).atoms, P a := by
  unfold Affine.scale
  split
  · exact ap_ofConst 0
  · refine (atoms_iff (P := P)).mpr ?_
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact atoms_iff.mp hp u hu

theorem ap_sub {P : Atom → Prop} {p q : Affine} (hp : ∀ a ∈ p.atoms, P a)
    (hq : ∀ a ∈ q.atoms, P a) : ∀ a ∈ (p - q).atoms, P a :=
  ap_add hp (ap_scale (-1) hq)

theorem ap_addA {P : Atom → Prop} {p q : Affine} (hp : ∀ a ∈ p.atoms, P a)
    (hq : ∀ a ∈ q.atoms, P a) : ∀ a ∈ (p + q).atoms, P a :=
  ap_add hp hq

theorem ap_term {P : Atom → Prop} {x : Atom} (c : Int) (h : P x) :
    ∀ a ∈ (Affine.term x c).atoms, P a :=
  atoms_iff.mpr (Affine.addTerm_keys P [] x c h (fun u hu => by simp at hu))

theorem ap_one {P : Atom → Prop} : ∀ a ∈ (1 : Affine).atoms, P a := ap_ofConst 1

theorem ap_zero {P : Atom → Prop} : ∀ a ∈ (0 : Affine).atoms, P a := ap_ofConst 0

theorem ap_foldl_bind {P : Atom → Prop} (f : Atom → Affine) :
    ∀ (l : List (Atom × Int)) (acc : Affine), (∀ a ∈ acc.atoms, P a) →
      (∀ t ∈ l, ∀ a ∈ (f t.1).atoms, P a) →
      ∀ a ∈ (l.foldl (fun acc t => Affine.add acc (Affine.scale t.2 (f t.1))) acc).atoms, P a
  | [], _, h, _ => h
  | t :: l, _, h, hl =>
    ap_foldl_bind f l _ (ap_add h (ap_scale t.2 (hl t List.mem_cons_self)))
      (fun u hu => hl u (List.mem_cons_of_mem _ hu))

theorem ap_bind {P : Atom → Prop} {f : Atom → Affine} {p : Affine}
    (h : ∀ b ∈ p.atoms, ∀ a ∈ (f b).atoms, P a) : ∀ a ∈ (Affine.bind f p).atoms, P a :=
  ap_foldl_bind f p.coeffs _ (ap_ofConst p.const)
    (fun t ht => h t.1 (List.mem_map_of_mem ht))

/-! ## Values read only their atoms -/

theorem terms_congr {v w : Atom → Int} :
    ∀ (l : List (Atom × Int)), (∀ t ∈ l, v t.1 = w t.1) → Affine.terms v l = Affine.terms w l
  | [], _ => rfl
  | t :: rest, h => by
    rw [Affine.terms_cons, Affine.terms_cons, h t List.mem_cons_self,
      terms_congr rest (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem eval_congr {v w : Atom → Int} {e : Affine} (h : ∀ a ∈ e.atoms, v a = w a) :
    e.eval v = e.eval w := by
  rw [Affine.eval_eq, Affine.eval_eq, terms_congr e.coeffs (atoms_iff.mp h)]

theorem eval_var_sub_var (v : Atom → Int) (a b : Atom) :
    (Affine.var a - Affine.var b).eval v = v a - v b := by
  rw [Affine.sub_def, Affine.eval_sub, Affine.eval_var, Affine.eval_var]

theorem eval_var_sub_const (v : Atom → Int) (a : Atom) (c : Int) :
    (Affine.var a - Affine.ofConst c).eval v = v a - c := by
  rw [Affine.sub_def, Affine.eval_sub, Affine.eval_var, Affine.eval_ofConst]

theorem eval_var_sub (v : Atom → Int) (a : Atom) (e : Affine) :
    (Affine.var a - e).eval v = v a - e.eval v := by
  rw [Affine.sub_def, Affine.eval_sub, Affine.eval_var]

/-- The atoms of a step's subscript. -/
def stepAtoms : Step → List Atom
  | .sub e => e.atoms
  | .sel _ => []

theorem pathAtoms_eq (path : List Step) : pathAtoms path = path.flatMap stepAtoms := by
  unfold pathAtoms
  refine (foldl_flat _ stepAtoms ?_ path []).trans (List.nil_append _)
  intro acc s
  cases s <;> simp [stepAtoms]

theorem mem_pathAtoms {path : List Step} {s : Step} {a : Atom} (hs : s ∈ path)
    (ha : a ∈ stepAtoms s) : a ∈ pathAtoms path := by
  rw [pathAtoms_eq]
  exact List.mem_flatMap.mpr ⟨s, hs, ha⟩

theorem sub_mem_pathAtoms {path : List Step} {e : Affine} {a : Atom} (hs : Step.sub e ∈ path)
    (ha : a ∈ e.atoms) : a ∈ pathAtoms path :=
  mem_pathAtoms hs ha

theorem pathAtoms_append (p q : List Step) : pathAtoms (p ++ q) = pathAtoms p ++ pathAtoms q := by
  rw [pathAtoms_eq, pathAtoms_eq, pathAtoms_eq, List.flatMap_append]

theorem pathAtoms_drop {P : Atom → Prop} {path : List Step} (k : Nat)
    (h : ∀ a ∈ pathAtoms path, P a) : ∀ a ∈ pathAtoms (path.drop k), P a := by
  intro a ha
  rw [pathAtoms_eq] at ha
  obtain ⟨s, hs, has⟩ := List.mem_flatMap.mp ha
  exact h a (mem_pathAtoms (mem_of_mem_drop k path hs) has)

theorem step_congr {v w : Atom → Int} {s : Step} (h : ∀ a ∈ stepAtoms s, v a = w a) :
    Step.val v s = Step.val w s := by
  cases s with
  | sel l => rfl
  | sub e =>
    show PathVal.sub (e.eval v) = PathVal.sub (e.eval w)
    rw [eval_congr h]

theorem path_congr {v w : Atom → Int} {path : List Step} (h : ∀ a ∈ pathAtoms path, v a = w a) :
    path.map (Step.val v) = path.map (Step.val w) :=
  List.map_congr_left (fun _ hs => step_congr (fun a ha => h a (mem_pathAtoms hs ha)))

/-- A literal's truth reads only its atoms, the domains and the contents. -/
theorem holds_congr {J J' : Interp} (hd : J'.dom = J.dom) (hm : J'.mem = J.mem) (l : Lit)
    (h : ∀ a ∈ l.atoms, J'.val a = J.val a) : l.holds J' ↔ l.holds J := by
  induction l with
  | le e =>
    show e.eval J'.val ≤ 0 ↔ e.eval J.val ≤ 0
    rw [eval_congr h]
  | eq e =>
    show e.eval J'.val = 0 ↔ e.eval J.val = 0
    rw [eval_congr h]
  | ne e =>
    show e.eval J'.val ≠ 0 ↔ e.eval J.val ≠ 0
    rw [eval_congr h]
  | excl e s =>
    show e.eval J'.val ∉ s ↔ e.eval J.val ∉ s
    rw [eval_congr h]
  | inSet e s =>
    show e.eval J'.val ∈ s ↔ e.eval J.val ∈ s
    rw [eval_congr h]
  | dom q c b =>
    have hc : c.map (Affine.eval J'.val) = c.map (Affine.eval J.val) :=
      List.map_congr_left (fun e he =>
        eval_congr (fun a ha => h a (List.mem_flatMap.mpr ⟨e, he, ha⟩)))
    show J'.dom q (c.map (Affine.eval J'.val)) = b ↔ J.dom q (c.map (Affine.eval J.val)) = b
    rw [hc, hd]
  | same v q v' q' b =>
    have h1 : q.map (Step.val J'.val) = q.map (Step.val J.val) :=
      path_congr (fun a ha => h a (List.mem_append_left _ ha))
    have h2 : q'.map (Step.val J'.val) = q'.map (Step.val J.val) :=
      path_congr (fun a ha => h a (List.mem_append_right _ ha))
    show ((∀ r, J'.mem v (q.map (Step.val J'.val) ++ r) = J'.mem v' (q'.map (Step.val J'.val) ++ r)) ↔
        b = true) ↔
      ((∀ r, J.mem v (q.map (Step.val J.val) ++ r) = J.mem v' (q'.map (Step.val J.val) ++ r)) ↔ b = true)
    rw [h1, h2, hm]
  | band a b iha ihb =>
    show (a.holds J' ∧ b.holds J') ↔ (a.holds J ∧ b.holds J)
    rw [iha (fun x hx => h x (List.mem_append_left _ hx)),
      ihb (fun x hx => h x (List.mem_append_right _ hx))]
  | bor a b iha ihb =>
    show (a.holds J' ∨ b.holds J') ↔ (a.holds J ∨ b.holds J)
    rw [iha (fun x hx => h x (List.mem_append_left _ hx)),
      ihb (fun x hx => h x (List.mem_append_right _ hx))]
  | bxor a b iha ihb =>
    show (a.holds J' ↔ ¬ b.holds J') ↔ (a.holds J ↔ ¬ b.holds J)
    rw [iha (fun x hx => h x (List.mem_append_left _ hx)),
      ihb (fun x hx => h x (List.mem_append_right _ hx))]
  | bnot a iha =>
    show ¬ a.holds J' ↔ ¬ a.holds J
    rw [iha h]

/-! ## Fresh atoms -/

/-- Two valuations agree below `n`, and on the domains and the contents. -/
structure Agree (n : Nat) (J J' : Interp) : Prop where
  val : ∀ a, a < n → J'.val a = J.val a
  dom : J'.dom = J.dom
  mem : J'.mem = J.mem

theorem Agree.refl (n : Nat) (J : Interp) : Agree n J J := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Agree.mono {n m : Nat} {J J' : Interp} (h : Agree n J J') (hm : m ≤ n) : Agree m J J' :=
  ⟨fun a ha => h.val a (Nat.lt_of_lt_of_le ha hm), h.dom, h.mem⟩

theorem Agree.trans {n : Nat} {J J' J'' : Interp} (h : Agree n J J') (h' : Agree n J' J'') :
    Agree n J J'' :=
  ⟨fun a ha => (h'.val a ha).trans (h.val a ha), h'.dom.trans h.dom, h'.mem.trans h.mem⟩

/-- The valuation with the atom `n` given the value `x`. -/
def upd (J : Interp) (n : Atom) (x : Int) : Interp :=
  { J with val := fun a => if a = n then x else J.val a }

theorem upd_at (J : Interp) (n : Atom) (x : Int) : (upd J n x).val n = x := by
  simp [upd]

theorem agree_upd (J : Interp) (n : Atom) (x : Int) : Agree n J (upd J n x) := by
  refine ⟨fun a ha => ?_, rfl, rfl⟩
  have hne : a ≠ n := Nat.ne_of_lt ha
  simp [upd, hne]

/-- Every atom of each literal is below `n`. -/
def LB (n : Nat) (ls : List Lit) : Prop := ∀ l ∈ ls, ∀ a ∈ l.atoms, a < n

theorem LB.mono {n m : Nat} {ls : List Lit} (h : LB n ls) (hm : n ≤ m) : LB m ls :=
  fun l hl a ha => Nat.lt_of_lt_of_le (h l hl a ha) hm

theorem LB.append {n : Nat} {ls ms : List Lit} (h : LB n ls) (h' : LB n ms) : LB n (ls ++ ms) := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h l hl
  · exact h' l hl

/-- Every atom the completed problem names lies below `n`: its reads, its
literals, its facts and instances, and the cases of its definitions and join
choices. -/
structure Bnd (n : Nat) (st : St) : Prop where
  reads : ∀ r ∈ st.reads, r.atom < n ∧ ∀ a ∈ pathAtoms r.path, a < n
  lits : LB n (st.lits ++ st.bounds)
  impls : ∀ i ∈ st.facts ++ st.insts, LB n (i.cond ++ i.prem) ∧ ∀ a ∈ i.concl.atoms, a < n
  defs : ∀ d ∈ st.defs, ∀ cs ∈ d.cases, LB n cs
  choices : ∀ c ∈ st.choices, ∀ cs ∈ c.cases, LB n cs

theorem Bnd.mono {n m : Nat} {st : St} (h : Bnd n st) (hm : n ≤ m) : Bnd m st where
  reads r hr := ⟨Nat.lt_of_lt_of_le (h.reads r hr).1 hm,
    fun a ha => Nat.lt_of_lt_of_le ((h.reads r hr).2 a ha) hm⟩
  lits := h.lits.mono hm
  impls i hi := ⟨(h.impls i hi).1.mono hm, fun a ha => Nat.lt_of_lt_of_le ((h.impls i hi).2 a ha) hm⟩
  defs d hd cs hcs := (h.defs d hd cs hcs).mono hm
  choices c hc cs hcs := (h.choices c hc cs hcs).mono hm

/-- The completed problem so far is fresh below its next atom and true. -/
structure Good (st : St) (J : Interp) : Prop where
  bnd : Bnd st.next st
  holds : st.Holds J

/-- A valuation that agrees below `n` with one that makes a state whose atoms
lie below `n` true makes it true. -/
theorem holds_of_agree {n : Nat} {st : St} {J J' : Interp} (hB : Bnd n st) (hA : Agree n J J')
    (hH : st.Holds J) : st.Holds J' := by
  obtain ⟨hr, hl, hi, hd, hc⟩ := hH
  have hlit : ∀ l : Lit, (∀ a ∈ l.atoms, a < n) → (l.holds J' ↔ l.holds J) :=
    fun l hb => holds_congr hA.dom hA.mem l (fun a ha => hA.val a (hb a ha))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hrm
    have hp : r.path.map (Step.val J'.val) = r.path.map (Step.val J.val) :=
      path_congr (fun a ha => hA.val a ((hB.reads r hrm).2 a ha))
    rw [hA.val r.atom (hB.reads r hrm).1, hp, hA.mem]
    exact hr r hrm
  · intro l hlm
    exact (hlit l (hB.lits l hlm)).mpr (hl l hlm)
  · intro i him hprem
    have hb := hB.impls i him
    refine (hlit i.concl hb.2).mpr (hi i him ?_)
    intro q hq
    exact (hlit q (hb.1 q hq)).mp (hprem q hq)
  · intro d hdm
    obtain ⟨cs, hcs, hall⟩ := hd d hdm
    exact ⟨cs, hcs, fun l hlm => (hlit l (hB.defs d hdm cs hcs l hlm)).mpr (hall l hlm)⟩
  · intro c hcm
    obtain ⟨cs, hcs, hall⟩ := hc c hcm
    exact ⟨cs, hcs, fun l hlm => (hlit l (hB.choices c hcm cs hcs l hlm)).mpr (hall l hlm)⟩

/-- A step of steps 1 and 2: the new state is fresh and true at the new
valuation, which agrees with the old below the old state's next atom. -/
structure Ext (st : St) (J : Interp) (st' : St) (J' : Interp) : Prop where
  good : Good st' J'
  agree : Agree st.next J J'
  le : st.next ≤ st'.next

theorem Ext.refl {st : St} {J : Interp} (h : Good st J) : Ext st J st J :=
  ⟨h, Agree.refl _ _, Nat.le_refl _⟩

theorem Ext.trans {st st' st'' : St} {J J' J'' : Interp} (h : Ext st J st' J')
    (h' : Ext st' J' st'' J'') : Ext st J st'' J'' :=
  ⟨h'.good, h.agree.trans (h'.agree.mono h.le), Nat.le_trans h.le h'.le⟩

/-- A state that differs only in the atoms opened and the instances formed
is as fresh and as true. -/
theorem Good.seen {st : St} {J : Interp} (h : Good st J) (s : List Atom) :
    Good { st with seen := s } J :=
  ⟨⟨h.bnd.reads, h.bnd.lits, h.bnd.impls, h.bnd.defs, h.bnd.choices⟩, h.holds⟩

/-- Adding a definition whose cases lie below the next atom and one of which
holds keeps the state fresh and true. -/
theorem Good.addDef {st : St} {J : Interp} (h : Good st J) (d : Def)
    (hb : ∀ cs ∈ d.cases, LB st.next cs) (hh : ∃ cs ∈ d.cases, ∀ l ∈ cs, l.holds J) :
    Good { st with defs := st.defs ++ [d] } J := by
  obtain ⟨⟨br, bl, bi, bd, bc⟩, ⟨hr, hl, hi, hd, hc⟩⟩ := h
  refine ⟨⟨br, bl, bi, ?_, bc⟩, ⟨hr, hl, hi, ?_, hc⟩⟩
  · intro d' hd' cs hcs
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact bd d' hd' cs hcs
    · rw [List.mem_singleton] at hd'
      subst hd'
      exact hb cs hcs
  · intro d' hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact hd d' hd'
    · rw [List.mem_singleton] at hd'
      subst hd'
      exact hh

/-- Adding a join choice whose cases lie below the next atom and one of
which holds keeps the state fresh and true. -/
theorem Good.addChoice {st : St} {J : Interp} (h : Good st J) (c : Choice)
    (hb : ∀ cs ∈ c.cases, LB st.next cs) (hh : ∃ cs ∈ c.cases, ∀ l ∈ cs, l.holds J) :
    Good { st with choices := st.choices ++ [c] } J := by
  obtain ⟨⟨br, bl, bi, bd, bc⟩, ⟨hr, hl, hi, hd, hc⟩⟩ := h
  refine ⟨⟨br, bl, bi, bd, ?_⟩, ⟨hr, hl, hi, hd, ?_⟩⟩
  · intro c' hc' cs hcs
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact bc c' hc' cs hcs
    · rw [List.mem_singleton] at hc'
      subst hc'
      exact hb cs hcs
  · intro c' hc'
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact hc c' hc'
    · rw [List.mem_singleton] at hc'
      subst hc'
      exact hh

/-! ## Registering a read -/

/-- Registering the read of `ver` along a path whose atoms lie below the next
atom gives an atom whose value, at the extended valuation, is the content of
`ver` along the path. -/
theorem register_ext {st st' : St} {J : Interp} {ver : Nat} {path : List Step} {a : Atom}
    (hG : Good st J) (hp : ∀ x ∈ pathAtoms path, x < st.next)
    (he : st.register ver path = (a, st')) :
    ∃ J', Ext st J st' J' ∧ a < st'.next ∧ J'.val a = J'.mem ver (path.map (Step.val J'.val)) := by
  cases hf : st.reads.find? (fun r => r.ver == ver && r.path == path) with
  | some r =>
    simp only [St.register, hf, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hr : r ∈ st.reads := List.mem_of_find?_eq_some hf
    have hpr := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpr
    obtain ⟨hv, hpth⟩ := hpr
    refine ⟨J, Ext.refl hG, (hG.bnd.reads r hr).1, ?_⟩
    rw [← hv, ← hpth]
    exact hG.holds.1 r hr
  | none =>
    simp only [St.register, hf, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    let x := J.mem ver (path.map (Step.val J.val))
    have hA : Agree st.next J (upd J st.next x) := agree_upd J st.next x
    have hpath : path.map (Step.val (upd J st.next x).val) = path.map (Step.val J.val) :=
      path_congr (fun b hb => hA.val b (hp b hb))
    have hnew : (upd J st.next x).val st.next =
        (upd J st.next x).mem ver (path.map (Step.val (upd J st.next x).val)) :=
      (upd_at J st.next x).trans (congrArg (J.mem ver) hpath.symm)
    have hB' : Bnd (st.next + 1) st := hG.bnd.mono (Nat.le_succ _)
    have hH' : st.Holds (upd J st.next x) := holds_of_agree hG.bnd hA hG.holds
    obtain ⟨br, bl, bi, bd, bc⟩ := hB'
    obtain ⟨hr, hl, hi, hd, hc⟩ := hH'
    refine ⟨upd J st.next x, ⟨⟨⟨?_, bl, bi, bd, bc⟩, ⟨?_, hl, hi, hd, hc⟩⟩, hA, Nat.le_succ _⟩,
      Nat.lt_succ_self _, hnew⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact br r hr'
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact ⟨Nat.lt_succ_self _, fun b hb => Nat.lt_succ_of_lt (hp b hb)⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact hr r hr'
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact hnew

/-! ## Concrete paths -/

theorem mem_zip_map {f : Step → PathVal} {s t : Step} :
    ∀ {A B : List Step}, (s, t) ∈ A.zip B → (f s, f t) ∈ (A.map f).zip (B.map f)
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    rw [List.zip_cons_cons] at h
    rw [List.map_cons, List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1, h2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_map h)

/-- Two concrete paths with different steps at a common position are
prefixes of each other neither way. -/
theorem not_prefix_of_zip : ∀ (A B : List PathVal) (x y : PathVal), (x, y) ∈ A.zip B → x ≠ y →
    isPrefix A B = false ∧ isPrefix B A = false
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: A, b :: B, x, y, h, hxy => by
    rw [List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨hx, hy⟩ := Prod.mk.inj h
      have hab : a ≠ b := by rw [← hx, ← hy]; exact hxy
      have h1 : (a == b) = false := by simpa using hab
      have h2 : (b == a) = false := by simpa using (Ne.symm hab)
      simp [isPrefix, h1, h2]
    · obtain ⟨h1, h2⟩ := not_prefix_of_zip A B x y h hxy
      simp [isPrefix, h1, h2]

/-- A path whose steps agree, at every position it shares with a place, with
the place's steps is the place followed by the rest of the path. -/
theorem path_split (v : Atom → Int) :
    ∀ (path place : List Step), (∀ s t, (s, t) ∈ path.zip place → Step.val v s = Step.val v t) →
      place.length ≤ path.length →
      path.map (Step.val v) = place.map (Step.val v) ++ (path.drop place.length).map (Step.val v)
  | path, [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | s :: path, t :: place, hs, hl => by
    have h1 : Step.val v s = Step.val v t :=
      hs s t (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
    have h2 := path_split v path place
      (fun s' t' h => hs s' t' (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ h))
      (by simp at hl; omega)
    rw [List.map_cons, List.map_cons, List.length_cons, List.drop_succ_cons, List.cons_append, h1, h2]

/-! ## The problem's atoms lie below its next atom -/

theorem mem_atoms_value {p : Problem} {a : Atom} (h : a ∈ p.valueAtoms) : a ∈ p.atoms := by
  unfold Problem.atoms
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem lt_value {p : Problem} (hW : p.WellFormed) {a : Atom} (h : a ∈ p.valueAtoms) :
    a < p.next :=
  hW.1 a (mem_atoms_value h)

theorem facts_concl_lt {p : Problem} (hW : p.WellFormed) {f : List Lit × Lit} (hf : f ∈ p.facts) :
    ∀ a ∈ f.2.atoms, a < p.next := by
  intro a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_right
  exact mem_foldl_app (fun f : List Lit × Lit => f.2.atoms) [] hf ha

theorem truths_lt {p : Problem} (hW : p.WellFormed) {t : TruthDef} (ht : t ∈ p.truths) :
    t.tag < p.next ∧ ∀ a ∈ t.stated.atoms, a < p.next := by
  have h : ∀ a ∈ t.tag :: t.stated.atoms, a < p.next := by
    intro a ha
    apply lt_value hW
    unfold Problem.valueAtoms
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left
    exact mem_foldl_app (fun t : TruthDef => t.tag :: t.stated.atoms) [] ht ha
  exact ⟨h t.tag List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem facts_cond_lt {p : Problem} (hW : p.WellFormed) {f : List Lit × Lit} (hf : f ∈ p.facts) :
    LB p.next f.1 := by
  intro l hl a ha
  apply hW.1
  unfold Problem.atoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  refine mem_foldl_app _ [] hf ?_
  exact mem_foldl_app (fun l : Lit => l.atoms) [] hl ha

theorem schema_cond_lt {p : Problem} (hW : p.WellFormed) {s : Schema} (hs : s ∈ p.allSchemas) :
    LB p.next s.cond := by
  intro l hl a ha
  apply hW.1
  unfold Problem.atoms
  apply List.mem_append_right
  refine mem_foldl_app _ [] hs ?_
  exact mem_foldl_app (fun l : Lit => l.atoms) [] hl ha

theorem bounds_lt {p : Problem} (hW : p.WellFormed) : LB p.next p.bounds := by
  intro l hl a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_right
  exact mem_foldl_app (fun l : Lit => l.atoms) [] hl ha

theorem ranges_lt {p : Problem} (hW : p.WellFormed) {r : Atom × Int × Int} (hr : r ∈ p.ranges) :
    r.1 < p.next := by
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map_of_mem hr

theorem reads_lt {p : Problem} (hW : p.WellFormed) {r : Read} (hr : r ∈ p.reads) :
    r.atom < p.next ∧ ∀ a ∈ pathAtoms r.path, a < p.next := by
  have h : ∀ a ∈ r.atoms, a < p.next := by
    intro a ha
    apply lt_value hW
    unfold Problem.valueAtoms
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact mem_foldl_app (fun r : Read => r.atoms) [] hr ha
  exact ⟨h r.atom List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem vers_lt {p : Problem} (hW : p.WellFormed) {d : Nat × VerDef} (hd : d ∈ p.vers) :
    ∀ a ∈ d.2.atoms, a < p.next := by
  intro a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact mem_foldl_app (fun d : Nat × VerDef => d.2.atoms) [] hd ha

theorem join_sel_lt {p : Problem} (hW : p.WellFormed) {jn : Join} (hj : jn ∈ p.joins) :
    jn.sel < p.next := by
  apply hW.1
  unfold Problem.atoms
  apply List.mem_append_left; apply List.mem_append_right
  refine mem_foldl_app _ [] hj ?_
  exact List.mem_cons_self

theorem join_cases_lt {p : Problem} (hW : p.WellFormed) {jn : Join} (hj : jn ∈ p.joins)
    {c : List Lit} (hc : c ∈ jn.cases) : LB p.next c := by
  intro l hl a ha
  apply hW.1
  unfold Problem.atoms
  apply List.mem_append_left; apply List.mem_append_right
  refine mem_foldl_app _ [] hj ?_
  apply List.mem_cons_of_mem
  refine mem_foldl_app _ [] hc ?_
  exact mem_foldl_app (fun l : Lit => l.atoms) [] hl ha

theorem join_values_lt {p : Problem} (hW : p.WellFormed) {jn : Join} (hj : jn ∈ p.joins)
    {v : Atom × List (Option Affine)} (hv : v ∈ jn.values) :
    v.1 < p.next ∧ ∀ x, some x ∈ v.2 → ∀ a ∈ x.atoms, a < p.next := by
  have h : ∀ a ∈ v.1 :: v.2.foldl (fun b x => b ++ (x.map Affine.atoms).getD []) [], a < p.next := by
    intro a ha
    apply lt_value hW
    unfold Problem.valueAtoms
    apply List.mem_append_left; apply List.mem_append_right
    refine mem_foldl_of ?_ ?_ _ _ hj
    · intro acc
      apply List.mem_append_right
      exact mem_foldl_app _ [] hv ha
    · intro acc y c hc
      exact List.mem_append_left _ (List.mem_append_left _ hc)
  refine ⟨h v.1 List.mem_cons_self, fun x hx a ha => h a (List.mem_cons_of_mem _ ?_)⟩
  exact mem_foldl_app (fun x : Option Affine => (x.map Affine.atoms).getD []) [] hx ha

/-- Every atom a range fact names lies below `n`. -/
structure SB (n : Nat) (s : Schema) : Prop where
  vars : ∀ v ∈ s.vars, v.atom < n ∧ (∀ a ∈ v.lo.atoms, a < n) ∧
    ∀ h, v.hi = some h → ∀ a ∈ h.atoms, a < n
  guards : LB n s.guards
  concls : ∀ c ∈ s.concls, (∀ a ∈ c.1.atoms, a < n) ∧ LB n c.2
  reads : ∀ r ∈ s.reads, r.atom < n ∧ ∀ a ∈ pathAtoms r.path, a < n
  family : ∀ a, s.family = some a → a < n
  cond : LB n s.cond

theorem SB.mono {n m : Nat} {s : Schema} (h : SB n s) (hm : n ≤ m) : SB m s where
  vars v hv := ⟨Nat.lt_of_lt_of_le (h.vars v hv).1 hm,
    fun a ha => Nat.lt_of_lt_of_le ((h.vars v hv).2.1 a ha) hm,
    fun e he a ha => Nat.lt_of_lt_of_le ((h.vars v hv).2.2 e he a ha) hm⟩
  guards := h.guards.mono hm
  concls c hc := ⟨fun a ha => Nat.lt_of_lt_of_le ((h.concls c hc).1 a ha) hm, (h.concls c hc).2.mono hm⟩
  reads r hr := ⟨Nat.lt_of_lt_of_le (h.reads r hr).1 hm,
    fun a ha => Nat.lt_of_lt_of_le ((h.reads r hr).2 a ha) hm⟩
  family a ha := Nat.lt_of_lt_of_le (h.family a ha) hm
  cond := h.cond.mono hm

theorem sb_of {n : Nat} {s : Schema} (h : ∀ a ∈ s.atoms, a < n) (hcond : LB n s.cond) :
    SB n s := by
  unfold Schema.atoms at h
  refine ⟨?_, ?_, ?_, ?_, ?_, hcond⟩
  · intro v hv
    have hV : ∀ a, a ∈ s.vars.foldl
        (fun acc v => acc ++ v.atom :: v.lo.atoms ++ (v.hi.map Affine.atoms).getD []) [] → a < n :=
      fun a ha => h a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ha))))
    have hm : ∀ (acc : List Atom) (y : BVar) (c : Atom), c ∈ acc →
        c ∈ acc ++ y.atom :: y.lo.atoms ++ (y.hi.map Affine.atoms).getD [] :=
      fun acc y c hc => List.mem_append_left _ (List.mem_append_left _ hc)
    refine ⟨hV _ (mem_foldl_of (fun acc => ?_) hm _ _ hv),
      fun a ha => hV a (mem_foldl_of (fun acc => ?_) hm _ _ hv),
      fun e he a ha => hV a (mem_foldl_of (fun acc => ?_) hm _ _ hv)⟩
    · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    · apply List.mem_append_right
      rw [he]
      exact ha
  · intro l hl a ha
    exact h a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (mem_foldl_app (fun l : Lit => l.atoms) [] hl ha)))))
  · intro c hc
    have hC : ∀ a, a ∈ s.concls.foldl
        (fun acc c => acc ++ c.1.atoms ++ c.2.foldl (fun a l => a ++ l.atoms) []) [] → a < n :=
      fun a ha => h a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha)))
    have hm : ∀ (acc : List Atom) (y : Lit × List Lit) (b : Atom), b ∈ acc →
        b ∈ acc ++ y.1.atoms ++ y.2.foldl (fun a l => a ++ l.atoms) [] :=
      fun acc y b hb => List.mem_append_left _ (List.mem_append_left _ hb)
    refine ⟨fun a ha => hC a (mem_foldl_of (fun acc => ?_) hm _ _ hc),
      fun l hl a ha => hC a (mem_foldl_of (fun acc => ?_) hm _ _ hc)⟩
    · exact List.mem_append_left _ (List.mem_append_right _ ha)
    · exact List.mem_append_right _ (mem_foldl_app (fun l : Lit => l.atoms) [] hl ha)
  · intro r hr
    have hR : ∀ a ∈ r.atoms, a < n := fun a ha =>
      h a (List.mem_append_left _ (List.mem_append_right _
        (mem_foldl_app (fun r : Read => r.atoms) [] hr ha)))
    exact ⟨hR r.atom List.mem_cons_self, fun a ha => hR a (List.mem_cons_of_mem _ ha)⟩
  · intro a ha
    apply h a
    apply List.mem_append_right
    rw [ha]
    exact List.mem_singleton_self a

theorem schemas_sb {p : Problem} (hW : p.WellFormed) {s : Schema} (hs : s ∈ p.schemas) :
    SB p.next s := by
  refine sb_of ?_ (schema_cond_lt hW (List.mem_append_left _ hs))
  intro a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_right
  exact mem_foldl_app (fun s : Schema => s.atoms) [] hs ha

theorem goal_clause_sb {p : Problem} (hW : p.WellFormed) {s : Schema} (hg : p.goal = .clause s) :
    SB p.next s := by
  have hs : s ∈ p.allSchemas := by
    unfold Problem.allSchemas
    rw [hg]
    exact List.mem_append_right _ (List.mem_singleton_self s)
  refine sb_of ?_ (schema_cond_lt hW hs)
  intro a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_right
  rw [hg]
  exact ha

theorem goal_rel_lt {p : Problem} (hW : p.WellFormed) {l : Lit} (hg : p.goal = .rel l) :
    ∀ a ∈ l.atoms, a < p.next := by
  intro a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_right
  rw [hg]
  exact ha

/-! ## The atoms of literals -/

theorem neg_atoms {P : Atom → Prop} (l : Lit) : (∀ a ∈ l.atoms, P a) → ∀ a ∈ l.neg.atoms, P a := by
  induction l with
  | le e => exact fun h => ap_sub (p := 1) (q := e) ap_one h
  | eq e => exact fun h => h
  | ne e => exact fun h => h
  | excl e s => exact fun h => h
  | inSet e s => exact fun h => h
  | dom q c b => exact fun h => h
  | same v q v' q' b => exact fun h => h
  | band l1 l2 ih1 ih2 =>
    intro h x hx
    change x ∈ l1.neg.atoms ++ l2.neg.atoms at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih1 (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · exact ih2 (fun y hy => h y (List.mem_append_right _ hy)) x hx
  | bor l1 l2 ih1 ih2 =>
    intro h x hx
    change x ∈ l1.neg.atoms ++ l2.neg.atoms at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih1 (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · exact ih2 (fun y hy => h y (List.mem_append_right _ hy)) x hx
  | bxor l1 l2 ih1 _ =>
    intro h x hx
    change x ∈ l1.neg.atoms ++ l2.atoms at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih1 (fun y hy => h y (List.mem_append_left _ hy)) x hx
    · exact h x (List.mem_append_right _ hx)
  | bnot l1 _ =>
    intro h x hx
    exact h x hx

theorem clos_single {P : Atom → Prop} {l m : Lit} (pol : Bool) (h : ∀ a ∈ l.atoms, P a)
    (hm : m ∈ [if pol then l else l.neg]) : ∀ a ∈ m.atoms, P a := by
  rw [List.mem_singleton] at hm
  subst hm
  cases pol
  · exact neg_atoms l h
  · exact h

/-- Every literal a literal's ways can add names only its atoms. -/
theorem clos_atoms {P : Atom → Prop} (l : Lit) :
    ∀ (pol : Bool), (∀ a ∈ l.atoms, P a) → ∀ m ∈ Lit.clos pol l, ∀ a ∈ m.atoms, P a := by
  induction l with
  | le e => exact fun pol h m hm => clos_single pol h hm
  | eq e => exact fun pol h m hm => clos_single pol h hm
  | ne e => exact fun pol h m hm => clos_single pol h hm
  | dom q c b => exact fun pol h m hm => clos_single pol h hm
  | same v q v' q' b => exact fun pol h m hm => clos_single pol h hm
  | excl e s =>
    intro pol h m hm
    cases pol
    · change m ∈ Lit.inSet e s :: s.map (fun c => Lit.eq (e - Affine.ofConst c)) at hm
      rcases List.mem_cons.mp hm with hm | hm
      · subst hm
        exact h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
        exact ap_sub h (ap_ofConst c)
    · change m ∈ [Lit.excl e s] at hm
      rw [List.mem_singleton] at hm
      subst hm
      exact h
  | inSet e s =>
    intro pol h m hm
    cases pol
    · change m ∈ [Lit.excl e s] at hm
      rw [List.mem_singleton] at hm
      subst hm
      exact h
    · change m ∈ Lit.inSet e s :: s.map (fun c => Lit.eq (e - Affine.ofConst c)) at hm
      rcases List.mem_cons.mp hm with hm | hm
      · subst hm
        exact h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
        exact ap_sub h (ap_ofConst c)
  | band l1 l2 ih1 ih2 =>
    intro pol h m hm
    have h1 : ∀ a ∈ l1.atoms, P a := fun a ha => h a (List.mem_append_left _ ha)
    have h2 : ∀ a ∈ l2.atoms, P a := fun a ha => h a (List.mem_append_right _ ha)
    change m ∈ (if pol then Lit.band l1 l2 else Lit.bor l1.neg l2.neg) ::
      (Lit.clos pol l1 ++ Lit.clos pol l2) at hm
    rcases List.mem_cons.mp hm with hm | hm
    · subst hm
      cases pol
      · intro a ha
        change a ∈ l1.neg.atoms ++ l2.neg.atoms at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact neg_atoms l1 h1 a ha
        · exact neg_atoms l2 h2 a ha
      · exact h
    · rcases List.mem_append.mp hm with hm | hm
      · exact ih1 pol h1 m hm
      · exact ih2 pol h2 m hm
  | bor l1 l2 ih1 ih2 =>
    intro pol h m hm
    have h1 : ∀ a ∈ l1.atoms, P a := fun a ha => h a (List.mem_append_left _ ha)
    have h2 : ∀ a ∈ l2.atoms, P a := fun a ha => h a (List.mem_append_right _ ha)
    change m ∈ (if pol then Lit.bor l1 l2 else Lit.band l1.neg l2.neg) ::
      (Lit.clos pol l1 ++ Lit.clos pol l2) at hm
    rcases List.mem_cons.mp hm with hm | hm
    · subst hm
      cases pol
      · intro a ha
        change a ∈ l1.neg.atoms ++ l2.neg.atoms at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact neg_atoms l1 h1 a ha
        · exact neg_atoms l2 h2 a ha
      · exact h
    · rcases List.mem_append.mp hm with hm | hm
      · exact ih1 pol h1 m hm
      · exact ih2 pol h2 m hm
  | bxor l1 l2 ih1 ih2 =>
    intro pol h m hm
    have h1 : ∀ a ∈ l1.atoms, P a := fun a ha => h a (List.mem_append_left _ ha)
    have h2 : ∀ a ∈ l2.atoms, P a := fun a ha => h a (List.mem_append_right _ ha)
    change m ∈ (if pol then Lit.bxor l1 l2 else Lit.bxor l1.neg l2) ::
      (Lit.clos true l1 ++ Lit.clos false l1 ++ Lit.clos true l2 ++ Lit.clos false l2) at hm
    rcases List.mem_cons.mp hm with hm | hm
    · subst hm
      cases pol
      · intro a ha
        change a ∈ l1.neg.atoms ++ l2.atoms at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact neg_atoms l1 h1 a ha
        · exact h2 a ha
      · exact h
    · rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact ih1 true h1 m hm
          · exact ih1 false h1 m hm
        · exact ih2 true h2 m hm
      · exact ih2 false h2 m hm
  | bnot l1 ih1 =>
    intro pol h m hm
    change m ∈ (if pol then Lit.bnot l1 else l1) :: Lit.clos (!pol) l1 at hm
    rcases List.mem_cons.mp hm with hm | hm
    · subst hm
      cases pol
      · exact h
      · exact h
    · exact ih1 (!pol) h m hm

theorem mapSub_atoms {P Q : Atom → Prop} {f : Affine → Affine}
    (hf : ∀ e, (∀ a ∈ e.atoms, Q a) → ∀ a ∈ (f e).atoms, P a) {path : List Step}
    (h : ∀ a ∈ pathAtoms path, Q a) : ∀ a ∈ pathAtoms (path.map (Step.mapSub f)), P a := by
  intro a ha
  rw [pathAtoms_eq] at ha
  obtain ⟨s', hs', has⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  cases s with
  | sel l => simp [Step.mapSub, stepAtoms] at has
  | sub e => exact hf e (fun x hx => h x (sub_mem_pathAtoms hs hx)) a has

/-- A literal with its expressions mapped names only the atoms the images of
its expressions name. -/
theorem map_atoms {P Q : Atom → Prop} {f : Affine → Affine}
    (hf : ∀ e, (∀ a ∈ e.atoms, Q a) → ∀ a ∈ (f e).atoms, P a) (l : Lit) :
    (∀ a ∈ l.atoms, Q a) → ∀ a ∈ (l.map f).atoms, P a := by
  induction l with
  | le e => exact hf e
  | eq e => exact hf e
  | ne e => exact hf e
  | excl e s => exact hf e
  | inSet e s => exact hf e
  | dom q c b =>
    intro h a ha
    change a ∈ (c.map f).flatMap Affine.atoms at ha
    obtain ⟨e', he', hae⟩ := List.mem_flatMap.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact hf e (fun x hx => h x (List.mem_flatMap.mpr ⟨e, he, hx⟩)) a hae
  | same v q v' q' b =>
    intro h a ha
    change a ∈ pathAtoms (q.map (Step.mapSub f)) ++ pathAtoms (q'.map (Step.mapSub f)) at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact mapSub_atoms hf (fun x hx => h x (List.mem_append_left _ hx)) a ha
    · exact mapSub_atoms hf (fun x hx => h x (List.mem_append_right _ hx)) a ha
  | band l1 l2 ih1 ih2 =>
    intro h a ha
    change a ∈ (l1.map f).atoms ++ (l2.map f).atoms at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih1 (fun x hx => h x (List.mem_append_left _ hx)) a ha
    · exact ih2 (fun x hx => h x (List.mem_append_right _ hx)) a ha
  | bor l1 l2 ih1 ih2 =>
    intro h a ha
    change a ∈ (l1.map f).atoms ++ (l2.map f).atoms at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih1 (fun x hx => h x (List.mem_append_left _ hx)) a ha
    · exact ih2 (fun x hx => h x (List.mem_append_right _ hx)) a ha
  | bxor l1 l2 ih1 ih2 =>
    intro h a ha
    change a ∈ (l1.map f).atoms ++ (l2.map f).atoms at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih1 (fun x hx => h x (List.mem_append_left _ hx)) a ha
    · exact ih2 (fun x hx => h x (List.mem_append_right _ hx)) a ha
  | bnot l1 ih1 =>
    intro h a ha
    exact ih1 h a ha

/-! ## Substitutions -/

theorem substGet_atoms {P : Atom → Prop} {σ : List (Atom × Affine)}
    (hσ : ∀ t ∈ σ, ∀ a ∈ t.2.atoms, P a) {x : Atom} (hx : P x) :
    ∀ a ∈ (substGet σ x).atoms, P a := by
  unfold substGet
  cases hf : σ.find? (fun t => t.1 == x) with
  | none => exact ap_var hx
  | some t => exact hσ t (List.mem_of_find?_eq_some hf)

theorem bind_substGet_atoms {P : Atom → Prop} {σ : List (Atom × Affine)}
    (hσ : ∀ t ∈ σ, ∀ a ∈ t.2.atoms, P a) {e : Affine} (he : ∀ a ∈ e.atoms, P a) :
    ∀ a ∈ (e.bind (substGet σ)).atoms, P a :=
  ap_bind (fun b hb => substGet_atoms hσ (he b hb))

theorem subst_atoms {P : Atom → Prop} {σ : List (Atom × Affine)}
    (hσ : ∀ t ∈ σ, ∀ a ∈ t.2.atoms, P a) {l : Lit} (hl : ∀ a ∈ l.atoms, P a) :
    ∀ a ∈ (l.subst σ).atoms, P a :=
  map_atoms (Q := P) (fun _ he => bind_substGet_atoms hσ he) l hl

theorem step_subst_eq (σ : List (Atom × Affine)) (s : Step) :
    Step.subst σ s = s.mapSub (Affine.bind (substGet σ)) := by
  cases s <;> rfl

theorem path_subst_eq (σ : List (Atom × Affine)) (path : List Step) :
    path.map (Step.subst σ) = path.map (Step.mapSub (Affine.bind (substGet σ))) :=
  List.map_congr_left (fun s _ => step_subst_eq σ s)

theorem path_subst_atoms {P : Atom → Prop} {σ : List (Atom × Affine)}
    (hσ : ∀ t ∈ σ, ∀ a ∈ t.2.atoms, P a) {path : List Step} (h : ∀ a ∈ pathAtoms path, P a) :
    ∀ a ∈ pathAtoms (path.map (Step.subst σ)), P a := by
  rw [path_subst_eq]
  exact mapSub_atoms (Q := P) (fun _ he => bind_substGet_atoms hσ he) h

theorem path_subst_val (σ : List (Atom × Affine)) (v : Atom → Int) (path : List Step) :
    (path.map (Step.subst σ)).map (Step.val v) =
      path.map (Step.val (fun a => (substGet σ a).eval v)) := by
  rw [path_subst_eq, List.map_map]
  exact List.map_congr_left (fun s _ => Step.val_mapSub (fun e => Affine.eval_bind v (substGet σ) e) s)

theorem substGet_cons_self (k : Atom) (e : Affine) (σ : List (Atom × Affine)) :
    substGet ((k, e) :: σ) k = e := by
  unfold substGet
  rw [List.find?_cons_of_pos (p := fun t : Atom × Affine => t.1 == k) (a := (k, e)) (l := σ)
    (by simp)]

theorem substGet_cons_ne {k a : Atom} (h : k ≠ a) (e : Affine) (σ : List (Atom × Affine)) :
    substGet ((k, e) :: σ) a = substGet σ a := by
  unfold substGet
  rw [List.find?_cons_of_neg (p := fun t : Atom × Affine => t.1 == a) (a := (k, e)) (l := σ)
    (by simp [h])]

theorem substGet_append {a : Atom} :
    ∀ (R σ : List (Atom × Affine)), (∀ t ∈ R, t.1 ≠ a) → substGet (R ++ σ) a = substGet σ a
  | [], _, _ => rfl
  | (k, e) :: R, σ, h => by
    rw [List.cons_append, substGet_cons_ne (h (k, e) List.mem_cons_self)]
    exact substGet_append R σ (fun t ht => h t (List.mem_cons_of_mem _ ht))

/-! ## Truth carried between valuations -/

theorem holds_agree {n : Nat} {J J' : Interp} (hA : Agree n J J') {l : Lit}
    (hl : ∀ a ∈ l.atoms, a < n) : l.holds J' ↔ l.holds J :=
  holds_congr hA.dom hA.mem l (fun a ha => hA.val a (hl a ha))

theorem all_agree {n : Nat} {J J' : Interp} (hA : Agree n J J') {ls : List Lit} (hb : LB n ls)
    (h : ∀ l ∈ ls, l.holds J) : ∀ l ∈ ls, l.holds J' :=
  fun l hl => (holds_agree hA (hb l hl)).mpr (h l hl)

theorem eval_agree {n : Nat} {J J' : Interp} (hA : Agree n J J') {e : Affine}
    (he : ∀ a ∈ e.atoms, a < n) : e.eval J'.val = e.eval J.val :=
  eval_congr (fun a ha => hA.val a (he a ha))

theorem path_agree {n : Nat} {J J' : Interp} (hA : Agree n J J') {path : List Step}
    (hp : ∀ a ∈ pathAtoms path, a < n) : path.map (Step.val J'.val) = path.map (Step.val J.val) :=
  path_congr (fun a ha => hA.val a (hp a ha))

/-- A literal with a substitution made in it holds where the literal holds at
the values the replacements take. -/
theorem subst_holds_iff {n : Nat} {σ : List (Atom × Affine)} {J K : Interp} (hd : J.dom = K.dom)
    (hm : J.mem = K.mem) {l : Lit} (hl : ∀ a ∈ l.atoms, a < n)
    (hv : ∀ a, a < n → (substGet σ a).eval J.val = K.val a) : (l.subst σ).holds J ↔ l.holds K := by
  rw [Lit.holds_subst]
  exact holds_congr (J' := { J with val := fun a => (substGet σ a).eval J.val }) hd hm l
    (fun a ha => hv a (hl a ha))

theorem holds_bandAll {J : Interp} : ∀ (ls : List Lit), (∀ l ∈ ls, l.holds J) → (bandAll ls).holds J
  | [], _ => by
    show (0 : Affine).eval J.val ≤ 0
    rw [Affine.zero_def, Affine.eval_ofConst]
    omega
  | [l], h => h l List.mem_cons_self
  | l :: m :: rest, h => by
    show l.holds J ∧ (bandAll (m :: rest)).holds J
    exact ⟨h l List.mem_cons_self, holds_bandAll (m :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem holds_borAll {J : Interp} : ∀ (ls : List Lit), (∃ l ∈ ls, l.holds J) → (borAll ls).holds J
  | [], ⟨_, hl, _⟩ => by simp at hl
  | [l], ⟨x, hx, hh⟩ => by
    rw [List.mem_singleton] at hx
    subst hx
    exact hh
  | l :: m :: rest, ⟨x, hx, hh⟩ => by
    show l.holds J ∨ (borAll (m :: rest)).holds J
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx
      exact Or.inl hh
    · exact Or.inr (holds_borAll (m :: rest) ⟨x, hx, hh⟩)

/-! ## Folds -/

/-- A fold over the indices below `n`, by the index it has reached. -/
theorem range_foldl {β : Type} (F : β → Nat → β) (Q : Nat → β → Prop) (b0 : β) (h0 : Q 0 b0)
    (hs : ∀ n b, Q n b → Q (n + 1) (F b n)) : ∀ n, Q n ((List.range n).foldl F b0)
  | 0 => by
    rw [List.range_zero, List.foldl_nil]
    exact h0
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hs n _ (range_foldl F Q b0 h0 hs n)

theorem foldl_keep {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ acc x, P acc → P (f acc x)) :
    ∀ (l : List α) (acc : β), P acc → P (l.foldl f acc)
  | [], _, h => h
  | x :: l, acc, h => foldl_keep P f hf l (f acc x) (hf acc x h)

theorem below_val {α : Type} {f : α → Nat} {a b : α} {x : {x : α // f x < f b}}
    (h : below f a b = some x) : x.1 = a := by
  unfold below at h
  by_cases hf : f a < f b
  · rw [dite_eq_left hf] at h
    cases h
    rfl
  · rw [dite_eq_right hf] at h
    cases h

/-! ## The invariant of steps 1 and 2 -/

/-- The completed problem so far is fresh and true at `J`, its next atom is at
or above the problem's, and `J` agrees with `I` on the problem's atoms. -/
structure Inv (p : Problem) (I : Interp) (st : St) (J : Interp) : Prop where
  good : Good st J
  le : p.next ≤ st.next
  agree : Agree p.next I J

theorem Inv.ext {p : Problem} {I : Interp} {st st' : St} {J J' : Interp} (h : Inv p I st J)
    (hE : Ext st J st' J') : Inv p I st' J' :=
  ⟨hE.good, Nat.le_trans h.le hE.le, h.agree.trans (hE.agree.mono h.le)⟩

theorem Ext.same {st st' : St} {J : Interp} (hg : Good st' J) (hn : st'.next = st.next) :
    Ext st J st' J :=
  ⟨hg, Agree.refl _ _, Nat.le_of_eq hn.symm⟩

theorem Good.addChoiceSeen {st : St} {J : Interp} (h : Good st J) (c : Choice) (s : List Atom)
    (hb : ∀ cs ∈ c.cases, LB st.next cs) (hh : ∃ cs ∈ c.cases, ∀ l ∈ cs, l.holds J) :
    Good { st with seen := s, choices := st.choices ++ [c] } J :=
  Good.seen (Good.addChoice h c hb hh) s

/-- Adding instances whose atoms lie below the next atom and that hold keeps
the state fresh and true. -/
theorem Good.addInsts {st : St} {J : Interp} (h : Good st J) (new : List Impl)
    (formed : List (Nat × List Affine)) (below : List (Nat × Impl × List Step))
    (hb : ∀ i ∈ new, LB st.next (i.cond ++ i.prem) ∧ ∀ a ∈ i.concl.atoms, a < st.next)
    (hh : ∀ i ∈ new, (∀ q ∈ i.cond ++ i.prem, q.holds J) → i.concl.holds J) :
    Good { st with insts := st.insts ++ new, formed := formed, below := below } J := by
  obtain ⟨⟨br, bl, bi, bd, bc⟩, ⟨hr, hl, hi, hd, hc⟩⟩ := h
  refine ⟨⟨br, bl, ?_, bd, bc⟩, ⟨hr, hl, ?_, hd, hc⟩⟩
  · intro i hi'
    rcases List.mem_append.mp hi' with hi' | hi'
    · exact bi i (List.mem_append_left _ hi')
    · rcases List.mem_append.mp hi' with hi' | hi'
      · exact bi i (List.mem_append_right _ hi')
      · exact hb i hi'
  · intro i hi' hp
    rcases List.mem_append.mp hi' with hi' | hi'
    · exact hi i (List.mem_append_left _ hi') hp
    · rcases List.mem_append.mp hi' with hi' | hi'
      · exact hi i (List.mem_append_right _ hi') hp
      · exact hh i hi' hp

/-! ## The problem's versions and joins at an extended valuation -/

/-- What a written version's definition says of its content, at a valuation
that agrees with `I` on the problem's atoms. -/
theorem ver_write {p : Problem} {I J : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hA : Agree p.next I J) {n old : Nat} {place : List Step} {w : WVal}
    (hd : (n, VerDef.write old place w) ∈ p.vers) (q : List PathVal) :
    (isPrefix (place.map (Step.val J.val)) q = false →
        isPrefix q (place.map (Step.val J.val)) = false → J.mem n q = J.mem old q) ∧
      (∀ a, w = .atom a → q = place.map (Step.val J.val) → J.mem n q = J.val a) ∧
      (∀ ver path rest, w = .read ver path → q = place.map (Step.val J.val) ++ rest →
        J.mem n q = J.mem ver (path.map (Step.val J.val) ++ rest)) := by
  obtain ⟨h1, h2, h3⟩ := hM.vers _ hd q
  have hpl : place.map (Step.val J.val) = place.map (Step.val I.val) :=
    path_agree hA (fun a ha => vers_lt hW hd a (List.mem_append_left _ ha))
  rw [hpl, hA.mem]
  refine ⟨h1, ?_, ?_⟩
  · intro a hw hq
    subst hw
    rw [h2 a rfl hq]
    exact (hA.val a (vers_lt hW hd a (List.mem_append_right _ (List.mem_singleton_self a)))).symm
  · intro ver path rest hw hq
    subst hw
    rw [h3 ver path rest rfl hq]
    rw [path_agree hA (fun a ha => vers_lt hW hd a (List.mem_append_right _ ha))]

/-- The case a join took, at a valuation that agrees with `I` on the
problem's atoms. -/
theorem join_holds {p : Problem} {I J : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hA : Agree p.next I J) {jn : Join} (hj : jn ∈ p.joins) :
    ∃ i : Nat, i < jn.cases.length ∧ J.val jn.sel = (i : Int) ∧
      (∀ l ∈ jn.cases.getD i [], l.holds J) ∧
      ∀ v ∈ jn.values, ∀ x, v.2[i]? = some (some x) → J.val v.1 = x.eval J.val := by
  obtain ⟨i, hi, hs, hc, hv⟩ := hM.joins jn hj
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · rw [hA.val _ (join_sel_lt hW hj)]
    exact hs
  · intro l hl
    obtain ⟨c, hc', hlc⟩ := mem_getD_nil hl
    exact (holds_agree hA (join_cases_lt hW hj hc' l hlc)).mpr (hc l hl)
  · intro v hv' x hx
    have hb := join_values_lt hW hj hv'
    rw [hA.val _ hb.1, eval_agree hA (hb.2 x (mem_of_getElem? _ _ _ hx))]
    exact hv v hv' x hx

/-- A joined version's content is that of the version the taken case
passes. -/
theorem ver_joined {p : Problem} {I J : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hA : Agree p.next I J) {n j : Nat} {vers : List (Option Nat)}
    (hd : (n, VerDef.joined j vers) ∈ p.vers) {jn : Join} (hj : jn ∈ p.joins) (hid : jn.id = j)
    {i v' : Nat} (hs : J.val jn.sel = (i : Int)) (hv : vers[i]? = some (some v'))
    (q : List PathVal) : J.mem n q = J.mem v' q := by
  rw [hA.mem]
  exact hM.vers _ hd jn hj hid i v' (by rw [← hA.val _ (join_sel_lt hW hj)]; exact hs) hv q

theorem shape_val (v : Atom → Int) (path : List Step) :
    (path.map (Step.val v)).map PathVal.shape = path.map Step.shape := by
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  cases s <;> rfl

/-- Whether a subscript lies in a range is read from the range's atoms. -/
theorem within_congr {v w : Atom → Int} {b : SubscriptRange}
    (h : ∀ a ∈ b.lo.atoms ++ (b.hi.map Affine.atoms).getD [], v a = w a) (q : List PathVal) :
    b.within v q = b.within w q := by
  obtain ⟨n, lo, hi⟩ := b
  have hlo : lo.eval v = lo.eval w := eval_congr fun a ha => h a (List.mem_append_left _ ha)
  unfold SubscriptRange.within
  dsimp only
  rw [hlo]
  cases hi with
  | none => rfl
  | some e =>
    have he : e.eval v = e.eval w := eval_congr fun a ha => h a (List.mem_append_right _ ha)
    simp only [Option.all_some, he]

/-- What a path's subscript in a range satisfies is true. -/
theorem lits_hold {J : Interp} {b : SubscriptRange} {path : List Step}
    (h : b.within J.val (path.map (Step.val J.val)) = true) : ∀ l ∈ b.lits path, l.holds J := by
  intro l hl
  unfold SubscriptRange.within at h
  unfold SubscriptRange.lits at hl
  rw [List.getElem?_map] at h
  cases hs : path[b.position]? with
  | none =>
    rw [hs] at hl
    try dsimp only at hl
    cases hl
  | some s =>
    rw [hs] at hl h
    try dsimp only at hl
    cases s with
    | sel k => cases (show l ∈ ([] : List Lit) from hl)
    | sub e =>
      have h' : (decide (b.lo.eval J.val ≤ e.eval J.val) &&
        b.hi.all fun u => decide (e.eval J.val < u.eval J.val)) = true := h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h'
      have h3 := of_decide_eq_true h1
      rcases List.mem_cons.mp (show l ∈ Lit.le (b.lo - e) ::
          (b.hi.map fun u => Lit.le (e - u + 1)).toList from hl) with hl | hl
      · subst hl
        show (b.lo - e).eval J.val ≤ 0
        rw [Affine.sub_def, Affine.eval_sub]
        omega
      · cases hh : b.hi with
        | none =>
          rw [hh] at hl
          cases (show l ∈ ([] : List Lit) from hl)
        | some u =>
          rw [hh] at hl h2
          have h4 : e.eval J.val < u.eval J.val := of_decide_eq_true h2
          have hl' : l = Lit.le (e - u + 1) := List.mem_singleton.1 hl
          subst hl'
          show (e - u + 1).eval J.val ≤ 0
          simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add, Affine.eval_sub,
            Affine.eval_ofConst]
          omega

/-- The atoms of what a path's subscript in a range satisfies are the range's
and the path's. -/
theorem lits_atoms {P : Atom → Prop} {b : SubscriptRange} {path : List Step} (hp : ∀ a ∈ pathAtoms path, P a)
    (hb : ∀ a ∈ b.lo.atoms ++ (b.hi.map Affine.atoms).getD [], P a) :
    ∀ l ∈ b.lits path, ∀ a ∈ l.atoms, P a := by
  intro l hl
  unfold SubscriptRange.lits at hl
  cases hs : path[b.position]? with
  | none =>
    rw [hs] at hl
    try dsimp only at hl
    cases hl
  | some s =>
    rw [hs] at hl
    try dsimp only at hl
    cases s with
    | sel k => cases (show l ∈ ([] : List Lit) from hl)
    | sub e =>
      have he : ∀ a ∈ e.atoms, P a := fun a ha => hp a (sub_mem_pathAtoms (mem_of_getElem? _ _ _ hs) ha)
      rcases List.mem_cons.mp (show l ∈ Lit.le (b.lo - e) ::
          (b.hi.map fun u => Lit.le (e - u + 1)).toList from hl) with hl | hl
      · subst hl
        exact ap_sub (fun a ha => hb a (List.mem_append_left _ ha)) he
      · cases hh : b.hi with
        | none =>
          rw [hh] at hl
          cases (show l ∈ ([] : List Lit) from hl)
        | some u =>
          rw [hh] at hl hb
          have hl' : l = Lit.le (e - u + 1) := List.mem_singleton.1 hl
          subst hl'
          exact ap_addA (ap_sub he fun a ha => hb a (List.mem_append_right _ ha)) (ap_ofConst 1)

/-- The bounds of a kept version's changed places are atoms of the problem. -/
theorem range_lt {p : Problem} (hW : p.WellFormed) {n old : Nat} {changed : List ChangedShape}
    {put : Option PutValue} (hd : (n, VerDef.kept old changed put) ∈ p.vers) {c : ChangedShape} (hc : c ∈ changed) {b : SubscriptRange}
    (hb : b ∈ c.ranges) : ∀ a ∈ b.lo.atoms ++ (b.hi.map Affine.atoms).getD [], a < p.next :=
  fun a ha => vers_lt hW hd a (List.mem_append_left _
    (List.mem_flatMap.2 ⟨c, hc, List.mem_flatMap.2 ⟨b, hb, ha⟩⟩))

/-- So are those of the path of the value put there. -/
theorem put_lt {p : Problem} (hW : p.WellFormed) {n old : Nat} {changed : List ChangedShape} {w : PutValue}
    (hd : (n, VerDef.kept old changed (some w)) ∈ p.vers) : ∀ a ∈ pathAtoms w.path, a < p.next :=
  fun a ha => vers_lt hW hd a (List.mem_append_right _ ha)

/-- A kept version's content along a path, and along each into the same place,
is that of the version it is kept from, or the path leads to or below a changed
place and the content is that of the value put there. -/
theorem ver_kept {p : Problem} {I J : Interp} (hW : p.WellFormed) (hM : Model p I) (hA : Agree p.next I J)
    {n old : Nat} {changed : List ChangedShape} {put : Option PutValue}
    (hd : (n, VerDef.kept old changed put) ∈ p.vers) (q : List PathVal) :
    (∀ r, Together put q r → J.mem n r = J.mem old r) ∨ ∃ c ∈ changed, c.touches J.val q = true ∧
      ∀ w, put = some w → ∀ r, Together put q r →
        J.mem n r = J.mem w.ver (w.path.map (Step.val J.val) ++ r.drop w.depth) := by
  rw [hA.mem]
  rcases hM.vers _ hd q with h | ⟨c, hc, ht, hput⟩
  · exact .inl h
  · refine .inr ⟨c, hc, ?_, fun w hw => ?_⟩
    · unfold ChangedShape.touches at ht ⊢
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
      refine Bool.and_eq_true_iff.2 ⟨h1, List.all_eq_true.2 fun b hb => ?_⟩
      rw [within_congr (fun a ha => hA.val a (range_lt hW hd hc hb a ha)) q]
      exact List.all_eq_true.1 h2 b hb
    · subst hw
      rw [path_agree hA (put_lt hW hd)]
      exact hput w rfl

/-! ## Step 2: opening a value -/

/-- Opening a computed truth value adds a definition one of whose two cases,
the one the value it states selects, holds. -/
theorem openTruth_inv {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    {st : St} {J : Interp} (h : Inv p I st J) {t : TruthDef} (ht : t ∈ p.truths)
    (seen : List Atom) :
    Inv p I { st with seen := seen, defs := st.defs ++ [t.opened] } J := by
  have hb := truths_lt hW ht
  have htag : t.tag < st.next := Nat.lt_of_lt_of_le hb.1 h.le
  have hst : ∀ a ∈ t.stated.atoms, a < st.next :=
    fun a ha => Nat.lt_of_lt_of_le (hb.2 a ha) h.le
  have hiff : t.stated.holds J ↔ t.stated.holds I := holds_agree h.agree hb.2
  have hval : J.val t.tag = I.val t.tag := h.agree.val _ hb.1
  have hnum : ∀ c : Int, J.val t.tag = c →
      (Lit.eq (Affine.var t.tag - Affine.ofConst c)).holds J := by
    intro n hn
    show (Affine.var t.tag - Affine.ofConst n).eval J.val = 0
    rw [eval_var_sub_const, hn]
    omega
  refine ⟨Good.seen (Good.addDef h.good t.opened ?_ ?_) seen, h.le, h.agree⟩
  · intro cs hcs l hl a ha
    have hv : ∀ n : Int, ∀ b ∈ (Affine.var t.tag - Affine.ofConst n).atoms, b < st.next :=
      fun n b hb' => ap_sub (P := (· < st.next)) (ap_var htag) (ap_ofConst _) b hb'
    simp only [TruthDef.opened, List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact hv _ a ha
      · rw [List.mem_singleton] at hl
        subst hl
        exact hst a ha
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact hv _ a ha
      · rw [List.mem_singleton] at hl
        subst hl
        exact neg_atoms (P := (· < st.next)) t.stated hst a ha
  · rcases hM.truths t ht with ⟨hs, hn⟩ | ⟨hs, hn⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hnum _ (hval.trans hn)
      · rw [List.mem_singleton] at hl
        subst hl
        exact hiff.mpr hs
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hnum _ (hval.trans hn)
      · rw [List.mem_singleton] at hl
        subst hl
        exact (Lit.holds_neg J _).mpr (fun h' => hs (hiff.mp h'))

/-- Opening a joined value adds a choice one of whose cases, the taken one,
holds. -/
theorem openValue_inv {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    {st : St} {J : Interp} (h : Inv p I st J) {jn : Join} (hj : jn ∈ p.joins)
    {v : Atom × List (Option Affine)} (hv : v ∈ jn.values) (seen : List Atom) :
    Inv p I { st with seen := seen, choices := st.choices ++ [openValue jn v.1 v.2] } J := by
  have hlt : ∀ a, a < p.next → a < st.next := fun a ha => Nat.lt_of_lt_of_le ha h.le
  have hb := join_values_lt hW hj hv
  refine ⟨Good.addChoiceSeen h.good (openValue jn v.1 v.2) seen ?_ ?_, h.le, h.agree⟩
  · intro cs hcs l hl a ha
    simp only [openValue, openChoice] at hcs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcs
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_cons.mp hl with hl | hl
      · subst hl
        exact ap_sub (P := (· < st.next)) (ap_var (hlt _ (join_sel_lt hW hj))) (ap_ofConst _) a ha
      · obtain ⟨c, hc, hlc⟩ := mem_getD_nil hl
        exact hlt _ (join_cases_lt hW hj hc l hlc a ha)
    · cases hx : v.2.getD i none with
      | none =>
        rw [hx] at hl
        simp at hl
      | some x =>
        simp only [hx, List.mem_singleton] at hl
        subst hl
        exact ap_sub (P := (· < st.next)) (ap_var (hlt _ hb.1))
          (fun b hb' => hlt _ (hb.2 x (mem_of_getElem? _ _ _ (getD_none_some hx)) b hb')) a ha
  · obtain ⟨i, hi, hs, hc, hvals⟩ := join_holds hW hM h.agree hj
    simp only [openValue, openChoice]
    refine ⟨_, List.mem_map_of_mem (List.mem_range.mpr hi), ?_⟩
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_cons.mp hl with hl | hl
      · subst hl
        show (Affine.var jn.sel - Affine.ofConst (i : Int)).eval J.val = 0
        rw [eval_var_sub_const, hs]
        omega
      · exact hc l hl
    · cases hx : v.2.getD i none with
      | none =>
        rw [hx] at hl
        simp at hl
      | some x =>
        simp only [hx, List.mem_singleton] at hl
        subst hl
        show (Affine.var v.1 - x).eval J.val = 0
        rw [eval_var_sub, hvals v hv x (getD_none_some hx)]
        omega

/-! ## Step 2: opening a read -/

/-- The value a read at or below a written place takes holds where the
read's path meets the place at every position. -/
theorem atValue_ext {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    {st : St} {J : Interp} (h : Inv p I st J) {r : Read}
    (hr : r.atom < st.next ∧ ∀ a ∈ pathAtoms r.path, a < st.next)
    (hrv : J.val r.atom = J.mem r.ver (r.path.map (Step.val J.val)))
    {old : Nat} {place : List Step} {w : WVal} (hd : (r.ver, VerDef.write old place w) ∈ p.vers)
    {vl : List Lit} {st' : St} (hav : atValue st r place w = (vl, st')) :
    ∃ J', Ext st J st' J' ∧ LB st'.next vl ∧
      ((∀ s t, (s, t) ∈ r.path.zip place → Step.val J.val s = Step.val J.val t) →
        ∀ l ∈ vl, l.holds J') := by
  have hnil : ∃ J', Ext st J st J' ∧ LB st.next ([] : List Lit) ∧
      ((∀ s t, (s, t) ∈ r.path.zip place → Step.val J.val s = Step.val J.val t) →
        ∀ l ∈ ([] : List Lit), l.holds J') :=
    ⟨J, Ext.refl h.good, fun l hl => by simp at hl, fun _ l hl => by simp at hl⟩
  unfold atValue at hav
  split at hav
  · simp only [Prod.mk.injEq] at hav
    obtain ⟨rfl, rfl⟩ := hav
    exact hnil
  · next hlt =>
    have hle : place.length ≤ r.path.length := by omega
    cases w with
    | atom x =>
      try dsimp only at hav
      split at hav
      · next hemp =>
        simp only [Prod.mk.injEq] at hav
        obtain ⟨rfl, rfl⟩ := hav
        have hx : x < p.next := vers_lt hW hd x (List.mem_append_right _ (List.mem_singleton_self x))
        refine ⟨J, Ext.refl h.good, ?_, ?_⟩
        · intro l hl a ha
          rw [List.mem_singleton] at hl
          subst hl
          exact ap_sub (P := (· < st.next)) (ap_var hr.1) (ap_var (Nat.lt_of_lt_of_le hx h.le)) a ha
        · intro hall l hl
          rw [List.mem_singleton] at hl
          subst hl
          show (Affine.var r.atom - Affine.var x).eval J.val = 0
          have hsplit := path_split J.val r.path place hall hle
          have hrest : r.path.drop place.length = [] := List.isEmpty_iff.mp hemp
          rw [hrest, List.map_nil, List.append_nil] at hsplit
          have hxv := (ver_write hW hM h.agree hd (place.map (Step.val J.val))).2.1 x rfl rfl
          rw [eval_var_sub_var, hrv, hsplit, hxv]
          omega
      · simp only [Prod.mk.injEq] at hav
        obtain ⟨rfl, rfl⟩ := hav
        exact hnil
    | read v' p' =>
      try dsimp only at hav
      rcases hreg : st.register v' (p' ++ r.path.drop place.length) with ⟨b, st1⟩
      rw [hreg] at hav
      simp only [Prod.mk.injEq] at hav
      obtain ⟨rfl, rfl⟩ := hav
      have hp' : ∀ a ∈ pathAtoms p', a < st.next := fun a ha =>
        Nat.lt_of_lt_of_le (vers_lt hW hd a (List.mem_append_right _ ha)) h.le
      have hpath : ∀ a ∈ pathAtoms (p' ++ r.path.drop place.length), a < st.next := by
        intro a ha
        rw [pathAtoms_append] at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hp' a ha
        · exact pathAtoms_drop place.length hr.2 a ha
      obtain ⟨J1, hE, hb, hJ1⟩ := register_ext h.good hpath hreg
      refine ⟨J1, hE, ?_, ?_⟩
      · intro l hl a ha
        rw [List.mem_singleton] at hl
        subst hl
        exact ap_sub (P := (· < st1.next)) (ap_var (Nat.lt_of_lt_of_le hr.1 hE.le)) (ap_var hb) a ha
      · intro hall l hl
        rw [List.mem_singleton] at hl
        subst hl
        show (Affine.var r.atom - Affine.var b).eval J1.val = 0
        have hsplit := path_split J.val r.path place hall hle
        have h3 := (ver_write hW hM h.agree hd (place.map (Step.val J.val) ++
          (r.path.drop place.length).map (Step.val J.val))).2.2 v' p' _ rfl rfl
        rw [eval_var_sub_var, hJ1, hE.agree.val r.atom hr.1, hrv, hsplit, h3, hE.agree.mem,
          path_agree hE.agree hpath, List.map_append]
        omega
    | own =>
      try dsimp only at hav
      simp only [Prod.mk.injEq] at hav
      obtain ⟨rfl, rfl⟩ := hav
      exact hnil

/-- A subscript difference of a read and a written place is the difference of
the two subscripts at one position. -/
theorem diff_of_mem {g : Step × Step → Option Affine}
    (hg : ∀ s t d, g (s, t) = some d → ∃ e f, s = Step.sub e ∧ t = Step.sub f ∧ d = e - f)
    {path place : List Step} {d : Affine} (h : d ∈ (path.zip place).filterMap g) :
    ∃ e f, (Step.sub e, Step.sub f) ∈ path.zip place ∧ d = e - f := by
  obtain ⟨⟨s, t⟩, hst, hsd⟩ := List.mem_filterMap.mp h
  obtain ⟨e, f, rfl, rfl, rfl⟩ := hg s t d hsd
  exact ⟨e, f, hst, rfl⟩

/-- Where a read's path and a place do not meet at every position, they
differ at a subscript. -/
theorem exists_apart {path place : List Step} {v : Atom → Int}
    (hsame : ∀ s t, (s, t) ∈ path.zip place → ∀ v : Atom → Int,
      (∀ e f, s = Step.sub e → t = Step.sub f → e.eval v = f.eval v) → Step.val v s = Step.val v t)
    (hall : ¬ ∀ s t, (s, t) ∈ path.zip place → Step.val v s = Step.val v t) :
    ∃ e f, (Step.sub e, Step.sub f) ∈ path.zip place ∧ e.eval v ≠ f.eval v := by
  apply Classical.byContradiction
  intro hno
  apply hall
  intro s t hst
  apply hsame s t hst v
  intro e f hs ht
  subst hs
  subst ht
  apply Classical.byContradiction
  intro hef
  exact hno ⟨e, f, hst, hef⟩

/-- A join choice whose cases lie below the next atom and one of which holds
keeps the state fresh and true. -/
theorem choice_close {st : St} {J : Interp} {i0 n : Nat} (hi : i0 < n) (jn : Join) (a : Atom)
    (X : List (List Lit) × St)
    (h : ∃ J', Ext st J X.2 J' ∧ (∀ cs ∈ X.1, LB X.2.next cs) ∧
      (i0 < n → ∃ cs ∈ X.1, ∀ l ∈ cs, l.holds J')) :
    ∃ J', Ext st J { X.2 with choices := X.2.choices ++ [openChoice jn a X.1] } J' := by
  obtain ⟨J', hE, hb, hh⟩ := h
  exact ⟨J', hE.trans (Ext.same (Good.addChoice hE.good _ hb (hh hi)) rfl)⟩

/-- What the reads into one place equal holds at an extended valuation, where
each reads what the place held, and where each reads the value put there. -/
theorem openMates_ext {old : Nat} {w : PutValue} : ∀ (ms : List Read) {st : St} {J : Interp},
    (∀ a ∈ pathAtoms w.path, a < st.next) → Good st J →
    (∀ m ∈ ms, m.atom < st.next ∧ ∀ a ∈ pathAtoms m.path, a < st.next) →
    ∃ J', Ext st J (openMates old w ms st).2 J' ∧ LB (openMates old w ms st).2.next (openMates old w ms st).1.1 ∧
      LB (openMates old w ms st).2.next (openMates old w ms st).1.2 ∧
      ((∀ m ∈ ms, J.val m.atom = J.mem old (m.path.map (Step.val J.val))) →
        ∀ l ∈ (openMates old w ms st).1.1, l.holds J') ∧
      ((∀ m ∈ ms, J.val m.atom =
          J.mem w.ver (w.path.map (Step.val J.val) ++ (m.path.map (Step.val J.val)).drop w.depth)) →
        ∀ l ∈ (openMates old w ms st).1.2, l.holds J')
  | [], _, J, _, hG, _ =>
    ⟨J, Ext.refl hG, fun _ hl => (List.not_mem_nil hl).elim, fun _ hl => (List.not_mem_nil hl).elim,
      fun _ _ hl => (List.not_mem_nil hl).elim, fun _ _ hl => (List.not_mem_nil hl).elim⟩
  | m :: ms, st, J, hw, hG, hms => by
    rcases hreg : st.register old m.path with ⟨o, st1⟩
    rcases hreg2 : st1.register w.ver (w.path ++ m.path.drop w.depth) with ⟨b, st2⟩
    have hm := hms m List.mem_cons_self
    obtain ⟨J1, hE1, ho, hJo⟩ := register_ext hG hm.2 hreg
    have hpath : ∀ a ∈ pathAtoms (w.path ++ m.path.drop w.depth), a < st.next := by
      intro a ha
      rw [pathAtoms_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hw a ha
      · exact pathAtoms_drop w.depth hm.2 a ha
    obtain ⟨J2, hE2, hb, hJb⟩ := register_ext hE1.good
      (fun a ha => Nat.lt_of_lt_of_le (hpath a ha) hE1.le) hreg2
    have hE := hE1.trans hE2
    obtain ⟨J3, hE3, h1, h2, h3, h4⟩ := openMates_ext (old := old) (w := w) ms
      (fun a ha => Nat.lt_of_lt_of_le (hw a ha) hE.le) hE2.good
      fun m' hm' => ⟨Nat.lt_of_lt_of_le (hms m' (List.mem_cons_of_mem _ hm')).1 hE.le,
        fun a ha => Nat.lt_of_lt_of_le ((hms m' (List.mem_cons_of_mem _ hm')).2 a ha) hE.le⟩
    have he : openMates old w (m :: ms) st = ((.eq (Affine.var m.atom - Affine.var o) :: (openMates old w ms st2).1.1,
        .eq (Affine.var m.atom - Affine.var b) :: (openMates old w ms st2).1.2), (openMates old w ms st2).2) := by
      simp only [openMates, hreg, hreg2]
    have hf := hE.trans hE3
    have hbo : ∀ a ∈ (Lit.eq (Affine.var m.atom - Affine.var o)).atoms, a < st2.next :=
      ap_sub (P := (· < st2.next)) (ap_var (Nat.lt_of_lt_of_le hm.1 hE.le)) (ap_var (Nat.lt_of_lt_of_le ho hE2.le))
    have hbb : ∀ a ∈ (Lit.eq (Affine.var m.atom - Affine.var b)).atoms, a < st2.next :=
      ap_sub (P := (· < st2.next)) (ap_var (Nat.lt_of_lt_of_le hm.1 hE.le)) (ap_var hb)
    rw [he]
    refine ⟨J3, hf, ?_, ?_, fun hh l hl => ?_, fun hh l hl => ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact fun a ha => Nat.lt_of_lt_of_le (hbo a ha) hE3.le
      · exact h1 l hl
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact fun a ha => Nat.lt_of_lt_of_le (hbb a ha) hE3.le
      · exact h2 l hl
    · rcases List.mem_cons.mp hl with rfl | hl
      · refine (holds_agree hE3.agree hbo).mpr ?_
        show (Affine.var m.atom - Affine.var o).eval J2.val = 0
        rw [eval_var_sub_var, hE2.agree.val o ho, hJo, hE.agree.val m.atom hm.1, hh m List.mem_cons_self,
          hE1.agree.mem, path_agree hE1.agree hm.2]
        omega
      · refine h3 (fun m' hm' => ?_) l hl
        have hm2 := hms m' (List.mem_cons_of_mem _ hm')
        rw [hE.agree.val m'.atom hm2.1, hE.agree.mem, path_agree hE.agree hm2.2]
        exact hh m' (List.mem_cons_of_mem _ hm')
    · rcases List.mem_cons.mp hl with rfl | hl
      · refine (holds_agree hE3.agree hbb).mpr ?_
        show (Affine.var m.atom - Affine.var b).eval J2.val = 0
        rw [eval_var_sub_var, hJb, hE.agree.val m.atom hm.1, hh m List.mem_cons_self, hE.agree.mem,
          path_agree hE.agree hpath, List.map_append, List.map_drop]
        omega
      · refine h4 (fun m' hm' => ?_) l hl
        have hm2 := hms m' (List.mem_cons_of_mem _ hm')
        rw [hE.agree.val m'.atom hm2.1, hE.agree.mem, path_agree hE.agree hm2.2, path_agree hE.agree hw]
        exact hh m' (List.mem_cons_of_mem _ hm')

/-- Opening a read keeps the state fresh and true at an extended valuation:
a written version's case that the read's path and the place select holds,
and a joined version's choice holds in the join's taken case. -/
theorem openRead_ext {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    {st : St} {J : Interp} (h : Inv p I st J) (r : Read)
    (hr : r.atom < st.next ∧ ∀ a ∈ pathAtoms r.path, a < st.next)
    (hrv : J.val r.atom = J.mem r.ver (r.path.map (Step.val J.val))) :
    ∃ J', Ext st J (openRead p st r) J' := by
  unfold openRead
  cases hf : p.vers.find? (fun d => d.1 == r.ver) with
  | none => exact ⟨J, Ext.refl h.good⟩
  | some d =>
    obtain ⟨n, vd⟩ := d
    have hn : n = r.ver := by simpa using List.find?_some hf
    have hd : (n, vd) ∈ p.vers := List.mem_of_find?_eq_some hf
    subst hn
    cases vd with
    | write old place w =>
      try dsimp only
      split
      · next hc =>
        rcases hreg : st.register old r.path with ⟨o, st1⟩
        try dsimp only
        obtain ⟨J1, hE1, ho, hJo⟩ := register_ext h.good hr.2 hreg
        have hcon : isPrefix (r.path.map (Step.val J.val)) (place.map (Step.val J.val)) = false ∧
            isPrefix (place.map (Step.val J.val)) (r.path.map (Step.val J.val)) = false := by
          obtain ⟨⟨s, t⟩, hst, hft⟩ := List.any_eq_true.mp hc
          have hne : Step.val J.val s ≠ Step.val J.val t := by
            cases s <;> cases t <;> simp [Step.val] at hft ⊢ <;> exact hft
          exact not_prefix_of_zip _ _ _ _ (mem_zip_map (f := Step.val J.val) hst) hne
        have hold := (ver_write hW hM h.agree hd (r.path.map (Step.val J.val))).1 hcon.2 hcon.1
        refine ⟨J1, hE1.trans (Ext.same (Good.addDef hE1.good _ ?_ ?_) rfl)⟩
        · intro cs hcs l hl a ha
          rw [List.mem_singleton] at hcs
          subst hcs
          rw [List.mem_singleton] at hl
          subst hl
          exact ap_sub (P := (· < st1.next)) (ap_var (Nat.lt_of_lt_of_le hr.1 hE1.le)) (ap_var ho) a ha
        · refine ⟨_, List.mem_singleton_self _, ?_⟩
          intro l hl
          rw [List.mem_singleton] at hl
          subst hl
          show (Affine.var r.atom - Affine.var o).eval J1.val = 0
          rw [eval_var_sub_var, hJo, hE1.agree.val r.atom hr.1, hrv, hold, hE1.agree.mem,
            path_agree hE1.agree hr.2]
          omega
      · next hc =>
        have hsame : ∀ s t, (s, t) ∈ r.path.zip place → ∀ v : Atom → Int,
            (∀ e f, s = Step.sub e → t = Step.sub f → e.eval v = f.eval v) →
              Step.val v s = Step.val v t := by
          intro s t hst v hsub
          cases s with
          | sel a =>
            cases t with
            | sel b =>
              have hab : a = b := Classical.byContradiction (fun hab =>
                hc (List.any_eq_true.mpr ⟨_, hst, by simp [hab]⟩))
              rw [hab]
            | sub f => exact absurd (List.any_eq_true.mpr ⟨_, hst, by simp⟩) hc
          | sub e =>
            cases t with
            | sel b => exact absurd (List.any_eq_true.mpr ⟨_, hst, by simp⟩) hc
            | sub f =>
              show PathVal.sub (e.eval v) = PathVal.sub (f.eval v)
              rw [hsub e f rfl rfl]
        have hplace : ∀ a ∈ pathAtoms place, a < st.next := fun a ha =>
          Nat.lt_of_lt_of_le (vers_lt hW hd a (List.mem_append_left _ ha)) h.le
        have hdb : ∀ e f, (Step.sub e, Step.sub f) ∈ r.path.zip place →
            ∀ a ∈ (e - f).atoms, a < st.next := by
          intro e f hst
          obtain ⟨h1, h2⟩ := mem_of_mem_zip _ _ hst
          exact ap_sub (fun a ha => hr.2 a (sub_mem_pathAtoms h1 ha))
            (fun a ha => hplace a (sub_mem_pathAtoms h2 ha))
        rcases hav : atValue st r place w with ⟨valLits, st1⟩
        obtain ⟨J1, hE1, hB1, hH1⟩ := atValue_ext hW hM h hr hrv hd hav
        try dsimp only
        split
        · next hemp =>
          have hnil := List.filterMap_eq_nil_iff.mp (List.isEmpty_iff.mp hemp)
          have hall : ∀ s t, (s, t) ∈ r.path.zip place → Step.val J.val s = Step.val J.val t := by
            intro s t hst
            refine hsame s t hst J.val (fun e f hs ht => ?_)
            subst hs
            subst ht
            have := hnil _ hst
            simp at this
          refine ⟨J1, hE1.trans (Ext.same (Good.addDef hE1.good _ ?_ ?_) rfl)⟩
          · intro cs hcs l hl
            rw [List.mem_singleton] at hcs
            subst hcs
            rcases List.mem_append.mp hl with hl | hl
            · obtain ⟨d, hd', _⟩ := List.mem_map.mp hl
              rw [List.isEmpty_iff.mp hemp] at hd'
              simp at hd'
            · exact hB1 l hl
          · refine ⟨_, List.mem_singleton_self _, ?_⟩
            intro l hl
            rcases List.mem_append.mp hl with hl | hl
            · obtain ⟨d, hd', _⟩ := List.mem_map.mp hl
              rw [List.isEmpty_iff.mp hemp] at hd'
              simp at hd'
            · exact hH1 hall l hl
        · next hne =>
          rcases hreg : st1.register old r.path with ⟨o, st2⟩
          try dsimp only
          obtain ⟨J2, hE2, ho, hJo⟩ := register_ext hE1.good
            (fun a ha => Nat.lt_of_lt_of_le (hr.2 a ha) hE1.le) hreg
          have hE := hE1.trans hE2
          have hlt : ∀ a, a < st.next → a < st2.next := fun a ha => Nat.lt_of_lt_of_le ha hE.le
          refine ⟨J2, hE.trans (Ext.same (Good.addDef hE2.good _ ?_ ?_) rfl)⟩
          · intro cs hcs l hl a ha
            rcases List.mem_cons.mp hcs with hcs | hcs
            · subst hcs
              rcases List.mem_append.mp hl with hl | hl
              · obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hl
                obtain ⟨e, f, hst, rfl⟩ := diff_of_mem (fun s t d hsd => by
                  cases s <;> cases t <;> simp at hsd <;> exact ⟨_, _, rfl, rfl, hsd.symm⟩) hdm
                exact hlt a (hdb e f hst a ha)
              · exact Nat.lt_of_lt_of_le (hB1 l hl a ha) hE2.le
            · obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hcs
              obtain ⟨e, f, hst, rfl⟩ := diff_of_mem (fun s t d hsd => by
                cases s <;> cases t <;> simp at hsd <;> exact ⟨_, _, rfl, rfl, hsd.symm⟩) hdm
              rcases List.mem_cons.mp hl with hl | hl
              · subst hl
                exact hlt a (hdb e f hst a ha)
              · rw [List.mem_singleton] at hl
                subst hl
                exact ap_sub (P := (· < st2.next)) (ap_var (hlt _ hr.1)) (ap_var ho) a ha
          · by_cases hall : ∀ s t, (s, t) ∈ r.path.zip place → Step.val J.val s = Step.val J.val t
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro l hl
              rcases List.mem_append.mp hl with hl | hl
              · obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hl
                obtain ⟨e, f, hst, rfl⟩ := diff_of_mem (fun s t d hsd => by
                  cases s <;> cases t <;> simp at hsd <;> exact ⟨_, _, rfl, rfl, hsd.symm⟩) hdm
                have hpv : PathVal.sub (e.eval J.val) = PathVal.sub (f.eval J.val) := hall _ _ hst
                have hef : e.eval J.val = f.eval J.val := PathVal.sub.inj hpv
                show (e - f).eval J2.val = 0
                rw [eval_agree hE.agree (hdb e f hst), Affine.sub_def, Affine.eval_sub, hef]
                omega
              · exact (holds_agree hE2.agree (hB1 l hl)).mpr (hH1 hall l hl)
            · obtain ⟨e, f, hst, hef⟩ := exists_apart hsame hall
              have hne' : Step.val J.val (Step.sub e) ≠ Step.val J.val (Step.sub f) :=
                fun h' => hef (PathVal.sub.inj h')
              have hcon := not_prefix_of_zip _ _ _ _ (mem_zip_map (f := Step.val J.val) hst) hne'
              have hold := (ver_write hW hM h.agree hd (r.path.map (Step.val J.val))).1 hcon.2 hcon.1
              refine ⟨[Lit.ne (e - f), Lit.eq (Affine.var r.atom - Affine.var o)],
                List.mem_cons_of_mem _ (List.mem_map.mpr
                  ⟨e - f, List.mem_filterMap.mpr ⟨_, hst, rfl⟩, rfl⟩), ?_⟩
              intro l hl
              rcases List.mem_cons.mp hl with hl | hl
              · subst hl
                show (e - f).eval J2.val ≠ 0
                rw [eval_agree hE.agree (hdb e f hst), Affine.sub_def, Affine.eval_sub]
                omega
              · rw [List.mem_singleton] at hl
                subst hl
                show (Affine.var r.atom - Affine.var o).eval J2.val = 0
                rw [eval_var_sub_var, hJo, hE.agree.val r.atom hr.1, hrv, hold, hE.agree.mem,
                  path_agree hE.agree hr.2]
                omega
    | joined j vers =>
      try dsimp only
      cases hj : p.joins.find? (fun jn => jn.id == j) with
      | none => exact ⟨J, Ext.refl h.good⟩
      | some jn =>
        try dsimp only
        have hjm : jn ∈ p.joins := List.mem_of_find?_eq_some hj
        have hid : jn.id = j := by simpa using List.find?_some hj
        obtain ⟨i0, hi0, hs0, hc0, _⟩ := join_holds hW hM h.agree hjm
        have hcb : ∀ m : Nat, ∀ l ∈ (Lit.eq (Affine.var jn.sel - Affine.ofConst (m : Int)) ::
            jn.cases.getD m []), ∀ a ∈ l.atoms, a < st.next := by
          intro m l hl a ha
          rcases List.mem_cons.mp hl with hl | hl
          · subst hl
            exact ap_sub (P := (· < st.next))
              (ap_var (Nat.lt_of_lt_of_le (join_sel_lt hW hjm) h.le)) (ap_ofConst _) a ha
          · obtain ⟨c, hc, hlc⟩ := mem_getD_nil hl
            exact Nat.lt_of_lt_of_le (join_cases_lt hW hjm hc l hlc a ha) h.le
        have hch : ∀ J' : Interp, Agree st.next J J' →
            ∀ l ∈ (Lit.eq (Affine.var jn.sel - Affine.ofConst (i0 : Int)) :: jn.cases.getD i0 []),
              l.holds J' := by
          intro J' hA' l hl
          refine (holds_agree hA' (hcb i0 l hl)).mpr ?_
          rcases List.mem_cons.mp hl with hl | hl
          · subst hl
            show (Affine.var jn.sel - Affine.ofConst (i0 : Int)).eval J.val = 0
            rw [eval_var_sub_const, hs0]
            omega
          · exact hc0 l hl
        refine choice_close hi0 jn r.atom _ ?_
        refine range_foldl _ (fun n (acc : List (List Lit) × St) => ∃ J', Ext st J acc.2 J' ∧
          (∀ cs ∈ acc.1, LB acc.2.next cs) ∧ (i0 < n → ∃ cs ∈ acc.1, ∀ l ∈ cs, l.holds J'))
          _ ?_ ?_ _
        · exact ⟨J, Ext.refl h.good, fun cs hcs => by simp at hcs,
            fun h0 => absurd h0 (Nat.not_lt_zero _)⟩
        · intro n acc hacc
          obtain ⟨J1, hE1, hb1, hh1⟩ := hacc
          have hn1 : st.next ≤ acc.2.next := hE1.le
          try dsimp only
          cases hv : vers.getD n none with
          | none =>
            try dsimp only
            refine ⟨J1, hE1, ?_, ?_⟩
            · intro cs hcs l hl a ha
              rcases List.mem_append.mp hcs with hcs | hcs
              · exact hb1 cs hcs l hl a ha
              · rw [List.mem_singleton] at hcs
                subst hcs
                exact Nat.lt_of_lt_of_le (hcb n l hl a ha) hn1
            · intro hlt
              by_cases hin : i0 < n
              · obtain ⟨cs, hcs, hall⟩ := hh1 hin
                exact ⟨cs, List.mem_append_left _ hcs, hall⟩
              · have hin' : i0 = n := by omega
                rw [← hin']
                exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hch J1 hE1.agree⟩
          | some v' =>
            try dsimp only
            rcases hreg : acc.2.register v' r.path with ⟨b, st1⟩
            try dsimp only
            obtain ⟨J2, hE2, hb2, hJb⟩ := register_ext hE1.good
              (fun a ha => Nat.lt_of_lt_of_le (hr.2 a ha) hn1) hreg
            have hE := hE1.trans hE2
            refine ⟨J2, hE, ?_, ?_⟩
            · intro cs hcs l hl a ha
              rcases List.mem_append.mp hcs with hcs | hcs
              · exact Nat.lt_of_lt_of_le (hb1 cs hcs l hl a ha) hE2.le
              · rw [List.mem_singleton] at hcs
                subst hcs
                rcases List.mem_append.mp hl with hl | hl
                · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hcb n l hl a ha) hn1) hE2.le
                · rw [List.mem_singleton] at hl
                  subst hl
                  exact ap_sub (P := (· < st1.next))
                    (ap_var (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr.1 hn1) hE2.le)) (ap_var hb2) a ha
            · intro hlt
              by_cases hin : i0 < n
              · obtain ⟨cs, hcs, hall⟩ := hh1 hin
                exact ⟨cs, List.mem_append_left _ hcs, all_agree hE2.agree (hb1 cs hcs) hall⟩
              · have hin' : i0 = n := by omega
                rw [← hin'] at hv ⊢
                refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
                intro l hl
                rcases List.mem_append.mp hl with hl | hl
                · exact hch J2 hE.agree l hl
                · rw [List.mem_singleton] at hl
                  subst hl
                  show (Affine.var r.atom - Affine.var b).eval J2.val = 0
                  have hver := ver_joined hW hM h.agree hd hjm hid hs0 (getD_none_some hv)
                    (r.path.map (Step.val J.val))
                  rw [eval_var_sub_var, hJb, hE.agree.val r.atom hr.1, hrv, hver, hE.agree.mem,
                    path_agree hE.agree hr.2]
                  omega
    | kept old changed put =>
      try dsimp only
      split
      · exact ⟨J, Ext.refl h.good⟩
      · have hreach : ∀ c ∈ changed, ∀ l ∈ c.reach r.path, ∀ a ∈ l.atoms, a < st.next := by
          intro c hc' l hl
          obtain ⟨b, hb, hlb⟩ := List.mem_flatMap.1 hl
          exact lits_atoms (P := (· < st.next)) hr.2
            (fun a ha => Nat.lt_of_lt_of_le (range_lt hW hd hc' hb a ha) h.le) l hlb
        have hin : ∀ c ∈ changed, c.touches J.val (r.path.map (Step.val J.val)) = true →
            c.reach r.path ∈ (changed.filter (·.covers (r.path.map Step.shape))).map (·.reach r.path) ∧
              ∀ l ∈ c.reach r.path, l.holds J := by
          intro c hc' ht
          unfold ChangedShape.touches at ht
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
          rw [shape_val] at h1
          refine ⟨List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc', h1⟩, rfl⟩, fun l hl => ?_⟩
          obtain ⟨b, hb, hlb⟩ := List.mem_flatMap.1 hl
          exact lits_hold (List.all_eq_true.1 h2 b hb) l hlb
        have hkept := ver_kept hW hM h.agree hd (r.path.map (Step.val J.val))
        cases put with
        | none =>
          rcases hreg : st.register old r.path with ⟨o, st1⟩
          try dsimp only
          obtain ⟨J1, hE1, ho, hJo⟩ := register_ext h.good hr.2 hreg
          refine ⟨J1, hE1.trans (Ext.same (Good.addDef hE1.good _ ?_ ?_) rfl)⟩
          · intro cs hcs l hl a ha
            rcases List.mem_cons.mp hcs with hcs | hcs
            · subst hcs
              rw [List.mem_singleton] at hl
              subst hl
              exact ap_sub (P := (· < st1.next)) (ap_var (Nat.lt_of_lt_of_le hr.1 hE1.le)) (ap_var ho) a ha
            · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hcs
              exact Nat.lt_of_lt_of_le (hreach c (List.mem_filter.1 hc').1 l hl a ha) hE1.le
          · rcases hkept with hk | ⟨c, hc', ht, _⟩
            · refine ⟨_, List.mem_cons_self, fun l hl => ?_⟩
              rw [List.mem_singleton] at hl
              subst hl
              show (Affine.var r.atom - Affine.var o).eval J1.val = 0
              rw [eval_var_sub_var, hJo, hE1.agree.val r.atom hr.1, hrv, hk _ (.inl rfl), hE1.agree.mem,
                path_agree hE1.agree hr.2]
              omega
            · obtain ⟨h1, h2⟩ := hin c hc' ht
              exact ⟨_, List.mem_cons_of_mem _ h1, fun l hl =>
                (holds_agree hE1.agree (hreach c hc' l hl)).mpr (h2 l hl)⟩
        | some w =>
          try dsimp only
          have hms : ∀ m ∈ st.mates r w.depth, (m.atom < st.next ∧ ∀ a ∈ pathAtoms m.path, a < st.next) ∧
              J.val m.atom = J.mem r.ver (m.path.map (Step.val J.val)) ∧
              Together (some w) (r.path.map (Step.val J.val)) (m.path.map (Step.val J.val)) := by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact ⟨hr, hrv, .inl rfl⟩
            · obtain ⟨hm, hc⟩ := List.mem_filter.1 hm
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              refine ⟨h.good.bnd.reads m hm, ?_, .inr ⟨w, rfl, ?_⟩⟩
              · rw [← hc.1.1]
                exact h.good.holds.1 m hm
              · rw [← List.map_take, ← List.map_take, hc.1.2]
          obtain ⟨J', hE, hb1, hb2, h1, h2⟩ := openMates_ext (old := old) (w := w)
            (st.mates r w.depth) (fun a ha => Nat.lt_of_lt_of_le (put_lt hW hd a ha) h.le) h.good
            fun m hm => (hms m hm).1
          refine ⟨J', hE.trans (Ext.same (Good.addDef hE.good _ ?_ ?_) rfl)⟩
          · intro cs hcs
            rcases List.mem_cons.mp hcs with hcs | hcs
            · subst hcs
              exact hb1
            · obtain ⟨cs', hcs', rfl⟩ := List.mem_map.1 hcs
              obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hcs'
              exact LB.append (LB.mono (hreach c (List.mem_filter.1 hc').1) hE.le) hb2
          · rcases hkept with hk | ⟨c, hc', ht, hput⟩
            · refine ⟨_, List.mem_cons_self, h1 fun m hm => ?_⟩
              obtain ⟨_, h3, h4⟩ := hms m hm
              rw [h3, hk _ h4]
            · obtain ⟨h3, h4⟩ := hin c hc' ht
              refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h3, rfl⟩), fun l hl => ?_⟩
              rcases List.mem_append.mp hl with hl | hl
              · exact (holds_agree hE.agree (hreach c hc' l hl)).mpr (h4 l hl)
              · refine h2 (fun m hm => ?_) l hl
                obtain ⟨_, h5, h6⟩ := hms m hm
                rw [h5, hput w rfl _ h6]

/-- One pass of step 2 keeps the state fresh and true at an extended
valuation. -/
theorem openPass_ext {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    {st : St} {J : Interp} (h : Inv p I st J) : ∃ J', Ext st J (openPass p st) J' := by
  unfold openPass
  try dsimp only
  refine foldl_inv (Q := fun st' => ∃ J', Ext st J st' J') (R := fun jn => jn ∈ p.joins) ?_ _
    (fun _ hx => hx) _ ?_
  · intro st1 jn hjn hst1
    refine foldl_inv (Q := fun st' => ∃ J', Ext st J st' J') (R := fun v => v ∈ jn.values) ?_ _
      (fun _ hx => hx) _ hst1
    intro st2 v hv hst2
    obtain ⟨J2, hE2⟩ := hst2
    try dsimp only
    split
    · exact ⟨J2, hE2⟩
    · exact ⟨J2, hE2.trans (Ext.same (openValue_inv hW hM (h.ext hE2) hjn hv (v.1 :: st2.seen)).good rfl)⟩
  · refine foldl_inv (Q := fun st' => ∃ J', Ext st J st' J') (R := fun t => t ∈ p.truths) ?_ _
      (fun _ hx => hx) _ ?_
    · intro st1 t ht hst1
      obtain ⟨J1, hE1⟩ := hst1
      try dsimp only
      split
      · exact ⟨J1, hE1⟩
      · exact ⟨J1, hE1.trans (Ext.same (openTruth_inv hW hM (h.ext hE1) ht (t.tag :: st1.seen)).good rfl)⟩
    refine foldl_inv (Q := fun st' => ∃ J', Ext st J st' J') (R := fun r => r ∈ st.reads) ?_ _
      (fun _ hx => hx) _ ⟨J, Ext.refl h.good⟩
    intro st1 r hr hst1
    obtain ⟨J1, hE1⟩ := hst1
    try dsimp only
    split
    · exact ⟨J1, hE1⟩
    · have hb := h.good.bnd.reads r hr
      have h1 : Inv p I { st1 with seen := r.atom :: st1.seen } J1 :=
        ⟨Good.seen (h.ext hE1).good _, (h.ext hE1).le, (h.ext hE1).agree⟩
      have hr1 : r.atom < st1.next ∧ ∀ a ∈ pathAtoms r.path, a < st1.next :=
        ⟨Nat.lt_of_lt_of_le hb.1 hE1.le, fun a ha => Nat.lt_of_lt_of_le (hb.2 a ha) hE1.le⟩
      have hrv : J1.val r.atom = J1.mem r.ver (r.path.map (Step.val J1.val)) := by
        rw [hE1.agree.val r.atom hb.1, hE1.agree.mem, path_agree hE1.agree hb.2]
        exact h.good.holds.1 r hr
      obtain ⟨J2, hE2⟩ := openRead_ext hW hM h1 r hr1 hrv
      exact ⟨J2, hE1.trans ((Ext.same (st := st1) h1.good rfl).trans hE2)⟩

/-- Step 2 keeps the state fresh and true at an extended valuation. -/
theorem openAll_ext {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I) :
    ∀ (k : Nat) (st : St) (J : Interp), st.room < k → Inv p I st J →
      ∃ J', Ext st J (openAll p st) J'
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, st, J, hk, h => by
    obtain ⟨J1, hE1⟩ := openPass_ext hW hM h
    unfold openAll
    try dsimp only
    split
    · rcases hb : below St.room (openPass p st) st with _ | ⟨st'', hlt⟩
      · exact ⟨J1, hE1⟩
      · have he : st'' = openPass p st := below_val hb
        subst he
        obtain ⟨J2, hE2⟩ := openAll_ext hW hM k _ J1 (by omega) (h.ext hE1)
        exact ⟨J2, hE1.trans hE2⟩
    · exact ⟨J1, hE1⟩

theorem openAll_ext' {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    {st : St} {J : Interp} (h : Inv p I st J) : ∃ J', Ext st J (openAll p st) J' :=
  openAll_ext hW hM (st.room + 1) st J (Nat.lt_succ_self _) h

/-! ## Binding a range fact's reads -/

theorem find?_append_none {α : Type} {p : α → Bool} (m : List α) :
    ∀ (l : List α), (∀ x ∈ l, ¬ p x = true) → (l ++ m).find? p = m.find? p
  | [], _ => rfl
  | x :: l, h => by
    rw [List.cons_append, List.find?_cons_of_neg (h x List.mem_cons_self)]
    exact find?_append_none m l (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem find?_append_some {α : Type} {p : α → Bool} (m : List α) {y : α} :
    ∀ (l : List α), l.find? p = some y → (l ++ m).find? p = some y
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.cons_append]
    by_cases hx : p x = true
    · rw [List.find?_cons_of_pos hx] at h ⊢
      exact h
    · rw [List.find?_cons_of_neg hx] at h ⊢
      exact find?_append_some m l h

/-- The value `Schema.readVals` gives an atom from the reads it has valued so
far: a read's value, or else a bound variable's or the atom's own. -/
def rvVal (s : Schema) (I : Interp) (xs : List Int) (acc : List (Atom × Int)) (a : Atom) : Int :=
  match acc.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => s.varVal I xs a

/-- One read valued by `Schema.readVals`. -/
def rvStep (s : Schema) (I : Interp) (xs : List Int) (acc : List (Atom × Int)) (r : Read) :
    List (Atom × Int) :=
  acc ++ [(r.atom, I.mem r.ver (r.path.map (Step.val (rvVal s I xs acc))))]

theorem readVals_eq (s : Schema) (I : Interp) (xs : List Int) :
    s.readVals I xs = s.reads.foldl (rvStep s I xs) [] := rfl

theorem atTuple_val (s : Schema) (I : Interp) (xs : List Int) (a : Atom) :
    (s.atTuple I xs).val a = rvVal s I xs (s.readVals I xs) a := rfl

/-- One read bound by `bindSchema`. -/
def bindStep (acc : List (Atom × Affine) × St) (r : Read) : List (Atom × Affine) × St :=
  ((r.atom, Affine.var (acc.2.register r.ver (r.path.map (Step.subst acc.1))).1) :: acc.1,
    (acc.2.register r.ver (r.path.map (Step.subst acc.1))).2)

theorem bindSchema_eq (st : St) (s : Schema) (ts : List Affine) :
    bindSchema st s ts = s.reads.foldl bindStep ((s.vars.map (·.atom)).zip ts, st) := rfl

theorem rvStep_keys (s : Schema) (I : Interp) (xs : List Int) (A : List (Atom × Int)) (r : Read) :
    (rvStep s I xs A r).map (·.1) = A.map (·.1) ++ [r.atom] := by
  unfold rvStep
  rw [List.map_append] <;> rfl

theorem readVals_keys (s : Schema) (I : Interp) (xs : List Int) :
    ∀ (rs : List Read) (A : List (Atom × Int)),
      (rs.foldl (rvStep s I xs) A).map (·.1) = A.map (·.1) ++ rs.map (·.atom)
  | [], A => by simp
  | r :: rs, A => by
    rw [List.foldl_cons, readVals_keys s I xs rs, rvStep_keys, List.map_cons, List.append_assoc] <;> rfl

theorem find_none_of_not_mem {A : List (Atom × Int)} {a : Atom} (h : a ∉ A.map (·.1)) :
    ∀ x ∈ A, ¬ (fun p : Atom × Int => p.1 == a) x = true := by
  intro x hx hxa
  apply h
  have hxa' : x.1 = a := by simpa using hxa
  rw [← hxa']
  exact List.mem_map_of_mem hx

theorem rvVal_of_not_mem {s : Schema} {I : Interp} {xs : List Int} {A : List (Atom × Int)}
    {a : Atom} (h : a ∉ A.map (·.1)) : rvVal s I xs A a = s.varVal I xs a := by
  have hn : A.find? (fun p => p.1 == a) = none := List.find?_eq_none.mpr (find_none_of_not_mem h)
  unfold rvVal
  rw [hn] <;> rfl

theorem rvVal_snoc_self (s : Schema) (I : Interp) (xs : List Int) {A : List (Atom × Int)}
    {k : Atom} (c : Int) (h : k ∉ A.map (·.1)) : rvVal s I xs (A ++ [(k, c)]) k = c := by
  unfold rvVal
  rw [find?_append_none _ A (find_none_of_not_mem h),
    List.find?_cons_of_pos (p := fun p : Atom × Int => p.1 == k) (a := (k, c)) (l := []) (by simp)]
    <;> rfl

theorem rvVal_snoc_ne (s : Schema) (I : Interp) (xs : List Int) {A : List (Atom × Int)}
    {k a : Atom} (c : Int) (h : k ≠ a) : rvVal s I xs (A ++ [(k, c)]) a = rvVal s I xs A a := by
  unfold rvVal
  cases hf : A.find? (fun p => p.1 == a) with
  | some y => rw [find?_append_some _ A hf]
  | none =>
    rw [find?_append_none _ A (List.find?_eq_none.mp hf),
      List.find?_cons_of_neg (p := fun p : Atom × Int => p.1 == a) (a := (k, c)) (l := []) (by simp [h])]
      <;> rfl

/-- The bound variables' entries of a substitution give the values the tuple
gives them. -/
theorem zip_find (v : Atom → Int) (a : Atom) : ∀ (vars : List BVar) (ts : List Affine),
    (((vars.map (·.atom)).zip ts).find? (fun t => t.1 == a)).map (fun t => t.2.eval v) =
      ((vars.zip (ts.map (Affine.eval v))).find? (fun p => p.1.atom == a)).map (·.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: vars, t :: ts => by
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons]
    by_cases hx : x.atom = a
    · rw [List.find?_cons_of_pos (p := fun t : Atom × Affine => t.1 == a) (a := (x.atom, t)) (by simp [hx]),
        List.find?_cons_of_pos (p := fun p : BVar × Int => p.1.atom == a) (a := (x, t.eval v))
          (by simp [hx])] <;> rfl
    · rw [List.find?_cons_of_neg (p := fun t : Atom × Affine => t.1 == a) (a := (x.atom, t)) (by simp [hx]),
        List.find?_cons_of_neg (p := fun p : BVar × Int => p.1.atom == a) (a := (x, t.eval v))
          (by simp [hx])]
      exact zip_find v a vars ts

theorem bind_base {n : Nat} {I J : Interp} (hA : Agree n I J) (s : Schema) (ts : List Affine)
    (a : Atom) (ha : a < n) :
    (substGet ((s.vars.map (·.atom)).zip ts) a).eval J.val =
      rvVal s I (ts.map (Affine.eval J.val)) [] a := by
  have hz := zip_find J.val a s.vars ts
  show (substGet ((s.vars.map (·.atom)).zip ts) a).eval J.val =
    s.varVal I (ts.map (Affine.eval J.val)) a
  unfold substGet Schema.varVal
  cases h1 : ((s.vars.map (·.atom)).zip ts).find? (fun t => t.1 == a) with
  | none =>
    cases h2 : (s.vars.zip (ts.map (Affine.eval J.val))).find? (fun p => p.1.atom == a) with
    | none =>
      show (Affine.var a).eval J.val = I.val a
      rw [Affine.eval_var]
      exact hA.val a ha
    | some q =>
      rw [h1, h2] at hz
      simp at hz
  | some t =>
    cases h2 : (s.vars.zip (ts.map (Affine.eval J.val))).find? (fun p => p.1.atom == a) with
    | none =>
      rw [h1, h2] at hz
      simp at hz
    | some q =>
      rw [h1, h2] at hz
      simp at hz
      exact hz

/-- `bindSchema` registers each of a range fact's reads in turn; at the
extended valuation each atom of the fact takes, through the substitution, the
value REL-1's meaning gives it at the tuple. -/
theorem bind_fold {p : Problem} {I : Interp} (s : Schema) (xs : List Int)
    (hnd : (s.reads.map (·.atom)).Nodup) (hsr : ∀ r ∈ s.reads, ∀ a ∈ pathAtoms r.path, a < p.next)
    {st : St} {J : Interp} :
    ∀ (rest pre : List Read) (σ : List (Atom × Affine)) (stc : St) (A : List (Atom × Int))
      (Jc : Interp),
      pre ++ rest = s.reads → Ext st J stc Jc → Inv p I stc Jc →
      A.map (·.1) = pre.map (·.atom) →
      (∀ t ∈ σ, ∀ a ∈ t.2.atoms, a < stc.next) →
      (∀ a, a < p.next → (substGet σ a).eval Jc.val = rvVal s I xs A a) →
      ∃ J', Ext st J (rest.foldl bindStep (σ, stc)).2 J' ∧
        (∀ t ∈ (rest.foldl bindStep (σ, stc)).1, ∀ a ∈ t.2.atoms,
          a < (rest.foldl bindStep (σ, stc)).2.next) ∧
        (∀ a, a < p.next → (substGet (rest.foldl bindStep (σ, stc)).1 a).eval J'.val =
          rvVal s I xs (rest.foldl (rvStep s I xs) A) a)
  | [], _, _, _, _, Jc, _, hE, _, _, hσ, hv => ⟨Jc, hE, hσ, hv⟩
  | r :: rest, pre, σ, stc, A, Jc, hsplit, hE, hI, hA, hσ, hv => by
    rw [List.foldl_cons, List.foldl_cons]
    have hr : r ∈ s.reads := by
      rw [← hsplit]
      exact List.mem_append_right _ List.mem_cons_self
    have hpath : ∀ a ∈ pathAtoms (r.path.map (Step.subst σ)), a < stc.next :=
      path_subst_atoms hσ (fun a ha => Nat.lt_of_lt_of_le (hsr r hr a ha) hI.le)
    rcases hreg : stc.register r.ver (r.path.map (Step.subst σ)) with ⟨b, st1⟩
    obtain ⟨J1, hE1, hb1, hJ1⟩ := register_ext hI.good hpath hreg
    have hstep : bindStep (σ, stc) r = ((r.atom, Affine.var b) :: σ, st1) := by
      simp only [bindStep, hreg]
    rw [hstep]
    have hnotin : r.atom ∉ A.map (·.1) := by
      rw [hA]
      intro hm
      have h2 : ((pre ++ r :: rest).map (·.atom)).Nodup := by
        rw [hsplit]
        exact hnd
      rw [List.map_append, List.map_cons] at h2
      exact (List.nodup_append.mp h2).2.2 _ hm _ List.mem_cons_self rfl
    refine bind_fold s xs hnd hsr rest (pre ++ [r]) ((r.atom, Affine.var b) :: σ) st1
      (rvStep s I xs A r) J1 (by rw [List.append_assoc]; exact hsplit) (hE.trans hE1) (hI.ext hE1)
      ?_ ?_ ?_
    · rw [rvStep_keys, hA, List.map_append] <;> rfl
    · intro t ht a ha
      rcases List.mem_cons.mp ht with ht | ht
      · subst ht
        exact ap_var (P := (· < st1.next)) hb1 a ha
      · exact Nat.lt_of_lt_of_le (hσ t ht a ha) hE1.le
    · intro a ha
      by_cases har : r.atom = a
      · subst har
        rw [substGet_cons_self, Affine.eval_var, hJ1, path_subst_val, (hI.ext hE1).agree.mem]
        unfold rvStep
        rw [rvVal_snoc_self s I xs _ hnotin]
        congr 1
        apply path_congr
        intro x hx
        show (substGet σ x).eval J1.val = rvVal s I xs A x
        rw [eval_agree hE1.agree (substGet_atoms hσ (Nat.lt_of_lt_of_le (hsr r hr x hx) hI.le))]
        exact hv x (hsr r hr x hx)
      · rw [substGet_cons_ne har, eval_agree hE1.agree (substGet_atoms hσ (Nat.lt_of_lt_of_le ha hI.le))]
        unfold rvStep
        rw [rvVal_snoc_ne s I xs _ har]
        exact hv a ha

/-- At the valuation `bindSchema` extends to, each atom of a range fact takes,
through the substitution, its value at the tuple the expressions `ts` take. -/
theorem bindSchema_ext {p : Problem} {I : Interp} {s : Schema}
    (hnd : (s.reads.map (·.atom)).Nodup) (hsr : ∀ r ∈ s.reads, ∀ a ∈ pathAtoms r.path, a < p.next)
    {st : St} {J : Interp} (h : Inv p I st J) {ts : List Affine}
    (hts : ∀ t ∈ ts, ∀ a ∈ t.atoms, a < st.next) :
    ∃ J', Ext st J (bindSchema st s ts).2 J' ∧
      (∀ t ∈ (bindSchema st s ts).1, ∀ a ∈ t.2.atoms, a < (bindSchema st s ts).2.next) ∧
      ∀ a, a < p.next → (substGet (bindSchema st s ts).1 a).eval J'.val =
        (s.atTuple I (ts.map (Affine.eval J.val))).val a := by
  rw [bindSchema_eq]
  obtain ⟨J', hE, hb, hv⟩ := bind_fold s (ts.map (Affine.eval J.val)) hnd hsr s.reads [] _ st [] J
    rfl (Ext.refl h.good) h rfl (fun t ht a ha => hts t.2 (mem_of_mem_zip _ _ ht).2 a ha)
    (fun a ha => bind_base h.agree s ts a ha)
  refine ⟨J', hE, hb, fun a ha => ?_⟩
  rw [hv a ha, atTuple_val, readVals_eq]

/-- A bound variable's value at a tuple is its entry. -/
theorem find_zip_nodup (w : Atom → Int) {v : BVar} {t : Affine} :
    ∀ (vars : List BVar) (ts : List Affine), (vars.map (·.atom)).Nodup → (v, t) ∈ vars.zip ts →
      (vars.zip (ts.map (Affine.eval w))).find? (fun p => p.1.atom == v.atom) = some (v, t.eval w)
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: vars, u :: ts, hnd, h => by
    rw [List.zip_cons_cons] at h
    rw [List.map_cons, List.zip_cons_cons]
    rw [List.map_cons] at hnd
    rcases List.mem_cons.mp h with h | h
    · have h' := Prod.mk.inj h
      rw [← h'.1, ← h'.2]
      rw [List.find?_cons_of_pos (p := fun p : BVar × Int => p.1.atom == v.atom) (a := (v, t.eval w))
        (by simp)]
    · have hne : x.atom ≠ v.atom := by
        intro hxv
        have hm : v.atom ∈ vars.map (·.atom) := List.mem_map_of_mem (mem_of_mem_zip _ _ h).1
        apply (List.nodup_cons.mp hnd).1
        rw [hxv]
        exact hm
      rw [List.find?_cons_of_neg (p := fun p : BVar × Int => p.1.atom == v.atom) (a := (x, u.eval w))
        (by simp [hne])]
      exact find_zip_nodup w vars ts (List.nodup_cons.mp hnd).2 h

theorem atTuple_var {s : Schema} (I : Interp) (w : Atom → Int) {ts : List Affine}
    (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) {v : BVar} {t : Affine}
    (hvt : (v, t) ∈ s.vars.zip ts) :
    (s.atTuple I (ts.map (Affine.eval w))).val v.atom = t.eval w := by
  have hv : v ∈ s.vars := (mem_of_mem_zip _ _ hvt).1
  have hnot : v.atom ∉ (s.readVals I (ts.map (Affine.eval w))).map (·.1) := by
    rw [readVals_eq, readVals_keys, List.map_nil, List.nil_append]
    intro hm
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hv) _ hm rfl
  rw [atTuple_val, rvVal_of_not_mem hnot]
  unfold Schema.varVal
  rw [find_zip_nodup w s.vars ts (List.nodup_append.mp hnd).1 hvt] <;> rfl

/-! ## The literals of a bound variable's range -/

theorem mem_foldl_app2 {α β : Type} (A B : α → List β) :
    ∀ (l : List α) (acc : List β) (b : β), b ∈ l.foldl (fun acc x => acc ++ A x ++ B x) acc →
      b ∈ acc ∨ ∃ x ∈ l, b ∈ A x ∨ b ∈ B x
  | [], _, _, h => Or.inl h
  | x :: l, acc, b, h => by
    rcases mem_foldl_app2 A B l _ b h with h | ⟨y, hy, hb⟩
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, Or.inl h⟩
      · exact Or.inr ⟨x, List.mem_cons_self, Or.inr h⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hb⟩

theorem rangeLits_lo {s : Schema} {σ : List (Atom × Affine)} {ts : List Affine} {v : BVar}
    {t : Affine} (h : (v, t) ∈ s.vars.zip ts) :
    Lit.le (v.lo.bind (substGet σ) - t) ∈ rangeLits s σ ts := by
  unfold rangeLits
  refine mem_foldl_of (x := (v, t)) ?_ ?_ _ _ h
  · intro acc
    try dsimp only
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · intro acc y c hc
    try dsimp only
    exact List.mem_append_left _ (List.mem_append_left _ hc)

theorem rangeLits_hi {s : Schema} {σ : List (Atom × Affine)} {ts : List Affine} {v : BVar}
    {t : Affine} (h : (v, t) ∈ s.vars.zip ts) {hi : Affine} (hh : v.hi = some hi) :
    Lit.le (t - hi.bind (substGet σ) + 1) ∈ rangeLits s σ ts := by
  unfold rangeLits
  refine mem_foldl_of (x := (v, t)) ?_ ?_ _ _ h
  · intro acc
    try dsimp only
    apply List.mem_append_right
    simp [hh]
  · intro acc y c hc
    try dsimp only
    exact List.mem_append_left _ (List.mem_append_left _ hc)

theorem rangeLits_lb {n : Nat} {s : Schema} {σ : List (Atom × Affine)} {ts : List Affine}
    (hσ : ∀ t ∈ σ, ∀ a ∈ t.2.atoms, a < n)
    (hs : ∀ v ∈ s.vars, (∀ a ∈ v.lo.atoms, a < n) ∧ ∀ h, v.hi = some h → ∀ a ∈ h.atoms, a < n)
    (hts : ∀ t ∈ ts, ∀ a ∈ t.atoms, a < n) : LB n (rangeLits s σ ts) := by
  intro l hl
  unfold rangeLits at hl
  rcases mem_foldl_app2 _ _ _ [] l hl with hl | ⟨⟨v, t⟩, hvt, hl | hl⟩
  · simp at hl
  · simp only [List.mem_singleton] at hl
    subst hl
    obtain ⟨hv, ht⟩ := mem_of_mem_zip _ _ hvt
    exact ap_sub (P := (· < n)) (bind_substGet_atoms hσ (hs v hv).1) (hts t ht)
  · try dsimp only at hl
    obtain ⟨hv, ht⟩ := mem_of_mem_zip _ _ hvt
    cases hh : v.hi with
    | none =>
      rw [hh] at hl
      simp at hl
    | some hi =>
      simp only [hh, List.mem_singleton] at hl
      subst hl
      exact ap_addA (P := (· < n)) (ap_sub (hts t ht) (bind_substGet_atoms hσ ((hs v hv).2 hi hh)))
        ap_one

/-! ## Step 1: an instance -/

/-- A range fact the derivation may instantiate: it holds at `I`, names atoms
below the problem's next atom, and its placeholders are distinct. -/
def SchemaOK (p : Problem) (I : Interp) (s : Schema) : Prop :=
  s.holds I ∧ SB p.next s ∧ (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup

/-- An instance of a range fact that holds is fresh and holds at the extended
valuation: where its ranges, guards and the definedness of its reads hold,
the range fact's meaning at the tuple gives its conclusion. -/
theorem instantiate_ext {p : Problem} {I : Interp} {s : Schema} (hok : SchemaOK p I s)
    {st : St} {J : Interp} (h : Inv p I st J) {ts : List Affine} (hlen : ts.length = s.vars.length)
    (hts : ∀ t ∈ ts, ∀ a ∈ t.atoms, a < st.next) {new : List Impl} {st' : St}
    (hin : instantiate st s ts = (new, st')) :
    ∃ J', Ext st J st' J' ∧ ∀ i ∈ new, (LB st'.next (i.cond ++ i.prem) ∧
      ∀ a ∈ i.concl.atoms, a < st'.next) ∧
      ((∀ q ∈ i.cond ++ i.prem, q.holds J') → i.concl.holds J') := by
  obtain ⟨hs, hsb, hnd⟩ := hok
  have hndr : (s.reads.map (·.atom)).Nodup := (List.nodup_append.mp hnd).2.1
  have hsr : ∀ r ∈ s.reads, ∀ a ∈ pathAtoms r.path, a < p.next := fun r hr => (hsb.reads r hr).2
  have key := bindSchema_ext hndr hsr h hts
  unfold instantiate at hin
  rcases hbs : bindSchema st s ts with ⟨σ, st1⟩
  simp only [hbs] at key hin
  simp only [Prod.mk.injEq] at hin
  obtain ⟨hnew, hst⟩ := hin
  obtain ⟨J2, hE2, hσb, hv⟩ := key
  rw [← hnew, ← hst]
  have hI2 := h.ext hE2
  have hlt2 : ∀ a, a < p.next → a < st1.next := fun a ha => Nat.lt_of_lt_of_le ha hI2.le
  have hsub : ∀ l : Lit, (∀ a ∈ l.atoms, a < p.next) →
      ((l.subst σ).holds J2 ↔ l.holds (s.atTuple I (ts.map (Affine.eval J.val)))) :=
    fun l hl => subst_holds_iff (σ := σ) (K := s.atTuple I (ts.map (Affine.eval J.val)))
      hI2.agree.dom hI2.agree.mem hl hv
  have hsubb : ∀ l : Lit, (∀ a ∈ l.atoms, a < p.next) → ∀ a ∈ (l.subst σ).atoms, a < st1.next :=
    fun l hl => subst_atoms hσb (fun a ha => hlt2 a (hl a ha))
  have hbind : ∀ e : Affine, (∀ a ∈ e.atoms, a < p.next) →
      (e.bind (substGet σ)).eval J2.val = e.eval (s.atTuple I (ts.map (Affine.eval J.val))).val := by
    intro e he
    rw [Affine.eval_bind]
    exact eval_congr (fun a ha => hv a (he a ha))
  have hfr : ∀ v t, (v, t) ∈ s.vars.zip ts →
      t.eval J2.val = (s.atTuple I (ts.map (Affine.eval J.val))).val v.atom := by
    intro v t hvt
    rw [eval_agree hE2.agree (hts t (mem_of_mem_zip _ _ hvt).2)]
    exact (atTuple_var I J.val hnd hvt).symm
  refine ⟨J2, hE2, ?_⟩
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
  refine ⟨⟨LB.append (hsb.cond.mono hI2.le) ?_, hsubb c.1 (hsb.concls c hc).1⟩, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact rangeLits_lb hσb
          (fun v hv => ⟨fun a ha => hlt2 a ((hsb.vars v hv).2.1 a ha),
            fun e he a ha => hlt2 a ((hsb.vars v hv).2.2 e he a ha)⟩)
          (fun t ht a ha => Nat.lt_of_lt_of_le (hts t ht a ha) hE2.le) l hl
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
        exact hsubb g (hsb.guards g hg)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      exact hsubb d ((hsb.concls c hc).2 d hd)
  · intro hall
    have hcond : ∀ q ∈ s.cond, q.holds I := fun q hq =>
      (holds_agree hI2.agree (hsb.cond q hq)).mp (hall q (List.mem_append_left _ hq))
    have hprem := fun (q : Lit) hq => hall q (List.mem_append_right _ hq)
    have hK := hs hcond (ts.map (Affine.eval J.val)) (by rw [List.length_map, hlen])
    refine (hsub c.1 (hsb.concls c hc).1).mpr (hK ?_ ?_ c hc ?_)
    · intro v hv
      obtain ⟨t, hvt⟩ := exists_mem_zip s.vars ts hlen hv
      have hlo : (v.lo.bind (substGet σ) - t).eval J2.val ≤ 0 :=
        hprem _ (List.mem_append_left _ (List.mem_append_left _ (rangeLits_lo hvt)))
      refine ⟨?_, fun e he => ?_⟩
      · rw [Affine.sub_def, Affine.eval_sub, hbind v.lo (hsb.vars v hv).2.1, hfr v t hvt] at hlo
        omega
      · have hhi : (t - e.bind (substGet σ) + 1).eval J2.val ≤ 0 :=
          hprem _ (List.mem_append_left _ (List.mem_append_left _ (rangeLits_hi hvt he)))
        rw [Affine.add_def, Affine.eval_add, Affine.sub_def, Affine.eval_sub,
          hbind e ((hsb.vars v hv).2.2 e he), hfr v t hvt, Affine.one_def, Affine.eval_ofConst] at hhi
        omega
    · intro g hg
      exact (hsub g (hsb.guards g hg)).mp
        (hprem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hg))))
    · intro d hd
      exact (hsub d ((hsb.concls c hc).2 d hd)).mp
        (hprem _ (List.mem_append_right _ (List.mem_map_of_mem hd)))

/-! ## Step 1: a round of instances -/

theorem mem_tuples : ∀ (vss : List (List Affine)) (ts : List Affine), ts ∈ tuples vss →
    ts.length = vss.length ∧ ∀ t ∈ ts, ∃ vs ∈ vss, t ∈ vs
  | [], ts, h => by
    have h' : ts = [] := by simpa [tuples] using h
    subst h'
    exact ⟨rfl, fun t ht => by simp at ht⟩
  | vs :: rest, ts, h => by
    rw [show tuples (vs :: rest) = vs.flatMap (fun v => (tuples rest).map (v :: ·)) from
      (foldl_app _ vs []).trans (List.nil_append _)] at h
    obtain ⟨v, hv, hts⟩ := List.mem_flatMap.mp h
    obtain ⟨ts', hts', rfl⟩ := List.mem_map.mp hts
    obtain ⟨hl, hm⟩ := mem_tuples rest ts' hts'
    refine ⟨by simp [hl], fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with ht | ht
    · refine ⟨vs, List.mem_cons_self, ?_⟩
      rw [ht]
      exact hv
    · obtain ⟨vs', hvs', ht'⟩ := hm t ht
      exact ⟨vs', List.mem_cons_of_mem _ hvs', ht'⟩

/-- The values a literal compares a family's value with name only the
literal's atoms and the value. -/
theorem familyValues_atoms {P : Atom → Prop} {a : Atom} (ha : P a) {ls : List Lit}
    (hls : ∀ l ∈ ls, ∀ b ∈ l.atoms, P b) : ∀ t ∈ familyValues a ls, ∀ b ∈ t.atoms, P b := by
  intro t ht
  unfold familyValues at ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨e, he, hte⟩ := List.mem_filterMap.mp ht
  have hl' := hls l hl
  have hea : ∀ b ∈ e.atoms, P b := by
    cases l <;> simp at he
    all_goals first
      | (subst he; exact hl')
      | (obtain ⟨m, _, rfl⟩ := he; exact ap_sub hl' (ap_ofConst m))
  try dsimp only at hte
  split at hte
  · simp only [Option.some.injEq] at hte
    subst hte
    exact ap_scale _ (ap_sub hea (ap_term _ ha))
  · simp at hte

theorem matchAt_atoms {P : Atom → Prop} {s : Schema} {t : Read} {k : Nat} {r : Read}
    {e : Affine} (h : matchAt s t k r = some e) (hr : ∀ a ∈ pathAtoms r.path, P a) :
    ∀ b ∈ e.atoms, P b := by
  unfold matchAt at h
  try dsimp only at h
  split at h
  · split at h
    · next e' he' =>
      simp only [Option.some.injEq] at h
      subst h
      intro b hb
      exact hr b (sub_mem_pathAtoms (mem_of_getElem? _ _ _ he') hb)
    · simp at h
  · simp at h

/-- The values the reads select for a bound variable name only the atoms of
the reads' subscripts. -/
theorem triggerValues_atoms {P : Atom → Prop} {s : Schema} {x : Atom} {reads : List Read}
    (hrd : ∀ r ∈ reads, ∀ a ∈ pathAtoms r.path, P a) :
    ∀ t ∈ triggerValues s x reads, ∀ b ∈ t.atoms, P b := by
  unfold triggerValues
  refine foldl_all (Q := fun t : Affine => ∀ b ∈ t.atoms, P b) ?_ _ _ (fun b hb => by simp at hb)
  intro acc t hacc b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hacc b hb
  · refine foldl_all (Q := fun t : Affine => ∀ b ∈ t.atoms, P b) ?_ _ _ (fun b hb => by simp at hb) b hb
    intro acc2 k hacc2 c hc
    try dsimp only at hc
    split at hc
    · split at hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact hacc2 c hc
        · obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hc
          exact matchAt_atoms hm (hrd r hr)
      · exact hacc2 c hc
    · exact hacc2 c hc

/-- The values the reads select through the places of a fact's unchanged
atoms name only the atoms of the reads' subscripts. -/
theorem sideValues_atoms {P : Atom → Prop} {s : Schema} {x : Atom} {reads : List Read}
    (hrd : ∀ r ∈ reads, ∀ a ∈ pathAtoms r.path, P a) :
    ∀ t ∈ sideValues s x reads, ∀ b ∈ t.atoms, P b := by
  intro t ht
  unfold sideValues at ht
  obtain ⟨side, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨k, _, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  · split at ht
    · obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp ht
      refine matchAt_atoms hm (fun a ha => ?_)
      rw [pathAtoms_eq] at ha
      obtain ⟨step, hs, has⟩ := List.mem_flatMap.mp ha
      exact hrd r hr a (mem_pathAtoms (List.mem_of_mem_take hs) has)
    · simp at ht
  · simp at ht

/-- An implication that names atoms below `n` and holds at `J`. -/
def Asserts (n : Nat) (J : Interp) (i : Impl) : Prop :=
  (LB n (i.cond ++ i.prem) ∧ ∀ a ∈ i.concl.atoms, a < n) ∧
    ((∀ q ∈ i.cond ++ i.prem, q.holds J) → i.concl.holds J)

theorem Asserts.ext {n m : Nat} {J J' : Interp} {i : Impl} (h : Asserts n J i) (hA : Agree n J J')
    (hm : n ≤ m) : Asserts m J' i := by
  obtain ⟨⟨hp, hc⟩, hh⟩ := h
  refine ⟨⟨hp.mono hm, fun a ha => Nat.lt_of_lt_of_le (hc a ha) hm⟩, fun hq => ?_⟩
  exact (holds_agree hA hc).mpr (hh (fun q hqm => (holds_agree hA (hp q hqm)).mp (hq q hqm)))

/-- A round of instances keeps the state fresh and true at an extended
valuation, and each instance it forms names atoms below the next atom and
holds there. -/
theorem instRound_ext {p : Problem} {I : Interp} {schemas : List Schema}
    (hok : ∀ s ∈ schemas, SchemaOK p I s) {st : St} {J : Interp} (h : Inv p I st J)
    {reads : List Read} (hrd : ∀ r ∈ reads, ∀ a ∈ pathAtoms r.path, a < st.next)
    {ls : List Lit} (hls : LB st.next ls) {st' : St} {new : List (Nat × Impl)}
    (hround : instRound schemas st reads ls = (st', new)) :
    ∃ J', Ext st J st' J' ∧ ∀ i ∈ new, Asserts st'.next J' i.2 := by
  have key : (fun acc : St × List (Nat × Impl) => ∃ J', Ext st J acc.1 J' ∧
      ∀ i ∈ acc.2, Asserts acc.1.next J' i.2)
      (instRound schemas st reads ls) := by
    unfold instRound
    refine foldl_inv (Q := fun acc : St × List (Nat × Impl) => ∃ J', Ext st J acc.1 J' ∧
        ∀ i ∈ acc.2, Asserts acc.1.next J' i.2)
      (R := fun ix : Nat × Schema => ix.2 ∈ schemas) ?_ _
      (fun ix hix => (mem_of_mem_zip _ _ hix).2) _ ⟨J, Ext.refl h.good, fun i hi => by simp at hi⟩
    intro acc ix hix hacc
    try dsimp only
    obtain ⟨hs, hsb, _⟩ := hok ix.2 hix
    refine foldl_inv (Q := fun acc : St × List (Nat × Impl) => ∃ J', Ext st J acc.1 J' ∧
        ∀ i ∈ acc.2, Asserts acc.1.next J' i.2)
      (R := fun ts : List Affine => ts.length = ix.2.vars.length ∧ ∀ t ∈ ts, ∀ a ∈ t.atoms, a < st.next)
      ?_ _ ?_ _ hacc
    · intro acc' ts hts hacc'
      obtain ⟨J1, hE1, hb1⟩ := hacc'
      try dsimp only
      split
      · exact ⟨J1, hE1, hb1⟩
      · rcases hin : instantiate acc'.1 ix.2 ts with ⟨new, st1⟩
        try dsimp only
        obtain ⟨J2, hE2, hnew⟩ := instantiate_ext (hok ix.2 hix) (h.ext hE1) hts.1
          (fun t ht a ha => Nat.lt_of_lt_of_le (hts.2 t ht a ha) hE1.le) hin
        refine ⟨J2, hE1.trans (hE2.trans (Ext.same (Good.addInsts hE2.good new _ _
          (fun i hi => (hnew i hi).1) (fun i hi => (hnew i hi).2)) rfl)), ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact (hb1 i hi).ext hE2.agree hE2.le
        · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
          exact hnew i' hi'
    · intro ts hts
      obtain ⟨hl, hm⟩ := mem_tuples _ ts hts
      refine ⟨by rw [hl, List.length_map], fun t ht => ?_⟩
      obtain ⟨vs, hvs, htv⟩ := hm t ht
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hvs
      have htv' := mem_dedup htv
      cases hf : ix.2.family with
      | some a =>
        rw [hf] at htv'
        exact familyValues_atoms (P := (· < st.next))
          (Nat.lt_of_lt_of_le (hsb.family a hf) h.le) hls t htv'
      | none =>
        rw [hf] at htv'
        rcases List.mem_append.mp htv' with htv' | htv'
        · exact triggerValues_atoms (P := (· < st.next)) hrd t htv'
        · exact sideValues_atoms (P := (· < st.next)) hrd t htv'
  rw [hround] at key
  exact key

/-! ## Step 1: the instances below an unchanged atom -/

theorem restBelow_atoms {P : Atom → Prop} {side : Nat × List Step} {r : Read} {q : List Step}
    (h : restBelow side r = some q) (hr : ∀ a ∈ pathAtoms r.path, P a) :
    ∀ a ∈ pathAtoms q, P a := by
  unfold restBelow at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact pathAtoms_drop _ hr
  · simp at h

/-- The two versions' reads along a path below an unchanged atom that holds
are one value, so the instance there holds. -/
theorem belowStep_ext {st : St} {J : Interp} {reads : List Read}
    (hrd : ∀ r ∈ reads, ∀ a ∈ pathAtoms r.path, a < st.next) {f : Nat × Impl}
    (hf : Asserts st.next J f.2) (acc : St × List (Nat × Impl))
    (hacc : ∃ J', Ext st J acc.1 J' ∧ ∀ i ∈ acc.2, Asserts acc.1.next J' i.2) :
    ∃ J', Ext st J (belowStep reads acc f).1 J' ∧
      ∀ i ∈ (belowStep reads acc f).2, Asserts (belowStep reads acc f).1.next J' i.2 := by
  unfold belowStep
  split
  · next v p v' p' hc =>
    refine foldl_inv (Q := fun acc : St × List (Nat × Impl) => ∃ J', Ext st J acc.1 J' ∧
        ∀ i ∈ acc.2, Asserts acc.1.next J' i.2)
      (R := fun q : List Step => ∀ a ∈ pathAtoms q, a < st.next) ?_ _ ?_ _ hacc
    · intro acc' q hq hacc'
      obtain ⟨J1, hE1, hb1⟩ := hacc'
      try dsimp only
      split
      · exact ⟨J1, hE1, hb1⟩
      · have hatoms : ∀ a ∈ pathAtoms p ++ pathAtoms p', a < st.next := by
          have h := hf.1.2
          rw [hc] at h
          exact h
        have hpq : ∀ a ∈ pathAtoms (p ++ q), a < st.next := by
          rw [pathAtoms_append]
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hatoms a (List.mem_append_left _ ha)
          · exact hq a ha
        have hpq' : ∀ a ∈ pathAtoms (p' ++ q), a < st.next := by
          rw [pathAtoms_append]
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hatoms a (List.mem_append_right _ ha)
          · exact hq a ha
        rcases hr1 : acc'.1.register v (p ++ q) with ⟨a, st1⟩
        try dsimp only
        rcases hr2 : st1.register v' (p' ++ q) with ⟨b, st2⟩
        try dsimp only
        obtain ⟨J2, hE2, ha, hJa⟩ := register_ext hE1.good
          (fun x hx => Nat.lt_of_lt_of_le (hpq x hx) hE1.le) hr1
        have hE12 := hE1.trans hE2
        obtain ⟨J3, hE3, hb, hJb⟩ := register_ext hE2.good
          (fun x hx => Nat.lt_of_lt_of_le (hpq' x hx) hE12.le) hr2
        have hE123 := hE12.trans hE3
        have hf3 := hf.ext hE123.agree hE123.le
        have hval : J3.val a = J3.mem v ((p ++ q).map (Step.val J3.val)) := by
          rw [hE3.agree.val a ha, hJa, hE3.agree.mem,
            path_agree hE3.agree (fun x hx => Nat.lt_of_lt_of_le (hpq x hx) hE12.le)]
        have hnew : Asserts st2.next J3 ⟨f.2.prem, .eq (Affine.var a - Affine.var b), f.2.cond⟩ := by
          refine ⟨⟨hf3.1.1, ap_sub (P := (· < st2.next))
            (ap_var (Nat.lt_of_lt_of_le ha hE3.le)) (ap_var hb)⟩, fun hprem => ?_⟩
          have hs := hf3.2 hprem
          rw [hc] at hs
          have hq' := hs.mpr rfl (q.map (Step.val J3.val))
          show (Affine.var a - Affine.var b).eval J3.val = 0
          rw [eval_var_sub_var, hval, hJb, List.map_append, List.map_append, hq']
          omega
        refine ⟨J3, hE123.trans (Ext.same (Good.addInsts hE3.good
          [⟨f.2.prem, .eq (Affine.var a - Affine.var b), f.2.cond⟩] _ _
          (fun i hi => by rw [List.mem_singleton] at hi; subst hi; exact hnew.1)
          (fun i hi => by rw [List.mem_singleton] at hi; subst hi; exact hnew.2)) rfl), ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact ((hb1 i hi).ext hE2.agree hE2.le).ext hE3.agree hE3.le
        · rw [List.mem_singleton] at hi
          subst hi
          exact hnew
    · intro q hq
      rcases List.mem_append.mp (mem_dedup hq) with hq | hq
      · obtain ⟨r, hr, hrq⟩ := List.mem_filterMap.mp hq
        exact restBelow_atoms (P := (· < st.next)) hrq (hrd r hr)
      · obtain ⟨r, hr, hrq⟩ := List.mem_filterMap.mp hq
        exact restBelow_atoms (P := (· < st.next)) hrq (hrd r hr)
  · exact hacc

/-- A round of the instances below unchanged atoms that hold keeps the state
fresh and true at an extended valuation. -/
theorem belowRound_ext {froms : List (Nat × Impl)} {st : St} {J : Interp} (h : Good st J)
    (hf : ∀ f ∈ froms, Asserts st.next J f.2) {reads : List Read}
    (hrd : ∀ r ∈ reads, ∀ a ∈ pathAtoms r.path, a < st.next) {st' : St} {new : List (Nat × Impl)}
    (hround : belowRound froms st reads = (st', new)) :
    ∃ J', Ext st J st' J' ∧ ∀ i ∈ new, Asserts st'.next J' i.2 := by
  have key : (fun acc : St × List (Nat × Impl) => ∃ J', Ext st J acc.1 J' ∧
      ∀ i ∈ acc.2, Asserts acc.1.next J' i.2) (belowRound froms st reads) := by
    unfold belowRound
    exact foldl_inv (Q := fun acc : St × List (Nat × Impl) => ∃ J', Ext st J acc.1 J' ∧
        ∀ i ∈ acc.2, Asserts acc.1.next J' i.2)
      (R := fun f : Nat × Impl => Asserts st.next J f.2)
      (fun acc f hfa hacc => belowStep_ext hrd hfa acc hacc) froms hf _
      ⟨J, Ext.refl h, fun i hi => by simp at hi⟩
  rw [hround] at key
  exact key

/-- The problem's own facts hold at every valuation that extends one that
makes the problem true. -/
theorem statedImpls_hold {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    (n : Nat) : ∀ f ∈ statedImpls p n, Asserts p.next I f.2 := by
  intro f hf
  unfold statedImpls at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hg' := (mem_of_mem_zip _ _ hg).2
  refine ⟨⟨?_, facts_concl_lt hW hg'⟩, ?_⟩
  · show LB p.next (g.2.1 ++ [])
    rw [List.append_nil]
    exact facts_cond_lt hW hg'
  · show (∀ q ∈ g.2.1 ++ [], q.holds I) → g.2.2.holds I
    rw [List.append_nil]
    exact hM.facts g.2 hg'

/-! ## The obligation's negation -/

theorem Good.bump {st : St} {J J' : Interp} (h : Good st J) (m : Nat) (hm : st.next ≤ m)
    (hA : Agree st.next J J') : Good { st with next := m } J' := by
  have hB := h.bnd.mono hm
  have hH : st.Holds J' := holds_of_agree h.bnd hA h.holds
  exact ⟨⟨hB.reads, hB.lits, hB.impls, hB.defs, hB.choices⟩, hH⟩

/-- The valuation with the atoms `base`, `base + 1`, … given the values `xs`. -/
def updRange (J : Interp) (base : Nat) (xs : List Int) : Interp :=
  { J with val := fun a => if base ≤ a ∧ a < base + xs.length then nth xs (a - base) else J.val a }

theorem agree_updRange (J : Interp) (base : Nat) (xs : List Int) :
    Agree base J (updRange J base xs) := by
  refine ⟨fun a ha => ?_, rfl, rfl⟩
  show (if base ≤ a ∧ a < base + xs.length then nth xs (a - base) else J.val a) = J.val a
  rw [ite_eq_right (fun hc => Nat.not_le.mpr ha hc.1)]

theorem updRange_at (J : Interp) (base : Nat) (xs : List Int) {i : Nat} (hi : i < xs.length) :
    (updRange J base xs).val (base + i) = nth xs i := by
  show (if base ≤ base + i ∧ base + i < base + xs.length then nth xs (base + i - base)
    else J.val (base + i)) = nth xs i
  rw [ite_eq_left ⟨Nat.le_add_right base i, Nat.add_lt_add_left hi base⟩, Nat.add_sub_cancel_left]

theorem fresh_eval (J : Interp) (base : Nat) (xs : List Int) :
    ((List.range xs.length).map (fun i => Affine.var (base + i))).map
      (Affine.eval (updRange J base xs).val) = xs := by
  refine Eq.trans ?_ (range_map_nth xs)
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  show (Affine.var (base + i)).eval (updRange J base xs).val = nth xs i
  rw [Affine.eval_var, updRange_at J base xs (List.mem_range.mp hi)]

theorem bandAll_atoms {P : Atom → Prop} :
    ∀ (ls : List Lit), (∀ l ∈ ls, ∀ a ∈ l.atoms, P a) → ∀ a ∈ (bandAll ls).atoms, P a
  | [], _ => ap_zero
  | [l], h => h l List.mem_cons_self
  | l :: m :: rest, h => by
    intro a ha
    change a ∈ l.atoms ++ (bandAll (m :: rest)).atoms at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h l List.mem_cons_self a ha
    · exact bandAll_atoms (m :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx)) a ha

theorem borAll_atoms {P : Atom → Prop} :
    ∀ (ls : List Lit), (∀ l ∈ ls, ∀ a ∈ l.atoms, P a) → ∀ a ∈ (borAll ls).atoms, P a
  | [], _ => ap_one
  | [l], h => h l List.mem_cons_self
  | l :: m :: rest, h => by
    intro a ha
    change a ∈ l.atoms ++ (borAll (m :: rest)).atoms at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h l List.mem_cons_self a ha
    · exact borAll_atoms (m :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx)) a ha

/-- The negation of an owed range clause that fails holds at the valuation
that gives its bound variables a tuple at which the clause fails [reading
(c)]. -/
theorem goalNeg_ext {p : Problem} {I : Interp} {s : Schema} (hsb : SB p.next s)
    (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) (hneg : ¬ s.holds I)
    {st : St} {J : Interp} (h : Inv p I st J) {gl : List Lit} {gs : List Schema} {st' : St}
    (hg : goalLits st (.clause s) .negated = (gl, gs, st')) :
    ∃ J', Ext st J st' J' ∧ LB st'.next gl ∧ (∀ l ∈ gl, l.holds J') ∧ gs = [] := by
  obtain ⟨xs, hlen, hfail⟩ : ∃ xs : List Int, xs.length = s.vars.length ∧ ¬ s.holdsAt I xs := by
    apply Classical.byContradiction
    intro hno
    apply hneg
    intro _ xs hxs
    exact Classical.byContradiction (fun hf => hno ⟨xs, hxs, hf⟩)
  have hrng : ∀ v ∈ s.vars, v.lo.eval (s.atTuple I xs).val ≤ (s.atTuple I xs).val v.atom ∧
      ∀ hi, v.hi = some hi → (s.atTuple I xs).val v.atom < hi.eval (s.atTuple I xs).val :=
    Classical.byContradiction (fun hn => hfail (fun h1 => absurd h1 hn))
  have hgrd : ∀ g ∈ s.guards, g.holds (s.atTuple I xs) :=
    Classical.byContradiction (fun hn => hfail (fun _ h2 => absurd h2 hn))
  have hcon : ∃ c ∈ s.concls, (∀ d ∈ c.2, d.holds (s.atTuple I xs)) ∧
      ¬ c.1.holds (s.atTuple I xs) :=
    Classical.byContradiction (fun hn => hfail (fun _ _ c hc hd =>
      Classical.byContradiction (fun hcn => hn ⟨c, hc, hd, hcn⟩)))
  obtain ⟨c, hc, hcd, hcc⟩ := hcon
  have hndr : (s.reads.map (·.atom)).Nodup := (List.nodup_append.mp hnd).2.1
  have hsr : ∀ r ∈ s.reads, ∀ a ∈ pathAtoms r.path, a < p.next := fun r hr => (hsb.reads r hr).2
  have hE1 : Ext st J { st with next := st.next + s.vars.length } (updRange J st.next xs) :=
    ⟨Good.bump h.good _ (Nat.le_add_right _ _) (agree_updRange J st.next xs),
      agree_updRange J st.next xs, Nat.le_add_right _ _⟩
  have h1 := h.ext hE1
  have hfresh : ∀ t ∈ (List.range s.vars.length).map (fun i => Affine.var (st.next + i)),
      ∀ a ∈ t.atoms, a < st.next + s.vars.length := by
    intro t ht a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hai : a = st.next + i := by simpa [Affine.var, Affine.atoms] using ha
    rw [hai]
    exact Nat.add_lt_add_left (List.mem_range.mp hi) _
  have hxs : ((List.range s.vars.length).map (fun i => Affine.var (st.next + i))).map
      (Affine.eval (updRange J st.next xs).val) = xs := by
    rw [← hlen]
    exact fresh_eval J st.next xs
  have key := bindSchema_ext (s := s) hndr hsr h1 hfresh
  rw [hxs] at key
  unfold goalLits at hg
  try dsimp only at hg
  rcases hbs : bindSchema { st with next := st.next + s.vars.length } s
    ((List.range s.vars.length).map (fun i => Affine.var (st.next + i))) with ⟨σ, st1⟩
  simp only [hbs] at key hg
  simp only [Prod.mk.injEq] at hg
  obtain ⟨hgl, hgs, hst⟩ := hg
  obtain ⟨J2, hE2, hσb, hv⟩ := key
  have hI2 := h1.ext hE2
  have hlt2 : ∀ a, a < p.next → a < st1.next := fun a ha => Nat.lt_of_lt_of_le ha hI2.le
  have hsub : ∀ l : Lit, (∀ a ∈ l.atoms, a < p.next) →
      ((l.subst σ).holds J2 ↔ l.holds (s.atTuple I xs)) :=
    fun l hl => subst_holds_iff (σ := σ) (K := s.atTuple I xs) hI2.agree.dom hI2.agree.mem hl hv
  have hsubb : ∀ l : Lit, (∀ a ∈ l.atoms, a < p.next) → ∀ a ∈ (l.subst σ).atoms, a < st1.next :=
    fun l hl => subst_atoms hσb (fun a ha => hlt2 a (hl a ha))
  have hbind : ∀ e : Affine, (∀ a ∈ e.atoms, a < p.next) →
      (e.bind (substGet σ)).eval J2.val = e.eval (s.atTuple I xs).val := by
    intro e he
    rw [Affine.eval_bind]
    exact eval_congr (fun a ha => hv a (he a ha))
  have hfr : ∀ v t, (v, t) ∈ s.vars.zip ((List.range s.vars.length).map
      (fun i => Affine.var (st.next + i))) → t.eval J2.val = (s.atTuple I xs).val v.atom := by
    intro v t hvt
    rw [eval_agree hE2.agree (hfresh t (mem_of_mem_zip _ _ hvt).2)]
    have hat := atTuple_var I (updRange J st.next xs).val hnd hvt
    rw [hxs] at hat
    exact hat.symm
  rw [← hgl, ← hst]
  refine ⟨J2, hE1.trans hE2, ?_, ?_, hgs.symm⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact rangeLits_lb hσb
          (fun v hv => ⟨fun a ha => hlt2 a ((hsb.vars v hv).2.1 a ha),
            fun e he a ha => hlt2 a ((hsb.vars v hv).2.2 e he a ha)⟩)
          (fun t ht a ha => Nat.lt_of_lt_of_le (hfresh t ht a ha) hE2.le) l hl
      · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hl
        exact hsubb g (hsb.guards g hg')
    · rw [List.mem_singleton] at hl
      subst hl
      refine borAll_atoms _ (fun m hm => ?_)
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
      refine bandAll_atoms _ (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        exact hsubb d ((hsb.concls c' hc').2 d hd)
      · rw [List.mem_singleton] at hx
        subst hx
        exact neg_atoms _ (hsubb c'.1 (hsb.concls c' hc').1)
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · unfold rangeLits at hl
        rcases mem_foldl_app2 _ _ _ [] l hl with hl | ⟨⟨v, t⟩, hvt, hl | hl⟩
        · simp at hl
        · simp only [List.mem_singleton] at hl
          subst hl
          have hv' := (mem_of_mem_zip _ _ hvt).1
          obtain ⟨hlo, -⟩ := hrng v hv'
          show (v.lo.bind (substGet σ) - t).eval J2.val ≤ 0
          rw [Affine.sub_def, Affine.eval_sub, hbind v.lo (hsb.vars v hv').2.1, hfr v t hvt]
          omega
        · try dsimp only at hl
          have hv' := (mem_of_mem_zip _ _ hvt).1
          cases hh : v.hi with
          | none =>
            rw [hh] at hl
            simp at hl
          | some e =>
            simp only [hh, List.mem_singleton] at hl
            subst hl
            obtain ⟨-, hhi⟩ := hrng v hv'
            have he := hhi e hh
            show (t - e.bind (substGet σ) + 1).eval J2.val ≤ 0
            rw [Affine.add_def, Affine.eval_add, Affine.sub_def, Affine.eval_sub,
              hbind e ((hsb.vars v hv').2.2 e hh), hfr v t hvt, Affine.one_def, Affine.eval_ofConst]
            omega
      · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hl
        exact (hsub g (hsb.guards g hg')).mpr (hgrd g hg')
    · rw [List.mem_singleton] at hl
      subst hl
      refine holds_borAll _ ⟨_, List.mem_map_of_mem hc, ?_⟩
      refine holds_bandAll _ (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        exact (hsub d ((hsb.concls c hc).2 d hd)).mpr (hcd d hd)
      · rw [List.mem_singleton] at hx
        subst hx
        exact (Lit.holds_neg J2 _).mpr (fun h' => hcc ((hsub c.1 (hsb.concls c hc).1).mp h'))

theorem goal_schema_nodup {p : Problem} (hW : p.WellFormed) {s : Schema}
    (hg : p.goal = .clause s) : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup := by
  apply hW.2.1
  unfold Problem.allSchemas
  rw [hg]
  exact List.mem_append_right _ (List.mem_singleton_self s)

/-- The obligation, as its use puts it into the problem, holds at an extended
valuation, and the range facts it adds may be instantiated. -/
theorem goalLits_ext {p : Problem} {I : Interp} (hW : p.WellFormed) {u : Use}
    (hU : Use.Holds u p.goal I) {st : St} {J : Interp} (h : Inv p I st J) :
    ∃ J', Ext st J (goalLits st p.goal u).2.2 J' ∧
      LB (goalLits st p.goal u).2.2.next (goalLits st p.goal u).1 ∧
      (∀ l ∈ (goalLits st p.goal u).1, l.holds J') ∧
      ∀ s ∈ (goalLits st p.goal u).2.1, SchemaOK p I s := by
  cases hg : p.goal with
  | rel l =>
    rw [hg] at hU
    have hl : ∀ a ∈ l.atoms, a < p.next := goal_rel_lt hW hg
    cases u with
    | negated =>
      refine ⟨J, Ext.refl h.good, ?_, ?_, fun s hs => by simp [goalLits] at hs⟩
      · intro m hm a ha
        simp only [goalLits, List.mem_singleton] at hm
        subst hm
        exact Nat.lt_of_lt_of_le (neg_atoms l hl a ha) h.le
      · intro m hm
        simp only [goalLits, List.mem_singleton] at hm
        subst hm
        exact (Lit.holds_neg J l).mpr (fun hJ => hU ((holds_agree h.agree hl).mp hJ))
    | asserted =>
      refine ⟨J, Ext.refl h.good, ?_, ?_, fun s hs => by simp [goalLits] at hs⟩
      · intro m hm a ha
        simp only [goalLits, List.mem_singleton] at hm
        subst hm
        exact Nat.lt_of_lt_of_le (hl a ha) h.le
      · intro m hm
        simp only [goalLits, List.mem_singleton] at hm
        subst hm
        exact (holds_agree h.agree hl).mpr hU
    | absent =>
      exact ⟨J, Ext.refl h.good, fun m hm => by simp [goalLits] at hm,
        fun m hm => by simp [goalLits] at hm, fun s hs => by simp [goalLits] at hs⟩
  | clause s =>
    rw [hg] at hU
    cases u with
    | negated =>
      rcases hgl : goalLits st (Goal.clause s) Use.negated with ⟨gl, gs, st'⟩
      obtain ⟨J', hE, hb, hh, hgs⟩ := goalNeg_ext (goal_clause_sb hW hg) (goal_schema_nodup hW hg)
        hU h hgl
      subst hgs
      exact ⟨J', hE, hb, hh, fun s hs => by simp at hs⟩
    | asserted =>
      refine ⟨J, Ext.refl h.good, fun m hm => by simp [goalLits] at hm,
        fun m hm => by simp [goalLits] at hm, ?_⟩
      intro s' hs'
      simp only [goalLits, List.mem_singleton] at hs'
      subst hs'
      exact ⟨hU, goal_clause_sb hW hg, goal_schema_nodup hW hg⟩
    | absent =>
      exact ⟨J, Ext.refl h.good, fun m hm => by simp [goalLits] at hm,
        fun m hm => by simp [goalLits] at hm, fun s hs => by simp [goalLits] at hs⟩

/-! ## The problem before steps 1 and 2 -/

/-- The problem's state before the obligation is added, as `St.init` forms
it. -/
def baseSt (p : Problem) : St := {
    reads := p.reads, next := p.next,
    lits := p.facts.filterMap (fun f => if f.1.isEmpty then some f.2 else none),
    bounds := p.bounds ++ rangeBounds p.ranges,
    facts := p.facts.filterMap (fun f => if f.1.isEmpty then none else some ⟨[], f.2, f.1⟩),
    insts := [], defs := [], choices := [], seen := [], formed := [] }

theorem mem_lits_base {p : Problem} {l : Lit}
    (h : l ∈ p.facts.filterMap (fun f => if f.1.isEmpty then some f.2 else none)) :
    ∃ f ∈ p.facts, f.1 = [] ∧ f.2 = l := by
  obtain ⟨f, hf, hfl⟩ := List.mem_filterMap.mp h
  refine ⟨f, hf, ?_⟩
  cases h1 : f.1 with
  | nil =>
    simp [h1] at hfl
    exact ⟨rfl, hfl⟩
  | cons x xs => simp [h1] at hfl

theorem mem_facts_base {p : Problem} {i : Impl}
    (h : i ∈ p.facts.filterMap (fun f => if f.1.isEmpty then none else some ⟨[], f.2, f.1⟩)) :
    ∃ f ∈ p.facts, i.cond = f.1 ∧ i.prem = [] ∧ i.concl = f.2 := by
  obtain ⟨f, hf, hfi⟩ := List.mem_filterMap.mp h
  refine ⟨f, hf, ?_⟩
  cases h1 : f.1 with
  | nil => simp [h1] at hfi
  | cons x xs =>
    simp [h1] at hfi
    subst hfi
    exact ⟨rfl, rfl, rfl⟩

theorem mem_rangeBounds {rs : List (Atom × Int × Int)} {l : Lit} (h : l ∈ rangeBounds rs) :
    ∃ r ∈ rs, l = Lit.le (Affine.ofConst r.2.1 - Affine.var r.1) ∨
      l = Lit.le (Affine.var r.1 - Affine.ofConst r.2.2) := by
  unfold rangeBounds at h
  rw [foldl_app, List.nil_append] at h
  obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp h
  exact ⟨r, hr, by simpa using hl⟩

theorem base_inv {p : Problem} {I : Interp} (hW : p.WellFormed) (hM : Model p I) :
    Inv p I (baseSt p) I := by
  refine ⟨⟨⟨fun r hr => reads_lt hW hr, ?_, ?_, fun d hd => by simp [baseSt] at hd,
    fun c hc => by simp [baseSt] at hc⟩, ⟨hM.reads, ?_, ?_, fun d hd => by simp [baseSt] at hd,
    fun c hc => by simp [baseSt] at hc⟩⟩, Nat.le_refl _, Agree.refl _ _⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨f, hf, -, rfl⟩ := mem_lits_base hl
      exact facts_concl_lt hW hf
    · rcases List.mem_append.mp hl with hl | hl
      · exact bounds_lt hW l hl
      · obtain ⟨r, hr, rfl | rfl⟩ := mem_rangeBounds hl
        · exact ap_sub (P := (· < p.next)) (ap_ofConst _) (ap_var (ranges_lt hW hr))
        · exact ap_sub (P := (· < p.next)) (ap_var (ranges_lt hW hr)) (ap_ofConst _)
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨f, hf, hcd, hp, hc⟩ := mem_facts_base hi
      rw [hcd, hp, hc, List.append_nil]
      exact ⟨facts_cond_lt hW hf, facts_concl_lt hW hf⟩
    · simp [baseSt] at hi
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨f, hf, h1, rfl⟩ := mem_lits_base hl
      exact hM.facts f hf (by rw [h1]; intro c hc; simp at hc)
    · rcases List.mem_append.mp hl with hl | hl
      · exact hM.bounds l hl
      · obtain ⟨r, hr, rfl | rfl⟩ := mem_rangeBounds hl
        · show (Affine.ofConst r.2.1 - Affine.var r.1).eval I.val ≤ 0
          rw [Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst, Affine.eval_var]
          have := (hM.ranges r hr).1
          omega
        · show (Affine.var r.1 - Affine.ofConst r.2.2).eval I.val ≤ 0
          rw [Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst, Affine.eval_var]
          have := (hM.ranges r hr).2
          omega
  · intro i hi hprem
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨f, hf, hcd, -, hc⟩ := mem_facts_base hi
      rw [hc]
      exact hM.facts f hf (by rw [← hcd]; exact fun q hq => hprem q (List.mem_append_left _ hq))
    · simp [baseSt] at hi

theorem init_eq (p : Problem) (u : Use) :
    St.init p u = ({ (goalLits (baseSt p) p.goal u).2.2 with
      lits := (goalLits (baseSt p) p.goal u).2.2.lits ++ (goalLits (baseSt p) p.goal u).1 },
      p.schemas ++ (goalLits (baseSt p) p.goal u).2.1) := rfl

theorem Good.addLits {st : St} {J : Interp} (h : Good st J) (ls : List Lit) (hb : LB st.next ls)
    (hh : ∀ l ∈ ls, l.holds J) : Good { st with lits := st.lits ++ ls } J := by
  obtain ⟨⟨br, bl, bi, bd, bc⟩, ⟨hr, hl, hi, hd, hc⟩⟩ := h
  refine ⟨⟨br, ?_, bi, bd, bc⟩, ⟨hr, ?_, hi, hd, hc⟩⟩
  · intro l hl'
    rcases List.mem_append.mp hl' with hl' | hl'
    · rcases List.mem_append.mp hl' with hl' | hl'
      · exact bl l (List.mem_append_left _ hl')
      · exact hb l hl'
    · exact bl l (List.mem_append_right _ hl')
  · intro l hl'
    rcases List.mem_append.mp hl' with hl' | hl'
    · rcases List.mem_append.mp hl' with hl' | hl'
      · exact hl l (List.mem_append_left _ hl')
      · exact hh l hl'
    · exact hl l (List.mem_append_right _ hl')

/-- The problem before steps 1 and 2 is fresh and true at an extended
valuation, and each of its range facts may be instantiated. -/
theorem init_ext {p : Problem} {u : Use} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hU : Use.Holds u p.goal I) {st0 : St} {schemas : List Schema}
    (hinit : St.init p u = (st0, schemas)) :
    ∃ J0, Inv p I st0 J0 ∧ ∀ s ∈ schemas, SchemaOK p I s := by
  rw [init_eq] at hinit
  simp only [Prod.mk.injEq] at hinit
  obtain ⟨hst, hsch⟩ := hinit
  have hb := base_inv hW hM
  obtain ⟨J', hE, hlb, hlh, hok⟩ := goalLits_ext hW hU hb
  refine ⟨J', ?_, ?_⟩
  · rw [← hst]
    have hI := hb.ext hE
    exact ⟨Good.addLits hE.good _ hlb hlh, hI.le, hI.agree⟩
  · rw [← hsch]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨hM.schemas s hs, schemas_sb hW hs, hW.2.1 s (List.mem_append_left _ hs)⟩
    · exact hok s hs

/-! ## Steps 1 and 2 -/

theorem implLits_lb {n : Nat} {ims : List Impl}
    (h : ∀ i ∈ ims, LB n (i.cond ++ i.prem) ∧ ∀ a ∈ i.concl.atoms, a < n) :
    LB n (implLits ims) := by
  intro l hl
  unfold implLits at hl
  obtain ⟨m, hm, hlm⟩ := List.mem_flatMap.mp hl
  obtain ⟨i, hi, hmi⟩ := List.mem_flatMap.mp hm
  have hmb : ∀ a ∈ m.atoms, a < n := by
    rcases List.mem_append.mp hmi with hmi | hmi
    · exact (h i hi).1 m hmi
    · rw [List.mem_singleton] at hmi
      subst hmi
      exact (h i hi).2
  exact clos_atoms m true hmb l hlm

theorem allLits_lb {n : Nat} {st : St} (hB : Bnd n st) : LB n st.allLits := by
  intro l hl
  unfold St.allLits at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨m, hm, hlm⟩ := List.mem_flatMap.mp hl
      have hmb : ∀ a ∈ m.atoms, a < n := by
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hB.lits m hm
          · obtain ⟨d, hd, hmd⟩ := List.mem_flatMap.mp hm
            obtain ⟨cs, hcs, hmc⟩ := List.mem_flatMap.mp hmd
            exact hB.defs d hd cs hcs m hmc
        · obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hm
          obtain ⟨cs, hcs, hmcs⟩ := List.mem_flatMap.mp hmc
          exact hB.choices c hc cs hcs m hmcs
      exact clos_atoms m true hmb l hlm
    · exact implLits_lb (fun i hi => hB.impls i (List.mem_append_left _ hi)) l hl
  · exact implLits_lb (fun i hi => hB.impls i (List.mem_append_right _ hi)) l hl

/-- Steps 1 and 2 complete a problem made true into one made true at an
extended valuation. -/
theorem complete_ext {p : Problem} {u : Use} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hU : Use.Holds u p.goal I) : ∃ J, Inv p I (complete p u).1 J := by
  unfold complete
  rcases hinit : St.init p u with ⟨st0, schemas⟩
  obtain ⟨J0, h0, hok⟩ := init_ext hW hM hU hinit
  try dsimp only
  obtain ⟨J1, hE1⟩ := openAll_ext' hW hM h0
  have h1 := h0.ext hE1
  rcases h2 : instRound schemas (openAll p st0) (openAll p st0).reads (openAll p st0).allLits
    with ⟨st2, inst1⟩
  obtain ⟨J2, hE2, hb2⟩ := instRound_ext hok h1 (fun r hr => (h1.good.bnd.reads r hr).2)
    (allLits_lb h1.good.bnd) h2
  have h2' := h1.ext hE2
  try dsimp only
  have hstated := statedImpls_hold hW hM schemas.length
  rcases h2b : belowRound (statedImpls p schemas.length ++ inst1) st2 (openAll p st0).reads
    with ⟨st2b, below1⟩
  obtain ⟨J2b, hE2b, hb2b⟩ := belowRound_ext h2'.good (fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact (hstated f hf).ext h2'.agree h2'.le
      · exact hb2 f hf)
    (fun r hr a ha => Nat.lt_of_lt_of_le ((h1.good.bnd.reads r hr).2 a ha) hE2.le) h2b
  have h2b' := h2'.ext hE2b
  try dsimp only
  obtain ⟨J3, hE3⟩ := openAll_ext' hW hM h2b'
  have h3 := h2b'.ext hE3
  have hE23 := hE2b.trans hE3
  have hfirst : ∀ i ∈ (inst1 ++ below1).map (·.2), Asserts (openAll p st2b).next J3 i := by
    intro i hi
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hi
    rcases List.mem_append.mp hf with hf | hf
    · exact (hb2 f hf).ext hE23.agree hE23.le
    · exact (hb2b f hf).ext hE3.agree hE3.le
  rcases h4 : instRound schemas (openAll p st2b)
    ((openAll p st2b).reads.filter
      (fun r => (implAtoms ((inst1 ++ below1).map (·.2))).contains r.atom))
    (implLits ((inst1 ++ below1).map (·.2)))
    with ⟨st4, inst2⟩
  obtain ⟨J4, hE4, hb4⟩ := instRound_ext hok h3
    (fun r hr => (h3.good.bnd.reads r (List.mem_filter.mp hr).1).2)
    (implLits_lb (fun i hi => (hfirst i hi).1)) h4
  have h4' := h3.ext hE4
  try dsimp only
  have hE24 := hE23.trans hE4
  rcases h4b : belowRound (statedImpls p schemas.length ++ inst1 ++ inst2) st4
    ((openAll p st2b).reads.filter
      (fun r => (implAtoms ((inst1 ++ below1).map (·.2))).contains r.atom))
    with ⟨st4b, x⟩
  obtain ⟨J4b, hE4b, _⟩ := belowRound_ext h4'.good (fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact (hstated f hf).ext h4'.agree h4'.le
        · exact (hb2 f hf).ext hE24.agree hE24.le
      · exact hb4 f hf)
    (fun r hr a ha => Nat.lt_of_lt_of_le
      ((h3.good.bnd.reads r (List.mem_filter.mp hr).1).2 a ha) hE4.le) h4b
  have h4b' := h4'.ext hE4b
  simp only [h4, h4b]
  obtain ⟨J5, hE5⟩ := openAll_ext' hW hM h4b'
  exact ⟨J5, h4b'.ext hE5⟩

end Kernel.Der.Elaborate
