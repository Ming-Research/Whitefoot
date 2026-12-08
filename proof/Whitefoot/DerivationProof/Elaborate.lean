import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

/-!
# The proof of DER-1 steps 1 and 2

The proof of `DerElaborationSound`: a valuation that makes a well-formed
problem and its obligation's use true extends to one that makes the problem
steps 1 and 2 complete true.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

The valuation is extended one atom at a time, as the derivation introduces
atoms: a read it registers takes the content of its version along its path,
and a bound variable of an owed range clause's negation takes the value of a
tuple at which the clause fails. Each atom the derivation introduces is
fresh: every atom the completed problem names lies below its next atom
(`Bnd`), so an extension leaves every literal already there as it was
(`Inv.change_val`). A definition and a join choice hold in the case the
version's definition and the join's taken case select; an instance holds
because its range fact holds at the tuple its expressions take. The helpers
live in `Kernel.Der.Elaborate`, and only the statement's theorem in `Kernel`.
-/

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
    · rw [if_pos hc] at hy
      exact hacc y hy
    · rw [if_neg hc] at hy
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
  · apply atoms_iff.mpr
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
  | t :: l, acc, h, hl =>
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
  List.map_congr_left (fun s hs => step_congr (fun a ha => h a (mem_pathAtoms hs ha)))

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
  impls : ∀ i ∈ st.facts ++ st.insts, LB n i.prem ∧ ∀ a ∈ i.concl.atoms, a < n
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
  exact List.mem_append_left _ (List.mem_append_left _ h)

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
  apply List.mem_append_left
  exact mem_foldl_app (fun f : List Lit × Lit => f.2.atoms) [] hf ha

theorem facts_cond_lt {p : Problem} (hW : p.WellFormed) {f : List Lit × Lit} (hf : f ∈ p.facts) :
    LB p.next f.1 := by
  intro l hl a ha
  apply hW.1
  unfold Problem.atoms
  apply List.mem_append_left; apply List.mem_append_right
  refine mem_foldl_app _ [] hf ?_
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
  apply List.mem_append_right
  refine mem_foldl_app _ [] hj ?_
  exact List.mem_cons_self

theorem join_cases_lt {p : Problem} (hW : p.WellFormed) {jn : Join} (hj : jn ∈ p.joins)
    {c : List Lit} (hc : c ∈ jn.cases) : LB p.next c := by
  intro l hl a ha
  apply hW.1
  unfold Problem.atoms
  apply List.mem_append_right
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

theorem SB.mono {n m : Nat} {s : Schema} (h : SB n s) (hm : n ≤ m) : SB m s where
  vars v hv := ⟨Nat.lt_of_lt_of_le (h.vars v hv).1 hm,
    fun a ha => Nat.lt_of_lt_of_le ((h.vars v hv).2.1 a ha) hm,
    fun e he a ha => Nat.lt_of_lt_of_le ((h.vars v hv).2.2 e he a ha) hm⟩
  guards := h.guards.mono hm
  concls c hc := ⟨fun a ha => Nat.lt_of_lt_of_le ((h.concls c hc).1 a ha) hm, (h.concls c hc).2.mono hm⟩
  reads r hr := ⟨Nat.lt_of_lt_of_le (h.reads r hr).1 hm,
    fun a ha => Nat.lt_of_lt_of_le ((h.reads r hr).2 a ha) hm⟩
  family a ha := Nat.lt_of_lt_of_le (h.family a ha) hm

theorem sb_of {n : Nat} {s : Schema} (h : ∀ a ∈ s.atoms, a < n) : SB n s := by
  unfold Schema.atoms at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
  apply sb_of
  intro a ha
  apply lt_value hW
  unfold Problem.valueAtoms
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_right
  exact mem_foldl_app (fun s : Schema => s.atoms) [] hs ha

theorem goal_clause_sb {p : Problem} (hW : p.WellFormed) {s : Schema} (hg : p.goal = .clause s) :
    SB p.next s := by
  apply sb_of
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

end Kernel.Der.Elaborate
