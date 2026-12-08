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

end Kernel.Der.Elaborate
