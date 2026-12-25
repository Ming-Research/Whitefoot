import Whitefoot.Carried
import Whitefoot.RelFrames
import Std.Data.String.ToNat

/-!
# The names a carried invariant's subscripts take (part L11)

A carried invariant names its path's subscripts `#0`, `#1`, … in order,
skipping the names the carrying term reads (`subscriptNames`). This file
states what the proofs of `CarriedProofs.lean` read of those names: they are
as many as asked, distinct, and none a name the term reads; the names of a
longer path begin with those of a shorter one, and below the read of the
shorter path's part they continue as the part's own names
(`subscriptNames_extend`), since that read reads exactly the term's names and
the shorter path's (`mem_pathTerm_names`). A read along a path splits at any
point of it (`pathTerm_append`), and binding names a term does not hold
leaves its read as it was (`readAt_bindAll`). The helpers are in namespace
`Kernel.Carry`.
-/

namespace Kernel
namespace Carry

/-! ## The subscripts on a list of steps -/

/-- The number of subscripts among steps. -/
def idx {Ty : Type} (steps : List (PartStep Ty)) : Nat :=
  (steps.filter PartStep.isIndex).length

theorem idx_nil {Ty : Type} : idx ([] : List (PartStep Ty)) = 0 := rfl

theorem idx_field {Ty : Type} (fl : String) (ty : Ty) (rest : List (PartStep Ty)) :
    idx (.field fl ty :: rest) = idx rest := rfl

theorem idx_payload {Ty : Type} (v fl : String) (ty : Ty) (rest : List (PartStep Ty)) :
    idx (.payload v fl ty :: rest) = idx rest := rfl

theorem idx_index {Ty : Type} (ty : Ty) (rest : List (PartStep Ty)) :
    idx (.index ty :: rest) = idx rest + 1 := rfl

theorem idx_map {Ty : Type} : ∀ (path : List (Nat × PartStep Ty)),
    idx (path.map (·.2)) = subscriptsOf path
  | [] => rfl
  | (_, s) :: rest => by
    have ih := idx_map rest
    cases s with
    | field fl ty => exact ih
    | payload v fl ty => exact ih
    | index ty => exact congrArg (· + 1) ih

/-! ## The names `#k` -/

theorem not_contains_iff {A : List String} {x : String} : (!A.contains x) = true ↔ x ∉ A := by
  cases hc : A.contains x
  · refine ⟨fun _ hx => ?_, fun _ => rfl⟩
    rw [List.contains_iff_mem.2 hx] at hc
    cases hc
  · refine ⟨fun h => ?_, fun h => absurd (List.contains_iff_mem.1 hc) h⟩
    simp at h

theorem hash_inj {a b : Nat} (h : s!"#{a}" = s!"#{b}") : a = b := by
  have h1 : "#" ++ toString a = "#" ++ toString b := h
  have h2 : Nat.repr a = Nat.repr b := (String.append_right_inj _).mp h1
  exact Nat.repr_inj.mp h2

theorem map_hash_nodup (N : Nat) : ((List.range N).map fun k => s!"#{k}").Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h he => h (hash_inj he)) List.nodup_range

/-- The names `#k` for `k` below `N` that `A` does not hold, in order. -/
def cand (A : List String) (N : Nat) : List String :=
  ((List.range N).map fun k => s!"#{k}").filter fun x => !A.contains x

theorem subscriptNames_eq (A : List String) (n : Nat) :
    subscriptNames A n = (cand A (n + A.length)).take n := rfl

theorem cand_not_mem {A : List String} {N : Nat} {x : String} (h : x ∈ cand A N) : x ∉ A :=
  not_contains_iff.1 (List.mem_filter.1 h).2

theorem cand_nodup (A : List String) (N : Nat) : (cand A N).Nodup :=
  List.Pairwise.sublist List.filter_sublist (map_hash_nodup N)

theorem length_filter_add {α : Type} (p q : α → Bool) (hq : ∀ a, q a = !p a) :
    ∀ (l : List α), (l.filter p).length + (l.filter q).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add p q hq l
    have hqa := hq a
    cases hp : p a
    · rw [hp] at hqa
      simp [hp, hqa] <;> omega
    · rw [hp] at hqa
      simp [hp, hqa] <;> omega

/-- Of the first `N` names `#k`, `A` holds at most as many as it has
members, so at least `N` less that many are left. -/
theorem cand_length (A : List String) (N : Nat) : N ≤ (cand A N).length + A.length := by
  classical
  have hL := map_hash_nodup N
  have hsplit := length_filter_add (fun x => !A.contains x) A.contains (fun a => by simp)
    ((List.range N).map fun k => s!"#{k}")
  have hsub : (((List.range N).map fun k => s!"#{k}").filter A.contains).length ≤ A.length :=
    List.Nodup.length_le_of_subset (List.Pairwise.sublist List.filter_sublist hL)
      (fun x hx => List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
  have hlen : ((List.range N).map fun k => s!"#{k}").length = N := by simp
  show N ≤ (((List.range N).map fun k => s!"#{k}").filter fun x => !A.contains x).length + A.length
  omega

theorem cand_extend (A : List String) (M d : Nat) : ∃ R, cand A (M + d) = cand A M ++ R :=
  ⟨(((List.range d).map (M + ·)).map fun k => s!"#{k}").filter fun x => !A.contains x, by
    unfold cand
    rw [List.range_add, List.map_append, List.filter_append]⟩

/-- Any bound past `n` names and the names `A` holds gives the same first `n`
names. -/
theorem cand_take {A : List String} {n N : Nat} (hN : n + A.length ≤ N) :
    (cand A N).take n = subscriptNames A n := by
  obtain ⟨R, hR⟩ := cand_extend A (n + A.length) (N - (n + A.length))
  rw [show n + A.length + (N - (n + A.length)) = N by omega] at hR
  rw [hR]
  exact List.take_append_of_le_length (by have := cand_length A (n + A.length); omega)

theorem subscriptNames_length (A : List String) (n : Nat) : (subscriptNames A n).length = n := by
  rw [subscriptNames_eq, List.length_take]
  have := cand_length A (n + A.length)
  omega

theorem subscriptNames_nodup (A : List String) (n : Nat) : (subscriptNames A n).Nodup :=
  List.Pairwise.sublist (List.take_sublist _ _) (cand_nodup A _)

theorem subscriptNames_fresh {A : List String} {n : Nat} {x : String}
    (h : x ∈ subscriptNames A n) : x ∉ A :=
  cand_not_mem (List.mem_of_mem_take h)

theorem filter_filter_of {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true)
    (l : List α) : (l.filter q).filter p = l.filter p := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  show (p x && q x) = p x
  cases hp : p x
  · rfl
  · simp [h x hp]

/-- The names of a longer path begin with those of a shorter one, and
continue as the first names that neither the term nor the shorter path's
names hold. -/
theorem subscriptNames_extend {A B : List String} {n m : Nat}
    (hB : ∀ x, x ∈ B ↔ x ∈ A ∨ x ∈ subscriptNames A n) :
    subscriptNames A (n + m) = subscriptNames A n ++ subscriptNames B m := by
  have h1 : (cand A (n + m + A.length + B.length)).take (n + m) = subscriptNames A (n + m) :=
    cand_take (by omega)
  have h2 : (cand A (n + m + A.length + B.length)).take n = subscriptNames A n :=
    cand_take (by omega)
  have h3 : (cand B (n + m + A.length + B.length)).take m = subscriptNames B m :=
    cand_take (by omega)
  have hD : cand B (n + m + A.length + B.length) = (cand A (n + m + A.length + B.length)).drop n := by
    have hf : cand B (n + m + A.length + B.length) =
        (cand A (n + m + A.length + B.length)).filter (fun x => !B.contains x) := by
      unfold cand
      exact (filter_filter_of (fun x => !B.contains x) (fun x => !A.contains x)
        (fun x hx => not_contains_iff.2 fun hA =>
          not_contains_iff.1 hx ((hB x).2 (Or.inl hA))) _).symm
    have hnd : List.Pairwise (· ≠ ·) ((cand A (n + m + A.length + B.length)).take n ++
        (cand A (n + m + A.length + B.length)).drop n) := by
      rw [List.take_append_drop]
      exact cand_nodup A _
    have hdis := (List.pairwise_append.1 hnd).2.2
    have hsplit : (cand A (n + m + A.length + B.length)).filter (fun x => !B.contains x) =
        ((cand A (n + m + A.length + B.length)).take n).filter (fun x => !B.contains x) ++
          ((cand A (n + m + A.length + B.length)).drop n).filter (fun x => !B.contains x) := by
      rw [← List.filter_append, List.take_append_drop]
    have hS : ((cand A (n + m + A.length + B.length)).take n).filter (fun x => !B.contains x) = [] :=
      List.filter_eq_nil_iff.2 fun x hx hn => by
        have hxB : x ∈ B := (hB x).2 (Or.inr (by rw [← h2]; exact hx))
        exact not_contains_iff.1 hn hxB
    have hT : ((cand A (n + m + A.length + B.length)).drop n).filter (fun x => !B.contains x) =
        (cand A (n + m + A.length + B.length)).drop n :=
      List.filter_eq_self.2 fun x hx => not_contains_iff.2 fun hxB => by
        rcases (hB x).1 hxB with hA | hT
        · exact cand_not_mem (List.mem_of_mem_drop hx) hA
        · rw [← h2] at hT
          exact hdis x hT x hx rfl
    rw [hf, hsplit, hS, hT, List.nil_append]
  rw [← h1, ← h2, ← h3, hD, List.take_add]

/-! ## The names a read along a path reads -/

theorem root_formed : ∀ (u : Term) {y : String}, u.root? = some y →
    ∃ r ∈ u.formedReads, r.root? = some y
  | .name x, _, h => ⟨.name x, by simp [Term.formedReads], h⟩
  | .entry t, _, h => ⟨.entry t, by simp [Term.formedReads], h⟩
  | .field t fl, _, h => ⟨.field t fl, by simp [Term.formedReads], h⟩
  | .payload t v fl, _, h => ⟨.payload t v fl, by simp [Term.formedReads], h⟩
  | .deref t, _, h => ⟨.deref t, by simp [Term.formedReads], h⟩
  | .index t i, _, h => ⟨.index t i, by simp [Term.formedReads], h⟩
  | .measure t m, _, h => ⟨.measure t m, by simp [Term.formedReads], h⟩
  | .lit .., _, h => by simp [Term.root?] at h
  | .row .., _, h => by simp [Term.root?] at h
  | .add .., _, h => by simp [Term.root?] at h
  | .sub .., _, h => by simp [Term.root?] at h
  | .mul .., _, h => by simp [Term.root?] at h

theorem roots_snoc {L : List Term} {w : Term} {y : String}
    (hw : ∀ z, w.root? = some z → ∃ r ∈ L, r.root? = some z) :
    (∃ r ∈ L ++ [w], r.root? = some y) ↔ ∃ r ∈ L, r.root? = some y := by
  constructor
  · rintro ⟨r, hr, hy⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨r, hr, hy⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact hw y hy
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, List.mem_append.2 (Or.inl hr), hy⟩

theorem roots_append_name {L : List Term} {x y : String} :
    (∃ r ∈ L ++ [Term.name x], r.root? = some y) ↔ (∃ r ∈ L, r.root? = some y) ∨ y = x := by
  constructor
  · rintro ⟨r, hr, hy⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl ⟨r, hr, hy⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact Or.inr (Option.some.inj hy).symm
  · rintro (⟨r, hr, hy⟩ | rfl)
    · exact ⟨r, List.mem_append.2 (Or.inl hr), hy⟩
    · exact ⟨.name y, List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)), rfl⟩

/-- The roots of the reads a read along a path forms: those of the term it
starts at, and the path's subscripts' names. -/
theorem roots_pathTerm {Ty : Type} : ∀ (steps : List (PartStep Ty)) (u : Term) (ns : List String)
    (y : String), ns.length = idx steps →
    ((∃ r ∈ (pathTerm u ns steps).formedReads, r.root? = some y) ↔
      (∃ r ∈ u.formedReads, r.root? = some y) ∨ y ∈ ns)
  | [], u, ns, y, hn => by
    have hns : ns = [] := List.eq_nil_of_length_eq_zero hn
    subst hns
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h => by simp at h)⟩
  | .field fl _ :: rest, u, ns, y, hn => by
    have ih := roots_pathTerm rest (.field u fl) ns y (hn.trans (idx_field _ _ _))
    show (∃ r ∈ (pathTerm (.field u fl) ns rest).formedReads, r.root? = some y) ↔ _
    rw [ih]
    rw [show (∃ r ∈ (Term.field u fl).formedReads, r.root? = some y) ↔
        ∃ r ∈ u.formedReads, r.root? = some y from
      roots_snoc (L := u.formedReads) (w := Term.field u fl) (fun z hz => root_formed u hz)]
  | .payload v fl _ :: rest, u, ns, y, hn => by
    have ih := roots_pathTerm rest (.payload u v fl) ns y (hn.trans (idx_payload _ _ _ _))
    show (∃ r ∈ (pathTerm (.payload u v fl) ns rest).formedReads, r.root? = some y) ↔ _
    rw [ih]
    rw [show (∃ r ∈ (Term.payload u v fl).formedReads, r.root? = some y) ↔
        ∃ r ∈ u.formedReads, r.root? = some y from
      roots_snoc (L := u.formedReads) (w := Term.payload u v fl) (fun z hz => root_formed u hz)]
  | .index _ :: rest, u, x :: ns, y, hn => by
    have hn' : ns.length = idx rest := by
      rw [idx_index, List.length_cons] at hn
      omega
    have ih := roots_pathTerm rest (.index u (.name x)) ns y hn'
    show (∃ r ∈ (pathTerm (.index u (.name x)) ns rest).formedReads, r.root? = some y) ↔ _
    rw [ih]
    rw [show (∃ r ∈ (Term.index u (.name x)).formedReads, r.root? = some y) ↔
        (∃ r ∈ u.formedReads, r.root? = some y) ∨ y = x from
      (roots_snoc (L := u.formedReads ++ [Term.name x]) (w := Term.index u (.name x)) (fun z hz => by
        obtain ⟨r, hr, h⟩ := root_formed u hz
        exact ⟨r, List.mem_append.2 (Or.inl hr), h⟩)).trans roots_append_name]
    rw [List.mem_cons, or_assoc]
  | .index _ :: rest, u, [], y, hn => by
    rw [idx_index] at hn
    simp at hn

theorem normAt_pathTerm {Ty : Type} : ∀ (steps : List (PartStep Ty)) (u : Term) (ns : List String),
    (pathTerm u ns steps).normAt false = pathTerm (u.normAt false) ns steps
  | [], _, _ => rfl
  | .field fl _ :: rest, u, ns => normAt_pathTerm rest (.field u fl) ns
  | .payload v fl _ :: rest, u, ns => normAt_pathTerm rest (.payload u v fl) ns
  | .index _ :: rest, u, x :: ns => normAt_pathTerm rest (.index u (.name x)) ns
  | .index _ :: rest, u, [] => normAt_pathTerm rest u []

/-- A read along a path reads the term's names and the path's subscripts'
names, and no other. -/
theorem mem_pathTerm_names {Ty : Type} {steps : List (PartStep Ty)} {t : Term} {ns : List String}
    (hn : ns.length = idx steps) (y : String) :
    y ∈ (pathTerm t ns steps).names ↔ y ∈ t.names ∨ y ∈ ns := by
  rw [Frames.mem_names_iff, Frames.mem_names_iff, normAt_pathTerm]
  exact roots_pathTerm steps (t.normAt false) ns y hn

/-! ## A read along a path, split -/

theorem pathTerm_append {Ty : Type} : ∀ (s₁ s₂ : List (PartStep Ty)) (t : Term)
    (ns₁ ns₂ : List String), ns₁.length = idx s₁ →
    pathTerm t (ns₁ ++ ns₂) (s₁ ++ s₂) = pathTerm (pathTerm t ns₁ s₁) ns₂ s₂
  | [], s₂, t, ns₁, ns₂, h => by
    have : ns₁ = [] := List.eq_nil_of_length_eq_zero h
    subst this
    rfl
  | .field fl _ :: rest, s₂, t, ns₁, ns₂, h =>
    pathTerm_append rest s₂ (.field t fl) ns₁ ns₂ (h.trans (idx_field _ _ _))
  | .payload v fl _ :: rest, s₂, t, ns₁, ns₂, h =>
    pathTerm_append rest s₂ (.payload t v fl) ns₁ ns₂ (h.trans (idx_payload _ _ _ _))
  | .index _ :: rest, s₂, t, x :: ns₁, ns₂, h =>
    pathTerm_append rest s₂ (.index t (.name x)) ns₁ ns₂ (by
      rw [idx_index, List.length_cons] at h
      omega)
  | .index _ :: rest, _, _, [], _, h => by
    rw [idx_index] at h
    simp at h

/-- A read along nonempty steps, with a name for each subscript, takes a
step and ends in no measure. -/
theorem pathTerm_shape {Ty : Type} : ∀ (steps : List (PartStep Ty)) (q : Term) (ns : List String),
    q.hasStep = true → q.endsInMeasure = false →
    (pathTerm q ns steps).hasStep = true ∧ (pathTerm q ns steps).endsInMeasure = false
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | .field fl _ :: rest, q, ns, _, _ => pathTerm_shape rest (.field q fl) ns rfl rfl
  | .payload v fl _ :: rest, q, ns, _, _ => pathTerm_shape rest (.payload q v fl) ns rfl rfl
  | .index _ :: rest, q, x :: ns, _, _ => pathTerm_shape rest (.index q (.name x)) ns rfl rfl
  | .index _ :: rest, q, [], h1, h2 => pathTerm_shape rest q [] h1 h2

theorem pathTerm_shape_cons {Ty : Type} (q : Term) : ∀ (steps : List (PartStep Ty)) (ns : List String),
    steps ≠ [] → ns.length = idx steps →
    (pathTerm q ns steps).hasStep = true ∧ (pathTerm q ns steps).endsInMeasure = false
  | [], _, h, _ => absurd rfl h
  | .field fl _ :: rest, ns, _, _ => pathTerm_shape rest (.field q fl) ns rfl rfl
  | .payload v fl _ :: rest, ns, _, _ => pathTerm_shape rest (.payload q v fl) ns rfl rfl
  | .index _ :: rest, x :: ns, _, _ => pathTerm_shape rest (.index q (.name x)) ns rfl rfl
  | .index _ :: rest, [], _, h => by
    rw [idx_index] at h
    simp at h

/-- A read along nonempty steps is defined where its read is. -/
theorem definedIn_pathTerm {σ : RelSetting} (G : RelFrame σ) (q : Term) {steps : List (PartStep σ.Ty)}
    {ns : List String} (hne : steps ≠ []) (hn : ns.length = idx steps) :
    Term.definedIn σ G (pathTerm q ns steps) = (readAt σ G false (pathTerm q ns steps)).isSome := by
  obtain ⟨h1, h2⟩ := pathTerm_shape_cons q steps ns hne hn
  simp [Term.definedIn, h1, h2]

/-! ## Frames with names bound -/

theorem bindAll_append {σ : RelSetting} (f : RelFrame σ) (xs ys : List (String × Int)) :
    f.bindAll (xs ++ ys) = (f.bindAll xs).bindAll ys := by
  unfold RelFrame.bindAll
  rw [List.foldl_append]

theorem bindAll_cons {σ : RelSetting} (f : RelFrame σ) (x : String) (z : Int)
    (xs : List (String × Int)) : f.bindAll ((x, z) :: xs) = (f.bind x z).bindAll xs := rfl

/-- Binding names a term does not hold leaves its read as it was. -/
theorem readAt_bindAll {σ : RelSetting} (t : Term) (a : Bool) :
    ∀ (xs : List (String × Int)) (g : RelFrame σ), (∀ q ∈ xs, q.1 ∉ Frames.occ t) →
      readAt σ (g.bindAll xs) a t = readAt σ g a t
  | [], _, _ => rfl
  | (x, z) :: xs, g, h => by
    rw [bindAll_cons, readAt_bindAll t a xs (g.bind x z) fun q hq => h q (List.mem_cons.2 (Or.inr hq))]
    exact Frames.readAt_bind g x z t a (h (x, z) (List.mem_cons.2 (Or.inl rfl)))

theorem fst_mem_of_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {q : α × β}
    (h : q ∈ l₁.zip l₂) : q.1 ∈ l₁ := by
  obtain ⟨a, b⟩ := q
  exact (List.of_mem_zip h).1

end Carry
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.Carry
theorem contains_iff {A : List String} {x : String} : A.contains x = true ↔ x ∈ A :=
  List.contains_iff_mem
end Kernel.Carry
