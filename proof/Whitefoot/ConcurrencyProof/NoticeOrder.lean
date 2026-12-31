module

public import Whitefoot.Objects

/-! Canonical member notifications and disjoint delivery. -/

@[expose] public section

namespace Kernel.Machine.Notices

private theorem unpack {xs ys a b : List Nat} (h : pack xs a = pack ys b) :
    xs = ys ∧ a = b :=
  List.append_inj (List.cons.inj h).2 (List.cons.inj h).1

private theorem names {x y : String} (h : x.toList.map Char.toNat = y.toList.map Char.toNat) : x = y :=
  String.toList_injective ((List.map_inj_right (f := Char.toNat) (fun _ _ => Char.toNat_inj.mp)).mp h)

private theorem roots {x y : Root} (h : rootCode x = rootCode y) : x = y := by
  cases x <;> cases y <;> simp [rootCode] at h
  · obtain ⟨a, b⟩ := unpack h.2
    exact congr (congrArg Root.binding (Prod.ext a h.1)) (names b)
  · exact congrArg Root.state (Prod.ext h.2 h.1)
  · exact congrArg Root.constant (names h)
  · exact congrArg Root.frozen (Prod.ext h.2 h.1)
  · exact congrArg Root.word (Prod.ext h.2 h.1)

private theorem injective {x y : Key} (h : code x = code y) : x = y := by
  obtain ⟨⟨o, n⟩, ⟨r, p⟩⟩ := x
  obtain ⟨⟨o', n'⟩, ⟨r', p'⟩⟩ := y
  change n :: pack o (pack p (rootCode r)) = n' :: pack o' (pack p' (rootCode r')) at h
  obtain ⟨rfl, tail⟩ := List.cons.inj h
  obtain ⟨rfl, rest⟩ := unpack tail
  obtain ⟨rfl, eq⟩ := unpack rest
  rw [roots eq]

private theorem total : ∀ x y, before x y = true ∨ before y x = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | a :: xs, b :: ys => by
    by_cases eq : a = b
    · subst b; simpa [before] using total xs ys
    · simp [before, eq, Ne.symm eq]; omega

private theorem antisymm : ∀ x y, before x y = true → before y x = true → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: xs, b :: ys, h, k => by
    by_cases eq : a = b
    · subst b
      simp only [before, ite_true] at h k
      rw [antisymm xs ys h k]
    · simp [before, eq, Ne.symm eq] at h k
      omega

private theorem trans : ∀ x y z, before x y = true → before y z = true → before x z = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, k => by cases k
  | a :: xs, b :: ys, c :: zs, h, k => by
    by_cases ab : a = b
    · subst b
      by_cases ac : a = c
      · subst c
        simp only [before, ite_true] at h k ⊢
        exact trans xs ys zs h k
      · simpa [before, ac] using k
    · have lt : a < b := by simpa [before, ab] using h
      have bc : b ≤ c := by
        by_cases eq : b = c
        · exact Nat.le_of_eq eq
        · exact Nat.le_of_lt (by simpa [before, eq] using k)
      have ac := Nat.lt_of_lt_of_le lt bc
      simp [before, Nat.ne_of_lt ac, ac]

private theorem distinct : ∀ (n : Nat) (l : List Key), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, distinct n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at hm
      simp at hm
    · have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at h
      omega

private theorem unique {xs ys : List Key} (perm : xs.Perm ys)
    (left : xs.Pairwise (fun a b => le a b = true))
    (right : ys.Pairwise (fun a b => le a b = true)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases perm.nil_eq; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases perm.symm.nil_eq
    | cons y ys =>
      have xy : x = y := by
        rcases List.mem_cons.mp (perm.subset List.mem_cons_self) with eq | hx
        · exact eq
        rcases List.mem_cons.mp (perm.symm.subset List.mem_cons_self) with eq | hy
        · exact eq.symm
        exact injective (antisymm _ _ ((List.pairwise_cons.mp left).1 y hy)
          ((List.pairwise_cons.mp right).1 x hx))
      subst y
      exact congrArg (List.cons x) (ih perm.cons_inv left.tail right.tail)

theorem canonical_eq {xs ys : List Key} (same : ∀ k, k ∈ xs ↔ k ∈ ys) :
    canonical xs = canonical ys := by
  have perm := (List.perm_ext_iff_of_nodup (distinct _ xs (Nat.le_refl _))
    (distinct _ ys (Nat.le_refl _))).mpr (fun k => by rw [List.mem_eraseDups, List.mem_eraseDups, same])
  have sorted := List.pairwise_mergeSort (le := le)
    (fun a b c => trans (code a) (code b) (code c)) (fun a b => by rw [Bool.or_eq_true]; exact total (code a) (code b))
  exact unique ((List.mergeSort_perm _ _).trans (perm.trans (List.mergeSort_perm _ _).symm))
    (sorted _) (sorted _)

theorem mem_canonical {k : Key} {xs : List Key} : k ∈ canonical xs ↔ k ∈ xs :=
  (List.mergeSort_perm xs.eraseDups le).mem_iff.trans List.mem_eraseDups

theorem exchange (u v : WindowBoundary)
    (uv : ∀ k ∈ added u, keeps v k = true) (vu : ∀ k ∈ added v, keeps u k = true)
    (keys : List Key) :
    noteMemberWindow (noteMemberWindow keys (.window u)) (.window v) =
      noteMemberWindow (noteMemberWindow keys (.window v)) (.window u) := by
  simp only [noteMemberWindow]
  apply canonical_eq
  intro k
  simp only [List.mem_append, List.mem_filter, mem_canonical]
  constructor
  · rintro (⟨h | h, hv⟩ | h)
    · exact .inl ⟨.inl ⟨h.1, hv⟩, h.2⟩
    · exact .inr h
    · exact .inl ⟨.inr h, vu k h⟩
  · rintro (⟨h | h, hu⟩ | h)
    · exact .inl ⟨.inl ⟨h.1, hu⟩, h.2⟩
    · exact .inr h
    · exact .inl ⟨.inr h, uv k h⟩

theorem exchange_of_waiting (u v : WindowBoundary)
    (uv : v.delivered = true → v.caller ∉ u.receivers)
    (vu : u.delivered = true → u.caller ∉ v.receivers) (keys : List Key) :
    noteMemberWindow (noteMemberWindow keys (.window u)) (.window v) =
      noteMemberWindow (noteMemberWindow keys (.window v)) (.window u) := by
  have safe (a b : WindowBoundary) (apart : b.delivered = true → b.caller ∉ a.receivers) :
      ∀ k ∈ added a, keeps b k = true := by
    intro k hk
    obtain ⟨r, hr, mem⟩ := List.mem_flatMap.mp hk
    obtain ⟨w, _, eq⟩ := List.mem_filterMap.mp mem
    have shape : ∀ c : Bool, (if c = true then some (r, w.base) else none) = some k → r = k.1 := by
      intro c h
      cases c
      · rw [ite_eq_right Bool.false_ne_true] at h
        cases h
      · rw [ite_eq_left rfl] at h
        exact congrArg Prod.fst (Option.some.inj h)
    have first : r = k.1 := shape _ eq
    by_cases d : b.delivered = true
    · have ne : k.1 ≠ b.caller := fun e => apart d (e ▸ first ▸ hr)
      simp [keeps, ne]
    · simp [keeps, d]
  exact exchange u v (safe u v uv) (safe v u vu) keys

end Kernel.Machine.Notices
