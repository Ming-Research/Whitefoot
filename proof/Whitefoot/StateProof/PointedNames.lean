module

import all Init.Data.ToString.Extra
public import Whitefoot.Rows
public import Whitefoot.StateSources

/-!
# Names that begin with a program point

The source names what an edge makes by the edge's point, whose position prints
as a list, so the name begins with a bracket (`Pointed`). The names a step
chooses for itself begin with a word (`Worded`), so none of them is such a name.

The certificate of a quotient binds a variable of its own. A name with a
character that variable's name does not have is another (`Unlike`), and so is
every longer one.
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-- A name that begins with no program point. -/
def Worded (x : String) : Prop := ∃ c cs, x.toList = c :: cs ∧ c ≠ '['

/-- A name that begins with a program point. -/
def Pointed (x : String) : Prop := ∃ cs, x.toList = '[' :: cs

theorem Pointed.not_worded {x : String} (h : Pointed x) : ¬ Worded x := by
  obtain ⟨cs, h⟩ := h
  rintro ⟨c, ds, h', no⟩
  rw [h] at h'
  exact no (List.cons.inj h').1.symm

theorem Pointed.append {x : String} (h : Pointed x) (y : String) : Pointed (x ++ y) := by
  obtain ⟨cs, h⟩ := h
  exact ⟨cs ++ y.toList, by rw [String.toList_append, h]; rfl⟩

theorem Worded.append {x : String} (h : Worded x) (y : String) : Worded (x ++ y) := by
  obtain ⟨c, cs, h, no⟩ := h
  exact ⟨c, cs ++ y.toList, by rw [String.toList_append, h]; rfl, no⟩

private theorem pointed_fold : ∀ (l : List Nat) (acc : String), Pointed acc →
    Pointed (l.foldl (fun l r => l ++ ", " ++ toString r) acc)
  | [], _, h => h
  | x :: l, _, h => pointed_fold l _ ((h.append ", ").append (toString x))

/-- A position prints as a list. -/
theorem pointed_position (pos : SPos) : Pointed (toString pos) := by
  have opened : Pointed "[" := ⟨[], by decide⟩
  show Pointed (List.toString pos)
  match pos with
  | [] =>
    rw [show List.toString ([] : SPos) = "[]" from rfl]
    exact ⟨[']'], by decide⟩
  | [x] =>
    rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl]
    exact (opened.append _).append _
  | x :: y :: rest =>
    obtain ⟨cs, eq⟩ := pointed_fold (y :: rest) ("[" ++ toString x) (opened.append _)
    refine ⟨cs ++ [']'], ?_⟩
    rw [show (List.toString (x :: y :: rest)).toList =
      (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] by
        simp only [List.toString, String.toList_push], eq]
    rfl

/-- A name made at a point begins with it. -/
theorem pointed_name (pos : SPos) (phase : Nat) (tag : String) : Pointed s!"{pos}.{phase} {tag}" :=
  ((((pointed_position pos).append ".").append (toString phase)).append " ").append tag

/-! ## Names unlike the variable a quotient's certificate binds -/

/-- A name with a character the name of a quotient's bound variable lacks. -/
def Unlike (x : String) : Prop := ∃ c ∈ x.toList, c ∉ "%quotient bound".toList

theorem Unlike.ne {x : String} (h : Unlike x) : x ≠ "%quotient bound" := by
  rintro rfl
  obtain ⟨_, here, no⟩ := h
  exact no here

theorem Unlike.append {x : String} (h : Unlike x) (y : String) : Unlike (x ++ y) := by
  obtain ⟨c, here, no⟩ := h
  exact ⟨c, by rw [String.toList_append]; exact List.mem_append_left _ here, no⟩

theorem Unlike.after {x : String} (h : Unlike x) (y : String) : Unlike (y ++ x) := by
  obtain ⟨c, here, no⟩ := h
  exact ⟨c, by rw [String.toList_append]; exact List.mem_append_right _ here, no⟩

theorem Pointed.unlike {x : String} (h : Pointed x) : Unlike x := by
  obtain ⟨cs, eq⟩ := h
  exact ⟨'[', by rw [eq]; exact List.mem_cons_self, by decide⟩

/-! ## Names of the facts a site adds beside an operation -/

/-- A name read from its end, without the count it may end in. -/
def nameEnd (x : String) : List Char := x.toList.reverse.dropWhile Char.isDigit

/-- `:result` and `:application` read from their ends. -/
def resultEnd : List Char := ['t', 'l', 'u', 's', 'e', 'r', ':']
def applicationEnd : List Char := ['n', 'o', 'i', 't', 'a', 'c', 'i', 'l', 'p', 'p', 'a', ':']

/-- A name of the form a site gives a fact of an operation's row. -/
def RowFactId (x : String) : Prop := resultEnd <+: nameEnd x ∨ applicationEnd <+: nameEnd x

private theorem dropWhile_kept {p : Char → Bool} {c : Char} {cs : List Char} (r : List Char) :
    ∀ {l : List Char}, l.dropWhile p = c :: cs → (l ++ r).dropWhile p = c :: cs ++ r
  | [], h => by cases h
  | a :: l, h => by
    rw [List.cons_append]
    rw [List.dropWhile_cons] at h ⊢
    cases held : p a with
    | true =>
      rw [held] at h
      exact dropWhile_kept r h
    | false =>
      rw [held] at h
      have same : a :: l = c :: cs := h
      change a :: (l ++ r) = c :: cs ++ r
      rw [← List.cons_append, same]

private theorem dropWhile_passed {p : Char → Bool} (r : List Char) :
    ∀ (l : List Char), (∀ c ∈ l, p c = true) → (l ++ r).dropWhile p = r.dropWhile p
  | [], _ => rfl
  | a :: l, h => by
    rw [List.cons_append, List.dropWhile_cons, h a List.mem_cons_self]
    exact dropWhile_passed r l fun c mem => h c (List.mem_cons_of_mem _ mem)

theorem nameEnd_append (x : String) {w : String} {c : Char} {cs : List Char}
    (ends : w.toList.reverse.dropWhile Char.isDigit = c :: cs) : nameEnd (x ++ w) = c :: cs ++ x.toList.reverse := by
  unfold nameEnd
  rw [String.toList_append, List.reverse_append]
  exact dropWhile_kept _ ends

theorem nameEnd_count (x : String) (k : Nat) : nameEnd (x ++ toString k) = nameEnd x := by
  unfold nameEnd
  rw [String.toList_append, List.reverse_append]
  refine dropWhile_passed _ _ fun c mem => ?_
  have mem : c ∈ k.repr.toList := List.mem_reverse.1 mem
  rw [Nat.toList_repr] at mem
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem

/-- Two lists of characters differ at a place both have. -/
def differs : List Char → List Char → Bool
  | a :: as, b :: bs => a != b || differs as bs
  | _, _ => false

private theorem differs_apart : ∀ {xs ys : List Char} (zs : List Char), differs xs ys = true → ¬ xs <+: ys ++ zs
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: as, b :: bs, zs, h => by
    rintro ⟨t, eq⟩
    obtain ⟨rfl, rest⟩ := List.cons.inj (eq : a :: (as ++ t) = b :: (bs ++ zs))
    have h : (a != a || differs as bs) = true := h
    rw [bne_self_eq_false, Bool.false_or] at h
    exact differs_apart zs h ⟨t, rest⟩

theorem plain_end (x : String) {w : String} {c : Char} {cs : List Char}
    (ends : w.toList.reverse.dropWhile Char.isDigit = c :: cs) (result : differs resultEnd (c :: cs) = true)
    (application : differs applicationEnd (c :: cs) = true) : ¬ RowFactId (x ++ w) := by
  unfold RowFactId
  rw [nameEnd_append x ends]
  exact fun h => h.elim (differs_apart _ result) (differs_apart _ application)

theorem plain_count {x : String} (h : ¬ RowFactId x) (k : Nat) : ¬ RowFactId (x ++ toString k) := by
  unfold RowFactId at h ⊢
  rwa [nameEnd_count]

theorem result_id (x : String) (k : Nat) : RowFactId (x ++ ":result" ++ toString k) := by
  unfold RowFactId
  rw [nameEnd_count, nameEnd_append x (w := ":result") (c := 't') (cs := ['l', 'u', 's', 'e', 'r', ':']) (by decide)]
  exact .inl (List.prefix_append _ _)

theorem application_id (x : String) (k : Nat) : RowFactId (x ++ ":application" ++ toString k) := by
  unfold RowFactId
  rw [nameEnd_count, nameEnd_append x (w := ":application") (c := 'n')
    (cs := ['o', 'i', 't', 'a', 'c', 'i', 'l', 'p', 'p', 'a', ':']) (by decide)]
  exact .inr (List.prefix_append _ _)

theorem plain_row (x : String) (k : Nat) : ¬ RowFactId (x ++ ":row" ++ toString k) :=
  plain_count (plain_end x (c := 'w') (cs := ['o', 'r', ':']) (by decide) (by decide) (by decide)) k

theorem plain_type (x : String) (k : Nat) : ¬ RowFactId (x ++ ":type" ++ toString k) :=
  plain_count (plain_end x (c := 'e') (cs := ['p', 'y', 't', ':']) (by decide) (by decide) (by decide)) k

theorem plain_measure (x : String) (k : Nat) : ¬ RowFactId (x ++ ":measure" ++ toString k) :=
  plain_count (plain_end x (c := 'e') (cs := ['r', 'u', 's', 'a', 'e', 'm', ':']) (by decide) (by decide)
    (by decide)) k

theorem plain_least (x : String) : ¬ RowFactId (x ++ ":const0") :=
  plain_end x (c := 't') (cs := ['s', 'n', 'o', 'c', ':']) (by decide) (by decide) (by decide)

theorem plain_most (x : String) : ¬ RowFactId (x ++ ":const1") :=
  plain_end x (c := 't') (cs := ['s', 'n', 'o', 'c', ':']) (by decide) (by decide) (by decide)

theorem plain_formation (x : String) : ¬ RowFactId (x ++ ":formation") :=
  plain_end x (c := 'n') (cs := ['o', 'i', 't', 'a', 'm', 'r', 'o', 'f', ':']) (by decide) (by decide) (by decide)

theorem plain_invariant (x : String) (k : Nat) : ¬ RowFactId (x ++ " invariant " ++ toString k) :=
  plain_count (plain_end x (c := ' ') (cs := ['t', 'n', 'a', 'i', 'r', 'a', 'v', 'n', 'i', ' ']) (by decide)
    (by decide) (by decide)) k

theorem plain_case (x : String) (k : Nat) : ¬ RowFactId (x ++ ":" ++ toString k) :=
  plain_count (plain_end x (c := ':') (cs := []) (by decide) (by decide) (by decide)) k

/-- `P` holds of each name an act gives something it makes. -/
def ActNames {σ : StateSetting} (P : String → Prop) : Act σ → Prop
  | .lit n .. | .read n .. | .readThrough n .. | .row n .. | .construct n .. | .measureThrough n ..
  | .measureAt n .. | .lengthOf n .. | .constant n .. | .own n .. | .form n .. | .refPart n .. => P n
  | .formRange n len .. | .slice n len .. | .entries n len .. => P n ∧ P len
  | .declare _ _ _ ver | .write _ _ _ ver | .through _ _ _ ver | .atomic _ ver _ _ => P ver
  | .branch .. | .arm .. | .binder .. | .leave .. => True

/-- An operation is named by the point it stands at, and the fact of a branch,
an arm or a counted binder has no name of an operation's fact. -/
def Operated {σ : StateSetting} : Act σ → Prop
  | .row name _ _ _ => Pointed name
  | .branch _ _ site | .arm _ _ _ site | .binder _ _ _ site => ¬ RowFactId site
  | _ => True

end StateProof
end Kernel
