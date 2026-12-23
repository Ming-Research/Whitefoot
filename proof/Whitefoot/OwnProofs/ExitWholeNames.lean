import Whitefoot.OwnProofs.RowCreate

/-!
# The bindings an event writes whole (#1584)

A static access of a node's event that writes or consumes a binding whole (no
written place, the locations `bindingLoc y`) names `y` in one of the ways the
construct table writes a binding whole: a value written with
`Ev.valueWrites`, a reference variable `Ev.boundRefs` binds, the binding an
atomic statement's begin binds, a machine temporary or entry binding
(`machineName`), or a parameter a self transfer hands its argument to
(`allWhole_event`). The accesses that resolve a place and the reads of
operands only read bindings.
-/

namespace Kernel
namespace WholeNames

variable {Ty : Type} [DecidableEq Ty]

theorem machineName_dollar (x : String) : machineName ("$" ++ x) = true := by
  have h : ("$" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨x.toList, rfl⟩
  unfold machineName
  exact Bool.or_eq_true_iff.mpr (Or.inl h)

theorem machineName_tempName (kind : String) (i : Nat) : machineName (tempName kind i) = true := by
  have eq : tempName kind i = "$" ++ (kind ++ toString i) := by
    change "$" ++ kind ++ toString i = "$" ++ (kind ++ toString i)
    exact String.append_assoc
  rw [eq]
  exact machineName_dollar _

theorem machineName_coverName (k i : Nat) : machineName (coverName k i) = true :=
  machineName_tempName _ _

/-! ## Accesses that name whole bindings -/

/-- A static access that writes or consumes a whole binding names it in `ns`. -/
def WholeIn (ns : String → Prop) (sa : SAccess Ty) : Prop :=
  sa.place = none → sa.kind ≠ .read → ∀ l ∈ sa.locs, ∃ y, l = bindingLoc y ∧ ns y

def AllWhole (ns : String → Prop) (xs : List (SAccess Ty)) : Prop := ∀ sa ∈ xs, WholeIn ns sa

variable {ns : String → Prop}

omit [DecidableEq Ty] in
theorem AllWhole.nil : AllWhole ns ([] : List (SAccess Ty)) := fun _ h => by cases h

omit [DecidableEq Ty] in
theorem AllWhole.cons {a : SAccess Ty} {xs : List (SAccess Ty)} (h : WholeIn ns a)
    (hs : AllWhole ns xs) : AllWhole ns (a :: xs) := by
  intro sa hsa
  rcases List.mem_cons.mp hsa with rfl | hsa
  · exact h
  · exact hs sa hsa

omit [DecidableEq Ty] in
theorem AllWhole.append {xs ys : List (SAccess Ty)} (hx : AllWhole ns xs) (hy : AllWhole ns ys) :
    AllWhole ns (xs ++ ys) := by
  intro sa hsa
  rcases List.mem_append.mp hsa with h | h
  · exact hx sa h
  · exact hy sa h

omit [DecidableEq Ty] in
theorem AllWhole.flatMap {α : Type} {l : List α} {f : α → List (SAccess Ty)}
    (h : ∀ a ∈ l, AllWhole ns (f a)) : AllWhole ns (l.flatMap f) := by
  intro sa hsa
  obtain ⟨a, ha, hsa⟩ := List.mem_flatMap.mp hsa
  exact h a ha sa hsa

omit [DecidableEq Ty] in
theorem AllWhole.map {α : Type} {l : List α} {f : α → SAccess Ty}
    (h : ∀ a ∈ l, WholeIn ns (f a)) : AllWhole ns (l.map f) := by
  intro sa hsa
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsa
  exact h a ha

omit [DecidableEq Ty] in
theorem wholeIn_read {ls : List (Loc Ty)} {u : Bool} {pl : Option (RPlace Ty)} :
    WholeIn ns (⟨.read, ls, u, pl⟩ : SAccess Ty) := fun _ hk => (hk rfl).elim

omit [DecidableEq Ty] in
theorem wholeIn_word (ls : List (Loc Ty)) (p : RPlace Ty) (n : Nat) :
    WholeIn ns (wordRead ls p n) := fun _ hk => (hk rfl).elim

omit [DecidableEq Ty] in
theorem wholeIn_placed {k : AccessKind} {ls : List (Loc Ty)} {u : Bool} {p : RPlace Ty} :
    WholeIn ns (⟨k, ls, u, some p⟩ : SAccess Ty) := fun h => by simp at h

omit [DecidableEq Ty] in
theorem wholeIn_binding {k : AccessKind} {u : Bool} {y : String} (h : ns y) :
    WholeIn ns (⟨k, [bindingLoc y], u, none⟩ : SAccess Ty) :=
  fun _ _ _ hl => ⟨y, List.mem_singleton.mp hl, h⟩

omit [DecidableEq Ty] in
theorem wholeIn_empty {k : AccessKind} {u : Bool} :
    WholeIn ns (⟨k, [], u, none⟩ : SAccess Ty) := fun _ _ _ hl => by cases hl

/-! ## Accesses that only read -/

def AllReads (xs : List (SAccess Ty)) : Prop := ∀ sa ∈ xs, sa.kind = .read

omit [DecidableEq Ty] in
theorem AllReads.nil : AllReads ([] : List (SAccess Ty)) := fun _ h => by cases h

omit [DecidableEq Ty] in
theorem AllReads.cons {a : SAccess Ty} {xs : List (SAccess Ty)} (h : a.kind = .read)
    (hs : AllReads xs) : AllReads (a :: xs) := by
  intro sa hsa
  rcases List.mem_cons.mp hsa with rfl | hsa
  · exact h
  · exact hs sa hsa

omit [DecidableEq Ty] in
theorem AllReads.append {xs ys : List (SAccess Ty)} (hx : AllReads xs) (hy : AllReads ys) :
    AllReads (xs ++ ys) := by
  intro sa hsa
  rcases List.mem_append.mp hsa with h | h
  · exact hx sa h
  · exact hy sa h

omit [DecidableEq Ty] in
theorem AllReads.flatMap {α : Type} {l : List α} {f : α → List (SAccess Ty)}
    (h : ∀ a ∈ l, AllReads (f a)) : AllReads (l.flatMap f) := by
  intro sa hsa
  obtain ⟨a, ha, hsa⟩ := List.mem_flatMap.mp hsa
  exact h a ha sa hsa

omit [DecidableEq Ty] in
theorem AllWhole.of_reads {xs : List (SAccess Ty)} (h : AllReads xs) : AllWhole ns xs :=
  fun sa hsa _ hk => absurd (h sa hsa) hk

omit [DecidableEq Ty] in
theorem allReads_sym (b : Body Ty) (i : Sym) : AllReads (symRead b i) := by
  unfold symRead
  split
  · exact .cons rfl .nil
  · exact .nil

omit [DecidableEq Ty] in
theorem allReads_resolve (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    AllReads (resolveAccesses c st p) := by
  unfold resolveAccesses
  dsimp only
  refine .append ?_ (.flatMap fun n _ => ?_)
  all_goals
    try dsimp only
    repeat' first
      | exact AllReads.nil
      | exact allReads_sym _ _
      | exact rfl
      | refine AllReads.append ?_ ?_
      | refine AllReads.cons ?_ ?_
      | split

omit [DecidableEq Ty] in
theorem allWhole_leaf (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) :
    AllWhole ns (leafAccesses c st l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode <;> simp only [leafAccesses] <;>
      exact .append (.of_reads (allReads_resolve c st p)) (.cons wholeIn_placed .nil)

omit [DecidableEq Ty] in
theorem allWhole_leaves (c : Ctx Ty) (st : AState Ty) (ls : List (Leaf Ty)) :
    AllWhole ns (ls.flatMap (leafAccesses c st)) :=
  .flatMap fun l _ => allWhole_leaf c st l

/-! ## The events -/

/-- `y` is a name an event writes whole: one of its value writes, a reference
variable it binds, the binding its atomic statement's begin binds, a machine
name, or a parameter of the body a self transfer hands an argument to. -/
abbrev Ev.WholeName (b : Body Ty) (e : Ev Ty) (y : String) : Prop :=
  y ∈ e.valueWrites ∨ y ∈ e.boundRefs ∨
    (∃ (h : RPlace Ty) (g : List (RPlace Ty)), e = Ev.atomicBegin y h g) ∨
    machineName y = true ∨
    ∃ (f n i : Nat) (t : Ty) (m : BindMode), e = Ev.transfer f n ∧ b.params[i]? = some (y, t, m)

theorem allWhole_event (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) :
    AllWhole (Ev.WholeName c.body e) (evAccesses c st k e) := by
  have machine (y : String) (h : machineName y = true) : Ev.WholeName c.body e y :=
    Or.inr (Or.inr (Or.inr (Or.inl h)))
  cases e with
  | init x s =>
    simp only [evAccesses]
    exact .append (allWhole_leaves _ _ _)
      (.cons (wholeIn_binding (Or.inl (by simp [Ev.valueWrites]))) .nil)
  | assign p s =>
    simp only [evAccesses]
    refine .append (.append (.append (allWhole_leaves _ _ _) (.of_reads (allReads_resolve _ _ _))) ?_)
      (.cons wholeIn_placed .nil)
    split
    · exact .cons wholeIn_placed (.cons (wholeIn_binding (machine _ (machineName_tempName _ _))) .nil)
    · exact .nil
  | update p f args ws =>
    simp only [evAccesses]
    refine .append (.append (.of_reads (allReads_resolve _ _ _)) (.cons wholeIn_placed .nil))
      (.flatMap fun a _ => ?_)
    cases a with
    | own l => exact allWhole_leaf _ _ l
    | ref q => exact .of_reads (allReads_resolve _ _ _)
  | swap p q =>
    simp only [evAccesses]
    exact .append (.append (.of_reads (allReads_resolve _ _ _)) (.of_reads (allReads_resolve _ _ _)))
      (.cons wholeIn_placed (.cons wholeIn_placed (.cons wholeIn_placed (.cons wholeIn_placed .nil))))
  | read p =>
    simp only [evAccesses]
    exact .append (.of_reads (allReads_resolve _ _ _)) (.cons wholeIn_placed .nil)
  | formRef r p =>
    simp only [evAccesses]
    exact .append (.of_reads (allReads_resolve _ _ _))
      (.cons (wholeIn_binding (Or.inr (Or.inl (by simp [Ev.boundRefs])))) .nil)
  | formEntries r m ks i =>
    simp only [evAccesses]
    exact .append (.append (.of_reads (allReads_resolve _ _ _)) (.of_reads (allReads_resolve _ _ _)))
      (.cons wholeIn_read (.cons (wholeIn_binding (Or.inr (Or.inl (by simp [Ev.boundRefs])))) .nil))
  | formRange r b lo hi =>
    simp only [evAccesses]
    split
    · exact .append (.of_reads (allReads_resolve _ _ _))
        (.cons (wholeIn_binding (Or.inr (Or.inl (by simp [Ev.boundRefs])))) .nil)
    · exact .nil
  | test p v =>
    simp only [evAccesses]
    exact .append (.of_reads (allReads_resolve _ _ _)) (.cons wholeIn_placed .nil)
  | selectRef p v bs =>
    simp only [evAccesses]
    refine .append (.of_reads (allReads_resolve _ _ _)) (.map ?_)
    rintro ⟨x, i⟩ hm
    refine wholeIn_binding (Or.inr (Or.inl ?_))
    simp only [Ev.boundRefs]
    exact List.mem_map.mpr ⟨(x, i), hm, rfl⟩
  | select l v bs cov =>
    simp only [evAccesses]
    refine .append (.append (allWhole_leaf _ _ l) (.map ?_)) ?_
    · rintro ⟨x, i⟩ hm
      refine wholeIn_binding (Or.inl ?_)
      simp only [Ev.valueWrites]
      exact List.mem_map.mpr ⟨(x, i), hm, rfl⟩
    · split
      · exact .map fun i _ => wholeIn_binding (machine _ (machineName_coverName _ _))
      · exact .nil
  | destructure l bs cov =>
    simp only [evAccesses]
    refine .append (.append (allWhole_leaf _ _ l) (.map ?_)) ?_
    · rintro ⟨x, i⟩ hm
      refine wholeIn_binding (Or.inl ?_)
      simp only [Ev.valueWrites]
      exact List.mem_map.mpr ⟨(x, i), hm, rfl⟩
    · split
      · exact .map fun i _ => wholeIn_binding (machine _ (machineName_coverName _ _))
      · exact .nil
  | call f args ws dest tail =>
    simp only [evAccesses]
    refine .append (.flatMap fun a _ => ?_) ?_
    · cases a with
      | own l => exact allWhole_leaf _ _ l
      | ref q => exact .of_reads (allReads_resolve _ _ _)
    · split
      · exact .map fun i _ => wholeIn_binding (machine _ (machineName_tempName _ _))
      · exact .nil
  | ret s r =>
    simp only [evAccesses]
    exact .flatMap fun l _ => allWhole_leaf _ _ l
  | storeRef r into =>
    simp only [evAccesses]
    exact .nil
  | pop b x =>
    simp only [evAccesses]
    generalize c.body.placeTy c.tc b = t
    refine .append (.of_reads (allReads_resolve _ _ _)) ?_
    refine .cons (wholeIn_word _ _ _) (.cons (wholeIn_word _ _ _) (.cons (wholeIn_word _ _ _)
      (.cons ?_ (.cons wholeIn_placed (.cons (wholeIn_binding (Or.inl (by simp [Ev.valueWrites]))) .nil)))))
    cases t with
    | none => exact wholeIn_empty
    | some t => exact wholeIn_placed
  | share x s t =>
    simp only [evAccesses]
    exact allWhole_leaves _ _ _
  | scopeExit scopes =>
    simp only [evAccesses]
    exact .nil
  | branch p =>
    simp only [evAccesses]
    exact .append (.of_reads (allReads_resolve _ _ _)) (.cons wholeIn_placed .nil)
  | transfer f n =>
    simp only [evAccesses]
    refine .flatMap fun i _ => ?_
    refine .cons (wholeIn_binding (machine _ (machineName_tempName _ _))) ?_
    generalize hp : c.body.params[i]? = pr
    rcases pr with _ | ⟨x, t, m⟩
    · exact .cons wholeIn_empty .nil
    · have hx : Ev.WholeName c.body (Ev.transfer f n) x :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨f, n, i, t, m, rfl, hp⟩)))
      cases m
      · exact .cons (wholeIn_binding hx) .nil
      · exact .cons (wholeIn_binding hx)
          (.cons (wholeIn_binding (machine _ (Creation.entry_machine x))) .nil)
  | start f args dest =>
    simp only [evAccesses]
    exact allWhole_leaves _ _ _
  | join =>
    simp only [evAccesses]
    exact .nil
  | joinOne | input =>
    simp only [evAccesses]
    exact .nil
  | handle x h =>
    simp only [evAccesses]
    exact .append (.of_reads (allReads_resolve _ _ _)) (.cons wholeIn_placed .nil)
  | atomicBegin x h g =>
    simp only [evAccesses]
    exact .append (.of_reads (allReads_resolve _ _ _))
      (.cons wholeIn_placed (.cons (wholeIn_binding (Or.inr (Or.inr (Or.inl ⟨h, g, rfl⟩)))) .nil))
  | atomicEnd x =>
    simp only [evAccesses]
    exact .nil

end WholeNames
end Kernel
