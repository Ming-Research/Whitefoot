module

public import Whitefoot.StateSourceCode

/-!
# The order of a symbolic code's points (part L8)

`topo` places each point of a table after the points its state is computed
from. Over a table that lists no point twice, and whose entries take their
states only from points the order holds, that order is `SymCode.Ordered`
(`ordered_of`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

open Kernel

variable {σ : StateSetting}

/-- Each input of `i` is placed, or is no point of the table. -/
def Waits (known placed : List SPt) (i : Into σ SPt) : Prop := ∀ d ∈ i.deps, d ∈ placed ∨ d ∉ known

/-- Each placed point, the newest first, has an entry whose inputs were placed
before it. -/
def Sound (known : List SPt) (table : List (SPt × Into σ SPt)) : List SPt → Prop
  | [] => True
  | p :: older => (∃ i, (p, i) ∈ table ∧ Waits known older i) ∧ Sound known table older

theorem waits_test (known placed : List SPt) (i : Into σ SPt) :
    (i.deps.all fun d => placed.contains d || !known.contains d) = true ↔ Waits known placed i := by
  simp [Waits, List.all_eq_true]

theorem pass_spec (known : List SPt) (table : List (SPt × Into σ SPt)) :
    ∀ (rest : List (SPt × Into σ SPt)) (acc r : List SPt × List (SPt × Into σ SPt)),
      rest.foldl (fun (acc : List SPt × List (SPt × Into σ SPt)) (qi : SPt × Into σ SPt) =>
        if qi.2.deps.all fun d => acc.1.contains d || !known.contains d then (qi.1 :: acc.1, acc.2)
        else (acc.1, qi :: acc.2)) acc = r →
      (∀ e ∈ rest, e ∈ table) → Sound known table acc.1 →
      Sound known table r.1 ∧
      (r.1 ++ r.2.map (·.1)).Perm (acc.1 ++ acc.2.map (·.1) ++ rest.map (·.1)) ∧
      (∀ e ∈ r.2, e ∈ acc.2 ∨ e ∈ rest) ∧
      r.2.length ≤ acc.2.length + rest.length ∧
      (r.2.length = acc.2.length + rest.length →
        r.1 = acc.1 ∧ (∀ e ∈ rest, ¬ Waits known acc.1 e.2) ∧ r.2 = rest.reverse ++ acc.2) := by
  intro rest
  induction rest with
  | nil =>
    intro acc r h _ sound
    subst h
    simp [sound]
  | cons x rest ih =>
    intro acc r h sub sound
    have subRest : ∀ e ∈ rest, e ∈ table := fun e he => sub e (List.mem_cons_of_mem _ he)
    rw [List.foldl_cons] at h
    by_cases c : (x.2.deps.all fun d => acc.1.contains d || !known.contains d) = true
    · rw [ite_eq_left c] at h
      have sound' : Sound known table (x.1 :: acc.1) :=
        ⟨⟨x.2, sub x List.mem_cons_self, (waits_test known acc.1 x.2).1 c⟩, sound⟩
      obtain ⟨s, perm, mem, le, _⟩ := ih (x.1 :: acc.1, acc.2) r h subRest sound'
      simp only at perm mem le
      refine ⟨s, ?_, ?_, ?_, ?_⟩
      · refine perm.trans ?_
        simp only [List.map_cons, List.cons_append]
        exact List.perm_middle.symm
      · intro e he
        rcases mem e he with h' | h'
        · exact .inl h'
        · exact .inr (List.mem_cons_of_mem _ h')
      · simp only [List.length_cons]; omega
      · intro eq
        simp only [List.length_cons] at eq
        omega
    · rw [ite_eq_right c] at h
      obtain ⟨s, perm, mem, le, same⟩ := ih (acc.1, x :: acc.2) r h subRest sound
      simp only [List.length_cons, List.map_cons] at perm mem le same
      refine ⟨s, ?_, ?_, ?_, ?_⟩
      · refine perm.trans ?_
        simp only [List.map_cons, List.append_assoc, List.cons_append]
        exact List.Perm.append_left _ List.perm_middle.symm
      · intro e he
        rcases mem e he with h' | h'
        · rcases List.mem_cons.1 h' with rfl | h''
          · exact .inr List.mem_cons_self
          · exact .inl h''
        · exact .inr (List.mem_cons_of_mem _ h')
      · simp only [List.length_cons]; omega
      · intro eq
        simp only [List.length_cons] at eq
        obtain ⟨one, none, two⟩ := same (by omega)
        refine ⟨one, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact fun w => c ((waits_test known acc.1 _).2 w)
          · exact none e he
        · rw [two]; simp

theorem go_spec (known : List SPt) (table : List (SPt × Into σ SPt)) (keys : List SPt) :
    ∀ (n : Nat) (placed : List SPt) (rest : List (SPt × Into σ SPt)),
      rest.length < n → (∀ e ∈ rest, e ∈ table) → Sound known table placed →
      (placed ++ rest.map (·.1)).Perm keys →
      ∃ (final : List SPt) (left : List (SPt × Into σ SPt)),
        topoGo known n placed rest = final.reverse ∧ Sound known table final ∧
        (final ++ left.map (·.1)).Perm keys ∧ (∀ e ∈ left, e ∈ table) ∧ (∀ e ∈ left, ¬ Waits known final e.2) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro placed rest lt sub sound perm
    obtain ⟨s, perm', mem, le, same⟩ :=
      pass_spec known table rest (placed, []) (topoPass known placed rest) rfl sub sound
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.zero_add] at perm' le same
    have mem' : ∀ e ∈ (topoPass known placed rest).2, e ∈ rest := by
      intro e he
      rcases mem e he with h | h
      · exact absurd h (List.not_mem_nil)
      · exact h
    by_cases c : ((topoPass known placed rest).2.length == rest.length) = true
    · have eq := eq_of_beq c
      obtain ⟨one, none, two⟩ := same eq
      refine ⟨(topoPass known placed rest).1, (topoPass known placed rest).2, ?_, s, perm'.trans perm,
        fun e he => sub e (mem' e he), ?_⟩
      · simp only [topoGo, c, ite_true]
      · intro e he
        rw [one]
        exact none e (mem' e he)
    · have ne : (topoPass known placed rest).2.length ≠ rest.length := fun h => c (by simp [h])
      have step : topoGo known (n + 1) placed rest =
          topoGo known n (topoPass known placed rest).1 (topoPass known placed rest).2.reverse := by
        simp only [topoGo, c]
        rfl
      rw [step]
      refine ih _ _ ?_ ?_ s ?_
      · rw [List.length_reverse]; omega
      · intro e he
        exact sub e (mem' e (List.mem_reverse.1 he))
      · refine List.Perm.trans ?_ (perm'.trans perm)
        rw [List.map_reverse]
        exact List.Perm.append_left _ (List.reverse_perm _)

theorem sound_split (known : List SPt) (table : List (SPt × Into σ SPt)) :
    ∀ (post : List SPt) (p : SPt) (older : List SPt), Sound known table (post ++ p :: older) →
      ∃ i, (p, i) ∈ table ∧ Waits known older i := by
  intro post
  induction post with
  | nil => intro p older h; exact h.1
  | cons x post ih => intro p older h; exact ih p older h.2

/-- A table that lists no point twice gives each listed point its entry. -/
theorem find_entry : ∀ (table : List (SPt × Into σ SPt)), (table.map (·.1)).Nodup →
    ∀ p i, (p, i) ∈ table → table.find? (·.1 == p) = some (p, i) := by
  intro table
  induction table with
  | nil => intro _ p i h; exact absurd h List.not_mem_nil
  | cons x table ih =>
    intro nodup p i h
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have ne : x.1 ≠ p := fun e => nodup.1 (e ▸ List.mem_map.2 ⟨(p, i), h, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih nodup.2 p i h

theorem into_entry {c : SrcCode σ} (keys : (c.table.map (·.1)).Nodup) {p : SPt} {i : Into σ SPt}
    (h : (p, i) ∈ c.table) : SymCode.into c p = i := by
  show ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = i
  rw [find_entry c.table keys p i h]
  rfl

/-- What `topo` gives of a table that lists no point twice: an order that lists
no point twice, lists each point after those of the table its entry takes a
state from, holds only points of the table, and holds every point of the table
whose entry's inputs it holds. -/
theorem topo_spec (table : List (SPt × Into σ SPt)) (nodup : (table.map (·.1)).Nodup) :
    (topo table).Nodup ∧
    (∀ p ∈ topo table, p ∈ table.map (·.1)) ∧
    (∀ pre p post, topo table = pre ++ p :: post →
      ∃ i, (p, i) ∈ table ∧ Waits (table.map (·.1)) pre i) ∧
    (∀ e ∈ table, (∀ d ∈ e.2.deps, d ∈ topo table) → e.1 ∈ topo table) := by
  obtain ⟨final, left, eq, sound, perm, sub, blocked⟩ :=
    go_spec (table.map (·.1)) table (table.map (·.1)) (table.length + 1) [] table (by omega)
      (fun _ h => h) trivial (by simp)
  have eq' : topo table = final.reverse := eq
  have all : (final ++ left.map (·.1)).Nodup := perm.nodup_iff.2 nodup
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq']
    exact (List.reverse_perm final).nodup_iff.2 (List.nodup_append.1 all).1
  · intro p hp
    rw [eq', List.mem_reverse] at hp
    exact perm.mem_iff.1 (List.mem_append_left _ hp)
  · intro pre p post h
    rw [eq'] at h
    have split : final = post.reverse ++ p :: pre.reverse := by
      have := congrArg List.reverse h
      simpa using this
    obtain ⟨i, mem, waits⟩ := sound_split _ _ post.reverse p pre.reverse (split ▸ sound)
    refine ⟨i, mem, fun d hd => ?_⟩
    rcases waits d hd with h' | h'
    · exact .inl (List.mem_reverse.1 h')
    · exact .inr h'
  · intro e he deps
    rw [eq', List.mem_reverse]
    have key : e.1 ∈ final ++ left.map (·.1) := perm.mem_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩)
    rcases List.mem_append.1 key with h | h
    · exact h
    · obtain ⟨e', he', same⟩ := List.mem_map.1 h
      have one := find_entry table nodup e.1 e.2 he
      have two := find_entry table nodup e'.1 e'.2 (sub e' he')
      rw [same, one] at two
      have entry : e' = e := by
        have h := Option.some.inj two
        obtain ⟨a, b⟩ := e'
        obtain ⟨x, y⟩ := e
        simp only [Prod.mk.injEq] at h same ⊢
        exact ⟨same, h.2.symm⟩
      refine absurd (fun d hd => ?_) (blocked e' he')
      rw [entry] at hd
      have := deps d hd
      rw [eq', List.mem_reverse] at this
      exact .inl this

/-- The order of a code whose table lists no point twice and whose entries
take their states only from points of the order is ordered. -/
theorem ordered_of {c : SrcCode σ} (order : c.order = topo c.table) (nodup : (c.table.map (·.1)).Nodup)
    (fed : ∀ e ∈ c.table, ∀ d ∈ e.2.deps, d ∈ c.order) : SymCode.Ordered c := by
  obtain ⟨one, two, three, four⟩ := topo_spec c.table nodup
  have all : ∀ e ∈ c.table, e.1 ∈ topo c.table := fun e he => four e he (order ▸ fed e he)
  have same : SymCode.order c = topo c.table := order
  refine ⟨?_, ?_, ?_⟩
  · rw [same]; exact one
  · intro pre p post h d hd
    rw [same] at h
    obtain ⟨i, mem, waits⟩ := three pre p post h
    rw [into_entry nodup mem] at hd
    rcases waits d hd with h' | h'
    · exact h'
    · have : d ∈ topo c.table := order ▸ fed (p, i) mem d hd
      exact absurd (two d this) h'
  · intro p h
    rw [same] at h ⊢
    by_cases key : p ∈ c.table.map (·.1)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 key
      exact all e he
    · have none : c.table.find? (·.1 == p) = none := by
        rw [List.find?_eq_none]
        intro e he eq
        exact key (List.mem_map.2 ⟨e, he, eq_of_beq eq⟩)
      have into : SymCode.into c p = .step p [] := by
        show ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = .step p []
        rw [none]
        rfl
      rw [into] at h
      rcases h with h | ⟨d, hd, inside⟩
      · simp [Into.deps] at h
      · simp only [Into.incoming, Into.deps, List.mem_singleton] at hd
        subst hd
        exact absurd (two _ inside) key

/-! ## The states the order gives -/

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β) :
    ∀ (l : List (α × β)), l.lookup k = some v → (k, v) ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x l ih =>
    intro h
    obtain ⟨a, b⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases h
      rw [eq_of_beq eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem mapM_some {α β : Type} (g : α → Option β) : ∀ (l : List α) (r : List β), l.mapM g = some r →
    ∀ x ∈ l, ∃ y, g x = some y := by
  intro l
  induction l with
  | nil => intro _ _ x hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
    intro r h x hx
    rw [List.mapM_cons] at h
    cases ga : g a with
    | none => rw [ga] at h; simp at h
    | some b =>
      rw [ga] at h
      cases gl : l.mapM g with
      | none => rw [gl] at h; simp at h
      | some bs =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨b, ga⟩
        · exact ih bs gl x hx

/-- A transfer gives a state only where each of its inputs has one. -/
theorem transfer_inputs {derives : State σ → Obligation → Bool} {lookup : SPt → Option (State σ)}
    {i : Into σ SPt} {st : State σ} (h : transfer σ derives lookup i = some st) :
    ∀ d ∈ i.deps, ∃ s, lookup d = some s := by
  intro d hd
  obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h
  cases i with
  | entry sig => simp [Into.deps] at hd
  | step p acts =>
    simp only [Into.deps, List.mem_singleton] at hd
    subst hd
    simp only [transferRule, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, _⟩ := h
    exact ⟨s, hs⟩
  | join j f ins =>
    simp only [transferRule] at h
    split at h
    · rename_i fs sts hf hs
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨fs, hf⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
        obtain ⟨y, hy⟩ := mapM_some _ _ _ hs x hx
        obtain ⟨s, hs', _⟩ := Option.map_eq_some_iff.1 hy
        exact ⟨s, hs'⟩
    · cases h
  | header p acts info =>
    simp only [Into.deps, List.mem_singleton] at hd
    subst hd
    simp only [transferRule, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, _⟩ := h
    exact ⟨s, hs⟩
  | continuation p before info after =>
    simp only [Into.deps, List.mem_singleton] at hd
    subst hd
    simp only [transferRule, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, _⟩ := h
    exact ⟨s, hs⟩
  | invariant p acts inv site =>
    simp only [Into.deps, List.mem_singleton] at hd
    subst hd
    simp only [transferRule, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, _⟩ := h
    exact ⟨s, hs⟩

/-- A point with a state is in the order, and so are the points its state is
computed from. -/
theorem states_fed_inputs (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p : SPt) (st : State σ)
    (h : (statesOf c derives).lookup p = some st) :
    p ∈ c.order ∧ ∀ d ∈ (SymCode.into c p).deps, d ∈ c.order ∧
      ∀ e ∈ (SymCode.into c d).deps, e ∈ c.order := by
  have fold : ∀ (l : List SPt), (∀ q ∈ l, q ∈ c.order) → ∀ (acc : List (SPt × State σ)),
      (∀ x ∈ acc, x.1 ∈ c.order ∧ ∀ d ∈ (SymCode.into c x.1).deps, d ∈ c.order ∧
        ∀ e ∈ (SymCode.into c d).deps, e ∈ c.order) →
      ∀ x ∈ l.foldl (fun acc p =>
          match transfer σ derives (fun q => acc.lookup q) (SymCode.into c p) with
          | some st => (p, st) :: acc
          | none => acc) acc,
        x.1 ∈ c.order ∧ ∀ d ∈ (SymCode.into c x.1).deps, d ∈ c.order ∧
        ∀ e ∈ (SymCode.into c d).deps, e ∈ c.order := by
    intro l
    induction l with
    | nil => intro _ acc inv x hx; exact inv x hx
    | cons q l ih =>
      intro sub acc inv x hx
      rw [List.foldl_cons] at hx
      refine ih (fun q' hq => sub q' (List.mem_cons_of_mem _ hq)) _ ?_ x hx
      intro y hy
      split at hy
      · rename_i st' got
        rcases List.mem_cons.1 hy with rfl | hy
        · refine ⟨sub q List.mem_cons_self, fun d hd => ?_⟩
          obtain ⟨s, hs⟩ := transfer_inputs got d hd
          have prior := inv (d, s) (mem_of_lookup d s acc hs)
          exact ⟨prior.1, fun e he => (prior.2 e he).1⟩
        · exact inv y hy
      · exact inv y hy
  exact fold c.order (fun _ h => h) [] (fun x hx => absurd hx List.not_mem_nil) (p, st)
    (mem_of_lookup p st _ h)

theorem states_fed (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p : SPt) (st : State σ)
    (h : (statesOf c derives).lookup p = some st) :
    p ∈ c.order ∧ ∀ d ∈ (SymCode.into c p).deps, d ∈ c.order := by
  have inputs := states_fed_inputs c derives p st h
  exact ⟨inputs.1, fun d hd => (inputs.2 d hd).1⟩

end Kernel.DescribeProof.Formed
