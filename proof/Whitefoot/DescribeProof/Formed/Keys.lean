import Whitefoot.DescribeProof.Formed.Edges
import Whitefoot.DescribeProof.Formed.Order
import Std.Data.String.ToNat

/-!
# What a function's points are named by

The tags of the points a walk passes, and the lists a function's points are
made from: its positions, its edges and the points it reaches from its first
one.
-/

namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Lists -/

theorem nodup_flatMap {α β γ : Type} (key : α → γ) (F : α → List β) : ∀ (l : List α), (l.map key).Nodup →
    (∀ a ∈ l, (F a).Nodup) → (∀ a ∈ l, ∀ b ∈ l, ∀ x, x ∈ F a → x ∈ F b → key a = key b) →
    (l.flatMap F).Nodup
  | [], _, _, _ => by simp
  | a :: rest, keys, each, apart => by
    rw [List.map_cons, List.nodup_cons] at keys
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨each a List.mem_cons_self, nodup_flatMap key F rest keys.2
      (fun b hb => each b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc => apart b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)), ?_⟩
    intro x hx y hy same
    subst same
    obtain ⟨b, hb, hx'⟩ := List.mem_flatMap.1 hy
    exact keys.1 (List.mem_map.2 ⟨b, hb, (apart a List.mem_cons_self b (List.mem_cons_of_mem _ hb) x hx hx').symm⟩)

theorem nodup_map_of {α β γ : Type} {k : α → β} {g : α → γ} {l : List α} (h : (l.map k).Nodup)
    (imp : ∀ a b, g a = g b → k a = k b) : (l.map g).Nodup := by
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp fun ne same => ne (imp _ _ same)

theorem same_of_nodup_map {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b
  | [], _, _, h, _, _, _ => by cases h
  | x :: rest, nodup, a, ha, b, hb, same => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · exact absurd (List.mem_map.2 ⟨b, hb, by rw [← same, ha]⟩) nodup.1
    · exact absurd (List.mem_map.2 ⟨a, ha, by rw [same, hb]⟩) nodup.1
    · exact same_of_nodup_map nodup.2 a ha b hb same

theorem nodup_erased {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.Nodup
  | 0, l, h => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp
  | n + 1, [], _ => by simp
  | n + 1, a :: rest, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun mem => ?_, nodup_erased n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at mem
      simp at mem
    · have := List.length_filter_le (fun b => !b == a) rest
      simp only [List.length_cons] at h
      omega

/-! ## Tags -/

/-- The kind of point a tag names, by its first characters. -/
def tagClass (t : String) : Nat :=
  match t.toList with
  | [] => 0
  | 'e' :: 'n' :: _ => 1
  | 'c' :: _ => 2
  | 'e' :: 'd' :: _ => 3
  | 'h' :: _ => 4
  | 'e' :: 'x' :: _ => 5
  | _ => 6

theorem tagClass_empty : tagClass "" = 0 := by decide

theorem tagClass_entry : tagClass "entry" = 1 := by decide

theorem tagClass_header : tagClass "header" = 4 := by decide

theorem tagClass_entryInvariant (j : Nat) : tagClass s!"entry invariant {j}" = 1 := by
  change tagClass ("entry" ++ " invariant " ++ j.repr) = 1
  unfold tagClass
  rw [String.toList_append, String.toList_append,
    show "entry".toList = ['e', 'n', 't', 'r', 'y'] by decide]
  rfl

theorem tagClass_headerInvariant (j : Nat) : tagClass s!"header invariant {j}" = 4 := by
  change tagClass ("header" ++ " invariant " ++ j.repr) = 4
  unfold tagClass
  rw [String.toList_append, String.toList_append,
    show "header".toList = ['h', 'e', 'a', 'd', 'e', 'r'] by decide]
  rfl

theorem tagClass_call (k : Nat) : tagClass s!"call {k}" = 2 := by
  change tagClass ("call " ++ k.repr) = 2
  unfold tagClass
  rw [String.toList_append, show "call ".toList = ['c', 'a', 'l', 'l', ' '] by decide]
  rfl

theorem tagClass_exit (k : Nat) : tagClass s!"exit {k}" = 5 := by
  change tagClass ("exit " ++ k.repr) = 5
  unfold tagClass
  rw [String.toList_append, show "exit ".toList = ['e', 'x', 'i', 't', ' '] by decide]
  rfl

theorem tagClass_edgeInvariant (k j : Nat) : tagClass s!"{s!"edge {k}"} invariant {j}" = 3 := by
  change tagClass ("edge " ++ k.repr ++ " invariant " ++ j.repr) = 3
  unfold tagClass
  rw [String.toList_append, String.toList_append, String.toList_append,
    show "edge ".toList = ['e', 'd', 'g', 'e', ' '] by decide]
  rfl

theorem append_cancel (a : String) {b c : String} (h : a ++ b = a ++ c) : b = c := by
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact String.toList_injective (List.append_cancel_left this)

theorem repr_of_toList {i j : Nat} (h : i.repr.toList = j.repr.toList) : i = j :=
  Nat.repr_inj.mp (String.toList_injective h)

theorem call_tag {k k' : Nat} (h : s!"call {k}" = s!"call {k'}") : k = k' :=
  Nat.repr_inj.mp (append_cancel "call " h)

theorem exit_tag {k k' : Nat} (h : s!"exit {k}" = s!"exit {k'}") : k = k' :=
  Nat.repr_inj.mp (append_cancel "exit " h)

theorem invariant_tag (label : String) (a b : Nat)
    (h : s!"{label} invariant {a}" = s!"{label} invariant {b}") : a = b :=
  Nat.repr_inj.mp (append_cancel (label ++ " invariant ") h)

theorem cut_at {c : Char} {u v : List Char} : ∀ {a b : List Char}, c ∉ a → c ∉ b →
    a ++ c :: u = b ++ c :: v → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hb, h => absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1)) hb
  | _ :: _, [], ha, _, h => absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm)) ha
  | x :: xs, y :: ys, ha, hb, h => by
    simp only [List.mem_cons, not_or] at ha hb
    obtain ⟨e, he⟩ := List.cons.inj h
    rw [e, cut_at ha.2 hb.2 he]

theorem no_space (n : Nat) : ' ' ∉ n.repr.toList := by
  rw [Nat.toList_repr]
  intro h
  have hd : ' '.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd hd (by decide)

/-- An invariant point of an edge names the edge. -/
theorem edge_tag {k k' j j' : Nat}
    (h : s!"{s!"edge {k}"} invariant {j}" = s!"{s!"edge {k'}"} invariant {j'}") : k = k' := by
  have text := congrArg String.toList h
  change ("edge " ++ k.repr ++ " invariant " ++ j.repr).toList =
    ("edge " ++ k'.repr ++ " invariant " ++ j'.repr).toList at text
  simp only [String.toList_append, List.append_assoc,
    show " invariant ".toList = ' ' :: "invariant ".toList by decide, List.cons_append] at text
  exact repr_of_toList (cut_at (no_space k) (no_space k') (List.append_cancel_left text))

/-! ## The positions and edges of a function -/

theorem positionsIn_mem : ∀ (fuel : Nat) (ss : List Tree) (b x : SPos), x ∈ positionsIn fuel ss b →
    ∃ i t, x = b ++ i :: t
  | 0, _, _, _, h => by simp [positionsIn] at h
  | fuel + 1, ss, b, x, h => by
    simp only [positionsIn, List.mem_flatMap] at h
    obtain ⟨⟨i, s⟩, _, h⟩ := h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨i, [], rfl⟩
    · obtain ⟨⟨k, blk⟩, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨j, t, eq⟩ := positionsIn_mem fuel blk _ x h
      exact ⟨i, k :: j :: t, by rw [eq]; simp⟩

theorem indexed_nodup {α : Type} (l : List α) : (((List.range l.length).zip l).map (·.1)).Nodup := by
  rw [List.map_fst_zip (by simp)]
  exact List.nodup_range

theorem positionsIn_nodup : ∀ (fuel : Nat) (ss : List Tree) (b : SPos), (positionsIn fuel ss b).Nodup
  | 0, _, _ => by simp [positionsIn]
  | fuel + 1, ss, b => by
    simp only [positionsIn]
    refine nodup_flatMap (·.1) _ _ (indexed_nodup ss) (fun ⟨i, s⟩ _ => ?_) (fun ⟨i, s⟩ _ ⟨j, t⟩ _ x hx hy => ?_)
    · simp only
      rw [List.nodup_cons]
      refine ⟨fun mem => ?_, nodup_flatMap (·.1) _ _ (indexed_nodup _)
        (fun ⟨k, blk⟩ _ => positionsIn_nodup fuel blk _) (fun ⟨k, blk⟩ _ ⟨k', blk'⟩ _ x hx hy => ?_)⟩
      · obtain ⟨⟨k, blk⟩, _, h⟩ := List.mem_flatMap.1 mem
        obtain ⟨j, t, eq⟩ := positionsIn_mem fuel blk _ _ h
        have := congrArg List.length eq
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      · obtain ⟨j, t, eq⟩ := positionsIn_mem fuel blk _ x hx
        obtain ⟨j', t', eq'⟩ := positionsIn_mem fuel blk' _ x hy
        rw [eq] at eq'
        simp only [List.append_assoc, List.cons_append, List.nil_append] at eq'
        have tails := List.append_cancel_left eq'
        simp only [List.cons.injEq] at tails
        exact tails.2.1
    · have starts : ∀ (i : Nat) (s : Tree), x ∈ ((b ++ [i]) ::
          ((List.range (blocksOf s).length).zip (blocksOf s)).flatMap
            fun (k, blk) => positionsIn fuel blk (b ++ [i] ++ [k])) → ∃ t, x = b ++ i :: t := by
        intro i s h
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨[], rfl⟩
        · obtain ⟨⟨k, blk⟩, _, h⟩ := List.mem_flatMap.1 h
          obtain ⟨j, t, eq⟩ := positionsIn_mem fuel blk _ x h
          exact ⟨k :: j :: t, by rw [eq]; simp⟩
      obtain ⟨u, eq⟩ := starts i s hx
      obtain ⟨u', eq'⟩ := starts j t hy
      rw [eq] at eq'
      exact (List.cons.inj (List.append_cancel_left eq')).1

theorem phases_nodup (n : Nat) : (List.range 18 ++ (List.range n).map (20 + ·)).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range, ?_, fun x hx y hy same => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} (ne : a ≠ b) (same : 20 + a = 20 + b) => ne (by omega))
      (List.nodup_range (n := n))
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
    have := List.mem_range.1 hx
    omega

/-- No statement is both a return, whose result list has phases of its own,
and a conditional or a `match`, whose blocks have. -/
theorem stmtPhases_nodup (f : SourceFn) (pos : SPos) : (stmtPhases f pos).Nodup := by
  have blocks : ∀ n : Nat, (List.range n).map emptyBlockPhase = (List.range n).map (20 + ·) := fun _ => rfl
  unfold stmtPhases
  cases (stmtAt f.body pos).map (·.stmt) with
  | none => simpa using phases_nodup 0
  | some s =>
    dsimp only
    rw [blocks]
    by_cases ret : s.prod = "return_stmt"
    · have kind : testKind? s = none := by simp [testKind?, valueForm?, ret]
      simpa [ret, kind] using phases_nodup (2 * (s.kids.filter (·.prod == "expr")).length)
    · have listed : (s.prod == "return_stmt") = false := by simpa using ret
      simpa only [listed, Bool.false_eq_true, ite_false, Nat.mul_zero, List.range_zero, List.map_nil,
        List.append_nil] using phases_nodup (if (testKind? s).isSome = true then (blocksOf s).length else 0)

/-- The points a function's edges are taken from. -/
def fnPoints (f : SourceFn) : List SourcePt :=
  (fnPositions f).flatMap fun pos => (stmtPhases f pos).map fun phase => { fn := f.name, pos, phase }

theorem fnPoints_nodup (f : SourceFn) : (fnPoints f).Nodup := by
  refine nodup_flatMap id _ _ (by rw [List.map_id]; exact positionsIn_nodup _ _ _) (fun pos _ => ?_)
    (fun a _ b _ x ha hb => ?_)
  · rw [List.Nodup, List.pairwise_map]
    exact (stmtPhases_nodup f pos).imp fun ne same => ne (by cases same; rfl)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, h⟩ := List.mem_map.1 hb
    cases h
    rfl

/-! ## The points reached from the first -/

theorem reachable_seen (edges : List (SourcePt × SourcePt)) : ∀ (n : Nat) (seen : List SourcePt),
    ∀ x ∈ seen, x ∈ reachableGo edges n seen
  | 0, _, _, h => h
  | n + 1, seen, x, h => by
    simp only [reachableGo]
    split
    · exact h
    · exact reachable_seen edges n _ x (List.mem_append_left _ h)

theorem reachable_more {edges : List (SourcePt × SourcePt)} {seen : List SourcePt} {x : SourcePt}
    (h : x ∈ ((edges.filter fun e => seen.contains e.1 && !seen.contains e.2).map (·.2)).eraseDups) :
    ∃ y ∈ seen, (y, x) ∈ edges := by
  rw [List.mem_eraseDups, List.mem_map] at h
  obtain ⟨⟨y, z⟩, mem, rfl⟩ := h
  rw [List.mem_filter, Bool.and_eq_true] at mem
  exact ⟨y, List.contains_iff_mem.1 mem.2.1, mem.1⟩

theorem reachable_keeps (edges : List (SourcePt × SourcePt)) (P : SourcePt → Prop)
    (step : ∀ e ∈ edges, P e.1 → P e.2) : ∀ (n : Nat) (seen : List SourcePt), (∀ x ∈ seen, P x) →
    ∀ x ∈ reachableGo edges n seen, P x
  | 0, _, h => h
  | n + 1, seen, h => by
    simp only [reachableGo]
    split
    · exact h
    · refine reachable_keeps edges P step n _ fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact h x hx
      · obtain ⟨y, hy, mem⟩ := reachable_more hx
        exact step _ mem (h y hy)

theorem reachable_from (edges : List (SourcePt × SourcePt)) : ∀ (n : Nat) (seen : List SourcePt),
    ∀ x ∈ reachableGo edges n seen, x ∈ seen ∨ ∃ y ∈ reachableGo edges n seen, (y, x) ∈ edges
  | 0, _, _, h => .inl h
  | n + 1, seen, x, h => by
    simp only [reachableGo] at h ⊢
    split at h
    · exact .inl h
    · rename_i nonempty
      simp only [nonempty, Bool.false_eq_true, ite_false]
      rcases reachable_from edges n _ x h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · obtain ⟨y, hy, mem⟩ := reachable_more h
          exact .inr ⟨y, reachable_seen edges n _ y (List.mem_append_left _ hy), mem⟩
      · exact .inr h

end Kernel.DescribeProof.Formed
