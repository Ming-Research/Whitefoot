module

public import Whitefoot.ConcurrencyProof.BorrowMember

/-! # Inserting outside events after formation [REF-1, EXEC-4]

The common prefix includes formation. Replay keeps the suffix of the
operand evaluation. Inserting events in between requires checking each
holder and the statement that opened its state.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

variable {P : Type} {pre extra tail : History} {ls : List Link} {since : Nat}
  {opening : Option Opening} {m n : Machine P} {s t : Store} {b : Loan}

/-- An unchanged lookup is insufficient. Exclude covering writes and
consumes in the actual step, and account separately for scope ends. -/
theorem Intact.ofWrites {events : List Event}
    (away : ∀ l ∈ ls, ∀ e ∈ events, ∀ a, e.kind = .access a → a.writes = true →
      a.place.covers l.place = false)
    (scope : ∀ l ∈ ls, ∀ e ∈ events, ∀ rs, e.kind = .scopeEnd rs →
      rs.contains l.place.root = false) : Intact ls events := by
  intro l hl e he
  cases kind : e.kind with
  | access a =>
    have clear := away l hl e he a kind
    cases k : a.kind with
    | read => simp [Link.survives, invEvOf, kind, k]
    | write => simp [Link.survives, invEvOf, kind, k, clear (by simp [Access.writes, k])]
    | consume =>
      have separate := clear (by simp [Access.writes, k])
      cases mark : a.updateTarget <;> simp [Link.survives, invEvOf, kind, k, mark, separate]
  | scopeEnd rs => simpa [Link.survives, invEvOf, kind] using scope l hl e he rs kind
  | _ => simp [Link.survives, invEvOf, kind]

theorem Intact.ofFootprint (away : ∀ l ∈ ls, ¬ InFootprint m n l.place)
    (scope : ∀ l ∈ ls, ∀ e ∈ stepEvents m n, ∀ rs, e.kind = .scopeEnd rs →
      rs.contains l.place.root = false) : Intact ls (stepEvents m n) := by
  refine Intact.ofWrites ?_ scope
  intro l hl e he a kind writes
  apply Bool.eq_false_iff.mpr
  intro cover
  exact away l hl (.inl ⟨e, he, a, kind, writes, by simp [Place.overlaps, cover]⟩)

theorem Intact.insert (old : Intact ls ((pre ++ tail).toList.drop since))
    (past : since ≤ pre.size) (added : Intact ls extra.toList) :
    Intact ls ((pre ++ (extra ++ tail)).toList.drop since) := by
  have le : since ≤ pre.toList.length := by simpa using past
  rw [Array.toList_append, List.drop_append_of_le_length le] at old
  rw [Array.toList_append, List.drop_append_of_le_length le, Array.toList_append]
  refine old.prefix.append (added.append ?_)
  exact fun l hl e he => old l hl e (List.mem_append_right _ he)

/-- Check the owner as well as the object. The index of the original
begin event stays fixed because it precedes the insertion. -/
def KeepsOpening (ls : List Link) (opening : Option Opening) (extra : History) : Prop :=
  ∀ l ∈ ls, ∀ u, l.place.root = .state u → ∀ a, opening = some a →
    extra.toList.any (fun e => e.strand == a.owner && e.kind == .atomicEnd u) = false

/-- The child cannot complete an atomic statement, including on a
run with varied copies. Use the paired trace only for its events. -/
theorem KeepsOpening.ofChild {C Q : Type} [Code C P] {c : C} {env : Env}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
    {b : MemberSite P} {z : StrandId} {key : MemberKey}
    (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) (legal : b.CopyStarts T z s)
    (run : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } n) :
    KeepsOpening ls opening (stepEvents b.start n).toArray := by
  intro l _ u _ a _
  rw [List.toList_toArray]
  refine List.any_eq_false.mpr fun e he => ?_
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp he
  rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at found
  have event := ReplaySides.variedEvents facts occ starts live legal run (b.start.trace.size + i) e
    (Nat.le_add_right _ _) found
  rw [beq_eq_false_iff_ne.mpr (event.noEnd u), Bool.and_false]
  exact Bool.false_ne_true

theorem scopeInsert (old : inScope ls opening since (pre ++ tail) = true)
    (past : since ≤ pre.size) (added : KeepsOpening ls opening extra) :
    inScope ls opening since (pre ++ (extra ++ tail)) = true := by
  unfold inScope at old ⊢
  apply List.all_eq_true.mpr
  intro l hl
  have check := List.all_eq_true.mp old l hl
  cases root : l.place.root with
  | state u =>
    simp only [root] at check
    cases opening with
    | none => cases check
    | some a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at check ⊢
      obtain ⟨⟨early, began⟩, unclosed⟩ := check
      have lt := Nat.lt_of_lt_of_le early past
      have same : ∀ rest : History, (pre ++ rest)[a.index]? = pre[a.index]? := by
        intro rest
        refine getElem?_of_prefix ?_ lt
        rw [Array.toList_append]
        exact ⟨_, rfl⟩
      refine ⟨⟨early, ?_⟩, ?_⟩
      · rw [same] at began ⊢
        exact began
      · have le : a.index + 1 ≤ pre.toList.length := by
          rw [Array.length_toList]
          exact lt
        rw [Array.toList_append, List.drop_append_of_le_length le, List.any_append] at unclosed
        rw [Array.toList_append, List.drop_append_of_le_length le, Array.toList_append,
          List.any_append, List.any_append, added l hl u root a rfl]
        simpa using unclosed
  | _ => rfl

/-- The comparison supplies the actual store occurrence separately
from the lookup after replaying the operand edits. -/
structure ReplayLinks (m : Machine P) (t : Store) (extra : History)
    (ls : List Link) (opening : Option Opening) : Prop where
  events : Intact ls extra.toList
  scope : KeepsOpening ls opening extra
  lookup : ∀ l ∈ ls, l.atStore m.store ∧ l.atStore t ∧ Kind m l.obj .frozen

theorem ReplayLinks.ofAgreement
    (same : ∀ l ∈ ls, l.agreed m n)
    (events : Intact ls extra.toList) (scope : KeepsOpening ls opening extra)
    (edits : ∀ l ∈ ls, t.get? l.place = m.store.get? l.place)
    (kinds : ∀ l ∈ ls, Kind m l.obj .frozen) : ReplayLinks m t extra ls opening := by
  refine ⟨events, scope, ?_⟩
  intro l hl
  have get := (same l hl).2.1
  exact ⟨get, (edits l hl).trans get, kinds l hl⟩

theorem Protected.insert (old : Protected n s (pre ++ tail) b)
    (retained : Retained b s (pre ++ tail)) (past : b.since ≤ pre.size)
    (selected : ReplayLinks m t extra b.links b.opening)
    (others : ∀ (idx : Nat) (d : Dependency), b.others[idx]? = some d →
      ReplayLinks m t extra d.links d.opening) :
    Retained b t (pre ++ (extra ++ tail)) ∧ Protected m t (pre ++ (extra ++ tail)) b := by
  refine ⟨⟨?_, retained.continuous.insert past selected.events,
    fun l hl => (selected.lookup l hl).2.1⟩,
    old.complete, scopeInsert old.scope past selected.scope, ?_⟩
  · simp only [Array.size_append]
    omega
  intro d hd
  obtain ⟨idx, occ⟩ := List.mem_iff_getElem?.mp hd
  have replay := others idx d occ
  obtain ⟨path, le, scope, safe, look⟩ := old.dependencies d hd
  have earlier := Nat.le_trans le past
  exact ⟨path, le, scopeInsert scope earlier replay.scope, safe.insert earlier replay.events,
    fun l hl => ⟨(look l hl).1, replay.lookup l hl⟩⟩

end Kernel.FrozenBorrow
