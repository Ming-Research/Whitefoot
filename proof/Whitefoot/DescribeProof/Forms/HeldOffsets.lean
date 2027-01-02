module

public import Whitefoot.DescribeProof.Forms.BoundRoots
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.SourceNames

/-!
# What the second row does with a held value (part L8, #2122)

A part move holds the operands of its statement and the offsets inside the
borrowed places. The second row moves a held operand, so no valid reference
selects the binding after that (`spends_atoms`). It reads a held offset, as
it does one written in place [REF-4], and the binding keeps its value. No source
name is that binding's, so no reference is ever formed of it (`IsOffset`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.RootTypes

/-- The name is one that holds an offset. -/
def IsOffset (x : String) : Prop := ∃ n : Nat, x = slotKey (slotText n)

/-- The binding of a held offset has no name a reference is formed of. -/
theorem IsOffset.reserved {x : String} : IsOffset x → ∀ pos : SPos, ¬ OpenName (binderName x pos)
  | ⟨_, eq⟩, pos => by
    rw [eq]
    exact slot_reserved _ pos

/-- After a row, no valid reference selects a binding that holds an offset. -/
theorem IsOffset.unselected {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} (h : DescribeProof.DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {t : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    {x : String} (offset : IsOffset x) (act : ActId) (pos : SPos) :
    Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding act (binderName x pos)) := by
  rw [← after_trace]
  exact (row_unreferred h.static (reached_plain h free reach) ran (offset.reserved pos)).unselected

section Holding

variable {scope : List (String × String)} {ended : List String} {held : List (String × Tree)}

private theorem held_offset (a : Tree) :
    ∀ z ∈ (holdOffset scope ended held a).2, z ∈ held ∨ IsOffset z.1 := by
  unfold holdOffset
  split
  · exact fun _ mem => .inl mem
  · intro z mem
    rcases List.mem_append.1 mem with old | new
    · exact .inl old
    · rw [List.mem_singleton.1 new]
      exact .inr ⟨_, rfl⟩

/-- Every newly held value is an offset, or the operand in its place moves it. -/
theorem holdOperand_uses (a : Tree) :
    ∀ z ∈ (holdOperand scope ended held a).2,
      z ∈ held ∨ IsOffset z.1 ∨ moveOf z.1 = (holdOperand scope ended held a).1 := by
  unfold holdOperand
  split
  · next amp base steps _ =>
    have all := SourceNames.folded
      (I := fun st : List Tree × List (String × Tree) => ∀ z ∈ st.2, z ∈ held ∨ IsOffset z.1)
      steps ([], held) (fun _ mem => .inl mem)
      (f := fun (done, saved) step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, saved) := holdOffset scope ended saved (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, saved) := holdOffset scope ended saved hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], saved)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], saved)
        | _ => (done ++ [step], saved))
      (by
        rintro ⟨done, saved⟩ step _ prior
        dsimp only at prior ⊢
        split
        · next bracket ks rest _ =>
          have offset := held_offset (scope := scope) (ended := ended) (held := saved) (.node "atom" ks)
          revert offset
          generalize holdOffset scope ended saved (.node "atom" ks) = first
          obtain ⟨lo, mid⟩ := first
          intro offset
          dsimp only at offset ⊢
          split
          · next dots hi close =>
            have upper := held_offset (scope := scope) (ended := ended) (held := mid) hi
            revert upper
            generalize holdOffset scope ended mid hi = second
            obtain ⟨up, final⟩ := second
            intro upper z mem
            exact (upper z mem).elim (fun mem => (offset z mem).elim (prior z) .inr) .inr
          · exact fun z mem => (offset z mem).elim (prior z) .inr
        · exact prior)
    exact fun z mem => (all z mem).imp_right .inl
  · unfold holdAtom
    split
    · exact fun _ mem => .inl mem
    · intro z mem
      rcases List.mem_append.1 mem with old | new
      · exact .inl old
      · rw [List.mem_singleton.1 new]
        exact .inr (.inr rfl)

end Holding

/-- An expression of one atom that moves the binding consumes it. -/
theorem spends_one {P : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {x y : String} (straight : r.redirect = [])
    (there : scope.lookup x = some y) {a : Tree} (only : moveOf x ∈ [a]) {k : Held → Row P}
    (rest : ∀ h, Quiet r (k h)) : Spends r (.binding act y) (withAtom prm src act scope fuel a k) := by
  rw [← List.mem_singleton.1 only]
  exact spends_move straight there rest

section Second

variable {scope : List (String × String)} {s e : Tree} {move : PartMove}

/-- What the second row reads for an operand before which none is held: the
operand itself, a borrow of the same mark, or a move of the first held
binding. -/
theorem holdOperand_first (ended : List String) (a : Tree) :
    (holdOperand scope ended [] a).1 = a ∨
      (∃ amp p q, a.kids = [.node "borrow_expr" [amp, p]] ∧
        (holdOperand scope ended [] a).1.kids = [.node "borrow_expr" [amp, q]]) ∨
      (holdOperand scope ended [] a).1 = moveOf s!"#held{0}" := by
  generalize eq : holdOperand scope ended [] a = r
  unfold holdOperand at eq
  split at eq
  · next amp base steps kids =>
    subst eq
    exact .inr (.inl ⟨amp, _, _, kids, rfl⟩)
  · unfold holdAtom at eq
    split at eq
    · subst eq
      exact .inl rfl
    · subst eq
      exact .inr (.inr rfl)

/-- The actual operand list used to rebuild the statement. An in-place
update retains its target at the front of the list, and the operands after it
use the held bindings. -/
theorem second_uses_rest (moves : partMove? scope s = some move) (one : rowExprs s = [e])
    (W : DescribeProof.RootTypes.Written e) :
    ∃ ops, move.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ops.length = (operandsOf e).length ∧ (∀ a ∈ ops, a.prod = "atom") ∧
      (∀ z ∈ move.held, IsOffset z.1 ∨ moveOf z.1 ∈ ops.drop (updateOperands s)) ∧
      (updateOperands s = 0 → ∀ a as, operandsOf e = a :: as →
        ∃ ended bs, ops = (holdOperand scope ended [] a).1 :: bs) := by
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    rw [one] at moves
    let kept := ((operandsOf e).take (updateOperands s)).length
    let I : List Tree → List Tree × List (String × Tree) → Prop :=
      fun pre st => st.1.length = pre.length ∧ (∀ a ∈ st.1, a.prod = "atom") ∧ kept ≤ st.1.length ∧
        (∀ z ∈ st.2, IsOffset z.1 ∨ moveOf z.1 ∈ st.1.drop kept) ∧
        (kept = 0 → (pre = [] ∧ st = ([], [])) ∨
          ∃ a as bs, pre = a :: as ∧ st.1 = (holdOperand scope (owner :: owners) [] a).1 :: bs)
    have slots := folded_along (I := I) ((operandsOf e).drop (updateOperands s))
      ((operandsOf e).take (updateOperands s))
      ((operandsOf e).take (updateOperands s), [])
      ⟨rfl, fun a mem => W.atoms a (List.mem_of_mem_take mem), Nat.le_refl _,
        fun _ mem => absurd mem List.not_mem_nil,
        fun none_ => .inl ⟨List.length_eq_zero_iff.1 none_, by rw [List.length_eq_zero_iff.1 none_]⟩⟩
      (f := fun (done, held) a =>
        let (a', held) := holdOperand scope (owner :: owners) held a
        (done ++ [a'], held))
      (by
        rintro pre ⟨done, held⟩ a ha ⟨len, atoms, low, prior, first⟩
        have prod := (holdOperand_held (scope := scope) (ended := owner :: owners) held
          (W.atoms a (List.mem_of_mem_drop ha))).1
        change done.length = pre.length at len
        change kept ≤ done.length at low
        dsimp only [I]
        have first : kept = 0 → ∃ b as bs, pre ++ [a] = b :: as ∧
            done ++ [(holdOperand scope (owner :: owners) held a).1] =
              (holdOperand scope (owner :: owners) [] b).1 :: bs := fun none_ => by
          rcases first none_ with ⟨rfl, eq⟩ | ⟨b, as, bs, rfl, eq⟩
          · cases eq
            exact ⟨a, [], [], rfl, rfl⟩
          · have eq : done = _ := eq
            exact ⟨b, as ++ [a], bs ++ [(holdOperand scope (owner :: owners) held a).1], rfl, by rw [eq]; rfl⟩
        have uses := holdOperand_uses (scope := scope) (ended := owner :: owners) (held := held) a
        revert prod uses first
        generalize holdOperand scope (owner :: owners) held a = next
        obtain ⟨arg, saved⟩ := next
        intro prod first uses
        refine ⟨by simp [len], ?_, by rw [List.length_append]; omega, ?_, fun none_ => .inr (first none_)⟩
        · intro b mem
          rcases List.mem_append.1 mem with old | last
          · exact atoms b old
          · rw [List.mem_singleton.1 last]
            exact prod
        intro z mem
        rw [List.drop_append_of_le_length low]
        rcases uses z mem with old | offset | new
        · exact (prior z old).imp_right (List.mem_append_left _)
        · exact .inl offset
        · exact .inr (List.mem_append_right _ (List.mem_singleton.2 new)))
    rw [List.take_append_drop] at slots
    subst moves
    refine ⟨_, rfl, slots.1, slots.2.1, fun z mem => ?_, fun none_ a as eq => ?_⟩
    rotate_left
    · rcases slots.2.2.2.2 (by simp only [kept, none_, List.take_zero, List.length_nil]) with
        ⟨empty, _⟩ | ⟨b, bs, cs, full, shape⟩
      · rw [eq] at empty
        cases empty
      · rw [eq] at full
        cases full
        exact ⟨_, cs, shape⟩
    refine (slots.2.2.2.1 z mem).imp_right fun ha => ?_
    have full : kept = updateOperands s := by
      have some_ := List.length_pos_of_mem ha
      rw [List.length_drop, slots.1] at some_
      simp only [kept, List.length_take] at some_ ⊢
      omega
    rw [full] at ha
    exact ha

theorem second_uses_slots (moves : partMove? scope s = some move) (one : rowExprs s = [e])
    (W : DescribeProof.RootTypes.Written e) :
    ∃ ops, move.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ops.length = (operandsOf e).length ∧ (∀ a ∈ ops, a.prod = "atom") ∧
      ∀ z ∈ move.held, IsOffset z.1 ∨ moveOf z.1 ∈ ops := by
  obtain ⟨ops, stmt, len, atoms, uses, _⟩ := second_uses_rest moves one W
  exact ⟨ops, stmt, len, atoms, fun z mem => (uses z mem).imp_right List.mem_of_mem_drop⟩

theorem held_lookup (pos : SPos) {z : String × Tree} (mem : z ∈ move.held) :
    (move.names pos ++ scope).lookup z.1 = some (binderName z.1 pos) := by
  unfold PartMove.names
  generalize move.held = held at mem ⊢
  induction held with
  | nil => cases mem
  | cons h held ih =>
    obtain ⟨x, a⟩ := h
    rw [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases same : z.1 = x
    · rw [same, beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.2 same]
      exact ih ((List.mem_cons.1 mem).resolve_left fun eq => same (congrArg Prod.fst eq))

end Second

end Kernel.FormsProof
