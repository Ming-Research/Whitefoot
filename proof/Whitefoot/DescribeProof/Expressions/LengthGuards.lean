import Whitefoot.DescribeProof.Expressions.LengthStages
import Whitefoot.DescribeProof.KnownReferents.Holds
import Whitefoot.StateProof.Edges

/-!
# Counts before an atomic guard (#2272)

The atomic opening is allowed to replace the store at the state root.
Its base node contains an owned value. The binding that follows holds
a plain reference, so neither act adds a range.
-/

namespace Kernel.DescribeProof

open FormsProof Formed StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting} {st : State σ} {root ver name site : String} {ty : σ.Ty}

theorem KeepsCounts.atomic (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : (Act.atomic root ver ty site).formedIn st = true) :
    KeepsCounts st [.atomic root ver ty site] := by
  intro a b prior out taken admitted counts
  obtain ⟨w, holds, _⟩ := admitted
  obtain ⟨v, batch, _, _, _, step, _⟩ := from_one taken w holds
  obtain ⟨p, _, placed, _, _, _, off, _, _, _, _, _, empty, _⟩ := step
  have shape := atomic_shape well formed
  have after := ((transfersExtend σ (fun _ _ => false) laws).2.1 st _ well formed).2
  have node : (⟨ver, .ver .base, ty⟩ : SNode σ) ∈ (st.perform (.atomic root ver ty site)).nodes := by
    rw [shape.nodes]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have owned : b.store.get? p = ((v.supply batch).base ver).map Held.owned :=
    placed.trans (node_content after _ node)
  apply StoreCounts.of_roots
  intro r h got
  by_cases eq : r = p.root
  · subst r
    obtain ⟨r, ps⟩ := p
    change ps = [] at empty
    subst ps
    change b.store.root? r = _ at owned
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 (owned.symm.trans got)
    trivial
  · exact counts ⟨r, []⟩ h ((off ⟨r, []⟩ eq).symm.trans got)

theorem OperandCount.plain {path : SPath} (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : (Act.form name root path ty none).formedIn st = true) :
    OperandCount st [.form name root path ty none] name := by
  intro a b prior out _ _ w _ _ h value
  obtain ⟨t, canon, node, _, _, cond, choice, plain⟩ := KnownReferents.formed_ref formed
  have after := ((transfersExtend σ (fun _ _ => false) laws).2.1 st _ well formed).2
  change contentIn (evalAll σ w (st.perform (.form name root path ty none)))
    ((st.perform (.form name root path ty none)).canon name) = some h at value
  rw [canon] at value
  cases h with
  | owned | ref => trivial
  | range => exact False.elim (KnownReferents.plain_not_range after node cond choice plain value _ _ _ rfl)

theorem OperandCount.projected {ref : String} {path : SPath} (laws : StateLaws σ)
    (well : st.WellFormed = true) (formed : (Act.refPart name ref path ty).formedIn st = true) :
    OperandCount st [.refPart name ref path ty] name := by
  intro a b prior out _ _ w _ _ h value
  let T := st.perform (.refPart name ref path ty)
  let ts := (st.targetsOf st.nodes.length ref).filterMap (st.partTarget (st.canon ref) (path.canonical st.canon))
  have after : T.WellFormed = true := (RootTypes.perform_wf laws (wellFormed_iff.1 well) formed).wellFormed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have fresh := fresh_name formed.1.1.1.1.1
  have node : T.node? name = some ⟨name, .val (.ref ts), ty⟩ := by
    change (st.addValue name (.ref ts) ty).node? name = _
    unfold State.node?
    rw [addValue_nodes]
    exact addNode_node?_self st name _ ty fresh.new
  change contentIn (evalAll σ w T) (T.canon name) = some h at value
  rw [KnownReferents.node_alias (wellFormed_iff.1 after) node] at value
  cases h with
  | owned | ref => trivial
  | range =>
    have got := val_content after (node?_mem node).1 rfl value
    unfold nodeContent at got
    dsimp only at got
    split at got
    · next t selected =>
      apply False.elim
      refine KnownReferents.projection_not_range (st := T) ?_ got
      obtain ⟨parent, _, eq⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some selected)
      unfold State.partTarget at eq
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
      cases parent.capture <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩
    · cases got

theorem OperandCount.forming (laws : StateLaws σ) (well : st.WellFormed = true)
    {q : PlaceAt} {how : Option (Tree × MeasureRead)} {act : Act σ}
    (made : q.forming name ty how = some act) (formed : act.formedIn st = true) :
    OperandCount st [act] name := by
  unfold PlaceAt.forming at made
  split at made
  · cases made
    exact .plain laws well formed
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    exact .projected laws well formed

/-- All object bindings precede the guard. Each triple acts on the
state left by the earlier handles, including aliases of one object. -/
theorem state_binds_counted (laws : StateLaws σ) {sp : SourceStateParams σ} {rd : ActReads σ}
    {tag : Nat → String → String} {items : List ((Tree × String × String) × Nat)} {acts : List (Act σ)}
    (binds : stateBinds sp rd tag items = some acts)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true) :
    KeepsCounts st acts ∧ ∀ act ∈ acts, readsLength act = false := by
  induction items generalizing st acts with
  | nil =>
    rw [stateBinds] at binds
    cases binds
    exact ⟨.operands operand_nil, fun _ mem => nomatch mem⟩
  | cons item rest ih =>
    obtain ⟨⟨target, x, binder⟩, i⟩ := item
    rw [stateBinds] at binds
    obtain ⟨_, _, binds⟩ := Option.bind_eq_some_iff.mp binds
    obtain ⟨sty, _, binds⟩ := Option.bind_eq_some_iff.mp binds
    obtain ⟨rty, _, binds⟩ := Option.bind_eq_some_iff.mp binds
    dsimp only at binds
    obtain ⟨more, later, binds⟩ := Option.bind_eq_some_iff.mp binds
    cases binds
    rw [actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨tail, no⟩ := ih later (acts_wellFormed laws well formed.1) formed.2
    have head := formed.1
    simp only [State.actsFormed, Bool.and_eq_true] at head
    have opened := KeepsCounts.atomic laws well head.1
    have next := ((transfersExtend σ (fun _ _ => false) laws).2.1 st _ well head.1).2
    have bound := (OperandCount.plain laws next head.2.1).bind (operand_one rfl) x binder (tag i "binding")
    refine ⟨(opened.append bound).append tail, ?_⟩
    intro act mem
    rcases List.mem_append.1 mem with first | last
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl <;> rfl
    · exact no act last

theorem handle_lengths {rd : ActReads σ} {fuel : Nat} {tag : Nat → String → String} :
    ∀ {items : List (Tree × Nat)} {acts}, handleReads rd fuel tag items = some acts →
      OperandActs acts ∧ LengthWalk rd acts
  | [], _, h => by rw [handleReads] at h; cases h; exact ⟨operand_nil, length_nil⟩
  | (_, _) :: rest, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨_, _⟩, place, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · obtain ⟨_, later, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨ops, walk⟩ := handle_lengths later
      exact ⟨operand_append ((operand_walks rd fuel).place _ _ _ place) (operand_cons rfl ops),
        length_append ((length_walks rd fuel).place _ _ _ place) (length_cons rfl walk)⟩
    · cases h

/-- Handle evaluation reads in the original scope. Only a length
inside the guard can see the atomic bindings. -/
theorem atomic_length_at (laws : StateLaws σ) (well : st.WellFormed = true)
    {sp : SourceStateParams σ} {rd guardRd : ActReads σ} {fuel : Nat} {tag : Nat → String → String}
    {handles : List (Tree × Nat)} {items : List ((Tree × String × String) × Nat)}
    {reads binds gs before after : List (Act σ)} {ref : String}
    (read : handleReads rd fuel tag handles = some reads)
    (bound : stateBinds sp rd tag items = some binds)
    (formed : st.actsFormed (reads ++ binds ++ gs) = true)
    (guarded : LengthStages guardRd (st.applyAll (reads ++ binds)) gs)
    (cut : reads ++ binds ++ gs = before ++ .lengthOf name ref :: after) :
    LengthAt rd st before name ref ∨ LengthAt guardRd st before name ref := by
  obtain ⟨ops, walk⟩ := handle_lengths read
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨kept, free⟩ := state_binds_counted laws bound (acts_wellFormed laws well formed.1.1) formed.1.2
  rcases length_split cut with ⟨tail, left⟩ | ⟨inside, rfl, right⟩
  · exact .inl (((LengthStages.operands (st := st) ops walk).ending free) before tail name ref left)
  · have initial : KeepsCounts st reads := .operands ops
    exact .inr (LengthAt.after (initial.append kept) (guarded inside after name ref right))

end Kernel.DescribeProof
