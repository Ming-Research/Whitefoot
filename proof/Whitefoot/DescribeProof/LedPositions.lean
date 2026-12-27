import Whitefoot.DescribeProof.LedCuts

/-!
# Computed entry positions (part L8, #2191)

Each leaf of an arithmetic position binds an entry read in a view.
Keep the interpretation of the leaves in every larger view, including
the one that finally binds the actual offset.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.Frozen StateProof.Iterations

variable {σ : StateSetting}

structure IntegerAt (f : RelFrame σ.toRelSetting) (t : Term) (z : Int) : Prop where
  value : evalVal σ.toRelSetting f t = some (.int z)
  reads : ∀ u ∈ t.reads, readHolds σ.toRelSetting f u = true
  uses : ∀ u ∈ t.readUses [], u.selection = none ∧ u.available σ f

abbrev Bindings := List (String × String)

/-- A binding has a typed operand in the original state. -/
def Inputs (st : State σ) (v : SValuation) (bs : Bindings) : Prop :=
  ∀ b ∈ bs, ∃ x h, b.2 = st.canon x ∧ OperandHolds σ st v x h

theorem Inputs.typed {st V : State σ} {v : SValuation} {bs : Bindings}
    (inputs : Inputs st v bs) (well : st.WellFormed = true) (view : OperandView st V bs) :
    BoundTyped σ st V v bs := by
  intro b mem c t value type
  obtain ⟨x, h, eq, held⟩ := inputs b mem
  obtain ⟨content, _, _, ty, _, fits⟩ := holds_in_view well view held
  rw [eq, content] at value
  rw [eq, ty] at type
  cases value
  cases type
  exact fits

theorem Inputs.bind {st V U : State σ} {v : SValuation} {bs cs : Bindings} {x : String} {h : Held}
    (inputs : Inputs st v bs) (grows : ViewGrows V U bs cs [st.canon x]) (held : OperandHolds σ st v x h) :
    Inputs st v cs := by
  intro b mem
  rcases grows.only b mem with old | new
  · exact inputs b old
  · exact ⟨x, h, List.mem_singleton.1 new, held⟩

/-- Binding an operand can add a version but never an entry read. -/
def OldReads (st V : State σ) : Prop :=
  ∀ n ∈ V.nodes, ∀ x, V.positionMatches n.name (.name x) = true →
    n ∈ st.nodes ∧ st.positionMatches n.name (.name x) = true

theorem OldReads.bind {st V : State σ} {bs prev : Bindings} (old : OldReads st V) (before : OperandView st V prev)
    (root ver y : String) (view : OperandView st (V.bindOperand root ver y).1 bs) :
    OldReads st (V.bindOperand root ver y).1 := by
  have nodes : ∀ n ∈ (V.bindOperand root ver y).1.nodes, n ∈ V.nodes ∨ ∃ w, n.kind = .ver w := by
    unfold State.bindOperand
    rcases termOf_cases V y with ⟨_, _, _, _, eq, _⟩ | eq
    · rw [eq]
      exact fun _ h => .inl h
    · rw [eq]
      dsimp only
      unfold State.declare
      split
      · unfold State.setRoot State.addNode
        split
        · exact fun _ h => .inl h
        · intro n mem
          rcases List.mem_cons.1 mem with rfl | h
          · exact .inr ⟨_, rfl⟩
          · exact .inl h
      · exact fun _ h => .inl h
  intro n mem x matched
  have found := node?_of_mem view.distinct mem
  have fixed := view.unaliased _ (has_of_mem mem)
  unfold State.positionMatches at matched
  rw [fixed, found] at matched
  rcases nodes n mem with h | ⟨w, eq⟩
  · apply old n h x
    unfold State.positionMatches
    rw [before.unaliased _ (has_of_mem h), node?_of_mem before.distinct h]
    exact matched
  · cases n
    cases eq
    cases matched

/-- Names that the comparison can use have the frozen integer value. -/
def EntryReads (st : State σ) (v : SValuation) (d : FormalReads) (eval : Term → Option Int) : Prop :=
  ∀ x ∈ d.params, ∀ n ∈ st.nodes, (σ.range n.ty).isSome = true → st.positionMatches n.name (.name x) = true →
    ∃ b g z, eval (.name x) = some z ∧ OperandHolds σ st v n.name (.owned (.int b g z))

def Interprets (st : State σ) (v : SValuation) (a : ArrivalAt σ) (V : State σ) (bs : Bindings)
    (p : Term) (z : Int) : Prop :=
  ∀ U cs, OperandView st U cs → (∀ n ∈ V.nodes, n ∈ U.nodes) → (∀ b ∈ bs, b ∈ cs) →
    IntegerAt (σ := σ) (viewFrame σ st U v a boundRoot cs) p z

/-- Interpret the term constructed by `atEntry`, without assuming that
the current binding of a parameter still has its original content. -/
theorem at_entry {st later : State σ} {v w : SValuation} (a : ArrivalAt σ) (entry : Store)
    {d : FormalReads} (well : st.WellFormed = true)
    (names : EntryReads st v d (frozenIndex later entry (evalAll σ w later) d))
    (t : Term) {V U : State σ} {bs : Bindings} {p : Term}
    (view : OperandView st V bs) (old : OldReads st V) (inputs : Inputs st v bs)
    (made : t.atEntry d V = some (U, p)) :
    ∃ cs z, OperandView st U cs ∧ OldReads st U ∧ Inputs st v cs ∧
      (∀ n ∈ V.nodes, n ∈ U.nodes) ∧ (∀ b ∈ bs, b ∈ cs) ∧
      frozenIndex later entry (evalAll σ w later) d t.norm = some z ∧ Interprets st v a U cs p z := by
  cases t with
  | lit b g z =>
    simp only [Term.atEntry, Option.some.injEq, Prod.mk.injEq] at made
    obtain ⟨rfl, rfl⟩ := made
    refine ⟨bs, z, view, old, inputs, fun _ h => h, fun _ h => h, rfl, ?_⟩
    intro T ds _ _ _
    exact ⟨rfl, by simp [Term.reads, Term.norm, Term.normAt, Term.formedReads],
      by simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn]⟩
  | name x =>
    simp only [Term.atEntry, guard, Bool.and_eq_true, Option.bind_eq_bind] at made
    split at made
    · rename_i allowed
      simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨n, found, eq⟩ := made
      have both := List.find?_some found
      simp only [Bool.and_eq_true] at both
      obtain ⟨mem, same⟩ := old n (List.mem_of_find?_eq_some found) x both.1
      obtain ⟨b, g, z, frozen, held⟩ := names x (List.contains_iff_mem.1 allowed.1.2) n mem both.2 same
      obtain ⟨cs, next, grows, read⟩ := bindOperandViews σ st V bs "the position" "the position's version" n.name
        view (madeName_of (by decide)) (madeName_of (by decide))
        (by rw [view.canon]; exact view.has (has_of_content held.1))
      have kept := old.bind view _ _ _ next
      rw [eq] at kept next grows read
      refine ⟨cs, z, next, kept, inputs.bind grows held, grows.nodes, grows.bound, frozen, ?_⟩
      intro T ds ext nodes bindings
      have read' : ReadsValue T ds p (st.canon n.name) := by
        rcases read with ⟨r, h, m⟩ | ⟨i, j, k, ty, h, m⟩
        · exact .inl ⟨r, h, bindings _ m⟩
        · exact .inr ⟨i, j, k, ty, h, nodes _ m⟩
      obtain ⟨value, _, _, ty, _⟩ := holds_in_view well ext held
      have term := ReadsValue.holds (a := a) (root := boundRoot) ext read' value ty
      exact ⟨term.value, term.reads, term.uses⟩
    · cases made
  | add l r | sub l r | mul l r =>
    all_goals
      simp only [Term.atEntry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at made
      obtain ⟨⟨M, q⟩, left, ⟨N, u⟩, right, eq⟩ := made
      cases eq
      obtain ⟨ms, i, mid, old', inputs', ns, bs', hi, li⟩ := at_entry a entry well names l view old inputs left
      obtain ⟨cs, j, last, old'', inputs'', ns', cs', hj, rj⟩ := at_entry a entry well names r mid old' inputs' right
      unfold frozenIndex evalInt Term.norm at hi hj ⊢
      simp only [Term.normAt, evalVal, hi, hj, Option.bind_some, Val.asInt]
      refine ⟨cs, _, last, old'', inputs'', fun n h => ns' n (ns n h), fun b h => cs' b (bs' b h), rfl, ?_⟩
      · intro T ds ext nodes bindings
        have one := li T ds ext (fun n h => nodes n (ns' n h)) (fun b h => bindings b (cs' b h))
        have two := rj T ds ext nodes bindings
        refine ⟨?_, ?_, ?_⟩
        · rw [evalVal, one.value, two.value]
          rfl
        · intro item h
          rcases List.mem_append.1 (show item ∈ q.reads ++ u.reads from h) with h | h
          · exact one.reads item h
          · exact two.reads item h
        · intro use h
          rcases List.mem_append.1 (show use ∈ q.readUses [] ++ u.readUses [] from h) with h | h
          · exact one.uses use h
          · exact two.uses use h
  | flt .. | entry .. | field .. | payload .. | deref .. | index .. | measure .. | row .. => cases made
termination_by sizeOf t


/-- The comparison is made after binding the offset, so use the
interpretation of the arithmetic in that last view. -/
theorem computed_index (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {st later : State σ} {v w : SValuation}
    {a : ArrivalAt σ} {entry : Store} {d : FormalReads} {x : String} {b : Nat} {g : Bool} {z : Int}
    {t p : Term} {V : State σ} (well : st.WellFormed = true) (covers : CoversUnder σ st a v)
    (folds : StoresFold a) (names : EntryReads st v d (frozenIndex later entry (evalAll σ w later) d))
    (held : OperandHolds σ st v x (.owned (.int b g z))) (made : t.atEntry d st = some (V, p))
    (asked : askRel derives (V.bindOperand "the offset" "the offset's version" x).1
      (.cmp .eq (V.bindOperand "the offset" "the offset's version" x).2 p) = []) :
    frozenIndex later entry (evalAll σ w later) d t.norm = some z := by
  obtain ⟨bs, k, view, _, inputs, _, _, frozen, reads⟩ :=
    at_entry a entry well names t (OperandView.refl well) (fun _ h _ eq => ⟨h, eq⟩) (by simp [Inputs]) made
  obtain ⟨cs, last, grows, offset⟩ := bindOperandViews σ st V bs "the offset" "the offset's version" x view
    (madeName_of (by decide)) (madeName_of (by decide)) (by rw [view.canon]; exact view.has (has_of_content held.1))
  have model := view_models laws well covers folds last ((inputs.bind grows held).typed well last) boundRoot
  have right := reads _ _ last grows.nodes grows.bound
  obtain ⟨content, _, _, ty, _⟩ := holds_in_view well last held
  have left := ReadsValue.holds (a := a) (root := boundRoot) last offset content ty
  have result := derived_holds sound model (askRel_nil asked) (by
    intro u h
    rcases List.mem_append.1 (show u ∈ (V.bindOperand "the offset" "the offset's version" x).2.reads ++
        p.reads from h) with h | h
    · exact left.reads _ h
    · exact right.reads _ h) (by
    intro u h
    rcases List.mem_append.1 (show u ∈ (V.bindOperand "the offset" "the offset's version" x).2.readUses [] ++
        p.readUses [] from h) with h | h
    · exact left.uses _ h
    · exact right.uses _ h)
  have eq : z = k := by simpa [evalRel, left.value, Val.ofOwned, right.value, Cmp.eval] using result
  exact eq.symm ▸ frozen

theorem position (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {st later : State σ} {v w : SValuation}
    {a : ArrivalAt σ} {entry : Store} {d : FormalReads} {x : String} {b : Nat} {g : Bool} {z : Int}
    (well : st.WellFormed = true) (after : later.WellFormed = true) (covers : CoversUnder σ st a v)
    (folds : StoresFold a) (names : EntryReads st v d (frozenIndex later entry (evalAll σ w later) d))
    (held : OperandHolds σ st v x (.owned (.int b g z))) (offset : offsetAt later w x = some z)
    (node : st.node? (st.canon x) = later.node? (later.canon x)) :
    Positions (offsetAt later w) (frozenIndex later entry (evalAll σ w later) d) (st.isPosition derives d)
      (.index x) := by
  rintro i eq
  cases eq
  refine ⟨by rw [offset]; rfl, ?_⟩
  intro t same
  unfold State.isPosition at same
  rw [Bool.or_eq_true] at same
  rcases same with direct | derived
  · have agrees := direct_index after entry d node offset direct
    have shape : t.norm = t ∧ t.direct = true := by
      unfold State.positionMatches at direct
      split at direct <;> first | exact ⟨rfl, rfl⟩ | contradiction
    unfold keptStep
    rw [shape.1, shape.2]
    split
    · exact agrees _ (by assumption)
    · exact True.intro
  · split at derived
    · next V p made =>
      have frozen := computed_index laws sound well covers folds names held made (List.isEmpty_iff.1 derived)
      unfold keptStep
      rw [frozen]
      exact offset
    · cases derived

end Kernel.LedAlike
