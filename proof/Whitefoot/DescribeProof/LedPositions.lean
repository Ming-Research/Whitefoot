module

public import Whitefoot.DescribeProof.LedCuts
public import Whitefoot.StateProof.Header.Binder

/-!
# Computed entry positions (part L8, #2191)

Each leaf of an arithmetic position binds an entry read in a view.
Keep the interpretation of the leaves in every larger view, including
the one that finally binds the actual offset.
-/

@[expose] public section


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
      dsimp only
      split
      · dsimp only [State.setRoot]
        unfold State.addNode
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
      simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at made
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
  | _ => cases made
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


/-- The entry frame may omit parameters that have no content. A
parameter with content and type is found under its own name. -/
theorem find_parameter {τ : RelSetting} (make : String → Option (RootEntry τ))
    (named : ∀ y e, make y = some e → e.name = y) {x : String} {e : RootEntry τ}
    (made : make x = some e) (xs : List String) (mem : x ∈ xs) :
    (xs.filterMap make).find? (·.name == x) = some e := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y
      simp [made, named _ _ made]
    · have rest := ih ((List.mem_cons.1 mem).resolve_left (Ne.symm eq))
      cases h : make y with
      | none => simp [h, rest]
      | some r => simp [h, named _ _ h, eq, rest]

theorem frozen_of_content {st : State σ} {v : SValuation} {d : FormalReads} {x : String}
    {b : Nat} {g : Bool} {z : Int} (entry : Store) (param : x ∈ d.params)
    (content : contentIn (evalAll σ v st) (entryVerName x) = some (.owned (.int b g z))) :
    frozenIndex st entry (evalAll σ v st) d (.name x) = some z := by
  obtain ⟨ty, type⟩ := tyOf_of_has (has_of_content content)
  let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
  let make := fun y => match st.tyOf (entryVerName y), contentIn (evalAll σ v st) (entryVerName y) with
    | some t, some h => some (⟨y, .binding ([], 0) y, h, t⟩ : RootEntry τ)
    | _, _ => none
  have named : ∀ y e, make y = some e → e.name = y := by
    intro y e eq
    unfold make at eq
    split at eq <;> cases eq
    rfl
  have made : make x = some ⟨x, .binding ([], 0) x, .owned (.int b g z), ty⟩ := by
    simp [make, type, content]
  have found := find_parameter make named made d.params param
  let f : RelFrame τ := { entry, now := entry, history := (), roots := d.params.filterMap make }
  change evalInt τ f (.name x) = some z
  change f.lookup x = _ at found
  simp only [evalInt, evalVal, show f.bound = [] from rfl, List.lookup_nil, found]
  rfl

/-- A typed read of a whole entry version still denotes that integer
in the later frame, even if the current binding has changed. -/
theorem entry_reads {st later : State σ} {v w : SValuation} (entry : Store)
    (d : FormalReads) (well : st.WellFormed = true) (past : Earlier st v later w)
    (typed : ∀ n ∈ st.nodes, ∀ x ∈ d.params, n.kind = .val (.read (entryVerName x) []) →
      (σ.range n.ty).isSome = true →
      ∃ h, contentIn (evalAll σ v st) n.name = some h ∧ typedHeld σ h n.ty = true) :
    EntryReads st v d (frozenIndex later entry (evalAll σ w later) d) := by
  intro x param n mem range same
  have fixed := canon_of_has well (has_of_mem mem)
  unfold State.positionMatches at same
  rw [fixed, node?_of_mem (wf_parts well).1 mem] at same
  have kind : n.kind = .val (.read (entryVerName x) []) := by
    split at same
    · contradiction
    · next node term =>
      cases term
      cases node
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      simp [same.1]
    · cases same
  obtain ⟨h, value, fits⟩ := typed n mem x param kind range
  obtain ⟨b, g, z, rfl⟩ := HeaderBinder.int_of_range range fits
  have from_ := val_content well mem kind value
  have original : contentIn (evalAll σ v st) (entryVerName x) = some (.owned (.int b g z)) := by
    unfold nodeContent at from_
    rw [kind] at from_
    exact from_
  refine ⟨b, g, z, frozen_of_content entry param ((past.value (has_of_content original)).symm.trans original), ?_⟩
  rw [OperandHolds, fixed]
  exact ⟨value, n.ty, tyOf_of_mem (wf_parts well).1 mem, fits⟩

/-- Comparison in one arrival. Both sides of every equality have an
integer value in the view used for the derivation. -/
def equalHere (idx : String → Option Int) (eval : Term → Option Int) (x : String) (t : Term) : Bool :=
  (idx x).isSome && idx x == eval t.norm

structure TestAt (f : RelFrame σ.toRelSetting) (r : Rel) (b : Bool) : Prop where
  value : evalRel σ.toRelSetting f r = some b
  reads : ∀ t ∈ r.reads, readHolds σ.toRelSetting f t = true
  uses : ∀ u ∈ r.readUses [], u.selection = none ∧ u.available σ f

theorem test_view {st later : State σ} {v w : SValuation} (a : ArrivalAt σ) (entry : Store)
    {d : FormalReads} (well : st.WellFormed = true)
    (names : EntryReads st v d (frozenIndex later entry (evalAll σ w later) d))
    {xs : List String} (actual : ∀ i ∈ xs, ∃ b g z, offsetAt later w i = some z ∧
      OperandHolds σ st v i (.owned (.int b g z)))
    (test : PositionTest) {V U : State σ} {bs : Bindings} {p : Rel}
    (view : OperandView st V bs) (old : OldReads st V) (inputs : Inputs st v bs)
    (made : test.relation d xs V = some (U, p)) :
    ∃ cs, OperandView st U cs ∧ OldReads st U ∧ Inputs st v cs ∧
      (∀ n ∈ V.nodes, n ∈ U.nodes) ∧ (∀ b ∈ bs, b ∈ cs) ∧
      ∀ T ds, OperandView st T ds → (∀ n ∈ U.nodes, n ∈ T.nodes) → (∀ b ∈ cs, b ∈ ds) →
      TestAt (σ := σ) (viewFrame σ st T v a boundRoot ds) p
        (test.holds (equalHere (offsetAt later w) (frozenIndex later entry (evalAll σ w later) d))) := by
  induction test generalizing V U bs p with
  | equal x t =>
    simp only [PositionTest.relation, guard, Option.bind_eq_bind] at made
    split at made
    · rename_i member
      obtain ⟨b, g, z, here, held⟩ := actual x (List.contains_iff_mem.1 member)
      simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨⟨M, q⟩, built, eq⟩ := made
      cases eq
      obtain ⟨ms, k, mid, prior, ins, ns, bs', frozen, right⟩ :=
        at_entry a entry well names t view old inputs built
      obtain ⟨cs, last, grows, read⟩ := bindOperandViews σ st M ms "the offset" "the offset's version" x mid
        (madeName_of (by decide)) (madeName_of (by decide))
        (by rw [mid.canon]; exact mid.has (has_of_content held.1))
      refine ⟨cs, last, prior.bind mid _ _ _ last, ins.bind grows held,
        fun n h => grows.nodes n (ns n h), fun b h => grows.bound b (bs' b h), ?_⟩
      intro T ds ext nodes bindings
      have read' : ReadsValue T ds (M.bindOperand "the offset" "the offset's version" x).2 (st.canon x) := by
        rcases read with ⟨r, h, m⟩ | ⟨i, j, k, ty, h, m⟩
        · exact .inl ⟨r, h, bindings _ m⟩
        · exact .inr ⟨i, j, k, ty, h, nodes _ m⟩
      obtain ⟨value, _, _, ty, _⟩ := holds_in_view well ext held
      have left := ReadsValue.holds (a := a) (root := boundRoot) ext read' value ty
      have rhs := right T ds ext (fun n h => nodes _ (grows.nodes n h)) (fun b h => bindings _ (grows.bound b h))
      refine ⟨?_, ?_, ?_⟩
      · by_cases same : z = k <;>
          simp [PositionTest.holds, equalHere, here, frozen, evalRel, left.value, rhs.value, Val.ofOwned, Cmp.eval, same]
      · intro u h
        rw [Rel.reads, List.mem_append] at h
        exact h.elim (left.reads u) (rhs.reads u)
      · intro u h
        rw [Rel.readUses, List.mem_append] at h
        exact h.elim (left.uses u) (rhs.uses u)
    · cases made
  | combine both l r il ir =>
    simp only [PositionTest.relation, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at made
    obtain ⟨⟨M, q⟩, first, ⟨N, u⟩, second, eq⟩ := made
    cases eq
    obtain ⟨ms, mid, prior, ins, ns, bs', left⟩ := il view old inputs first
    obtain ⟨cs, last, prev, finalIns, ns', cs', right⟩ := ir mid prior ins second
    refine ⟨cs, last, prev, finalIns, fun n h => ns' n (ns n h), fun b h => cs' b (bs' b h), ?_⟩
    intro T ds ext nodes bindings
    have lhs := left T ds ext (fun n h => nodes _ (ns' n h)) (fun b h => bindings _ (cs' b h))
    have rhs := right T ds ext nodes bindings
    refine ⟨?_, ?_, ?_⟩
    · cases both <;> simp [PositionTest.holds, evalRel, lhs.value, rhs.value]
    · intro item h
      rw [Rel.reads, List.mem_append] at h
      exact h.elim (lhs.reads item) (rhs.reads item)
    · intro use h
      rw [Rel.readUses, List.mem_append] at h
      exact h.elim (lhs.uses use) (rhs.uses use)

theorem covered_path (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {st later : State σ} {v w : SValuation}
    {a : ArrivalAt σ} {entry : Store} {d : FormalReads} {front : SPath} {s : SStep}
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v) (folds : StoresFold a)
    (names : EntryReads st v d (frozenIndex later entry (evalAll σ w later) d))
    (actual : ∀ i ∈ (front ++ [s]).subscripts, ∃ b g z, offsetAt later w i = some z ∧
      OperandHolds σ st v i (.owned (.int b g z)))
    (ok : PositionTest.covered st derives d front s = true) :
    ∃ n ∈ d.namedParts σ, n.names (equalHere (offsetAt later w)
      (frozenIndex later entry (evalAll σ w later) d)) front s = true := by
  unfold PositionTest.covered at ok
  split at ok
  · rename_i V goal built
    obtain ⟨test, path, made⟩ := Option.bind_eq_some_iff.1 built
    obtain ⟨bs, view, _, inputs, _, _, result⟩ := test_view a entry well names actual test
      (OperandView.refl well) (fun _ h _ eq => ⟨h, eq⟩) (by simp [Inputs]) made
    have model := view_models laws well covers folds view (inputs.typed well view) boundRoot
    have meaning := result V bs view (fun _ h => h) (fun _ h => h)
    have proved := derived_holds sound model (askRel_nil (List.isEmpty_iff.1 ok)) meaning.reads meaning.uses
    exact PositionTest.path_witness _ path (Option.some.inj (meaning.value.symm.trans proved))
  · cases ok

end Kernel.LedAlike
