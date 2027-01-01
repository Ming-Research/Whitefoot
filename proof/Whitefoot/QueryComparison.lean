module

public import Whitefoot.QueryReads
public import Whitefoot.CertStatements

/-! # First-event offsets and the comparison they enter -/

@[expose] public section


namespace Kernel.ArrivalValues

open RelSubst ClauseRoots

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {b : Body T} {j : Nat} {act : ActId} {val v : Valuation}

theorem sourceName {x r : String} (found : st.sourceNameOf r = some x) : st.names.lookup x = some r := by
  unfold State.sourceNameOf at found
  obtain ⟨⟨y, z⟩, h, rfl⟩ := Option.map_eq_some_iff.mp found
  have test := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  exact test.2

theorem foundSymbol (xs : List (Sym × String)) (i : Sym) :
    (xs.find? (·.1 == i)).map (·.2) = xs.lookup i := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨s, x⟩
    by_cases eq : s = i
    · subst s; simp
    · simp [List.lookup, eq, show (i == s) = false from Bool.eq_false_iff.mpr (fun h => eq (beq_iff_eq.mp h).symm), ih]

/-- The lowering's formation record (#1225), restricted to the first
event's integer operands. It records a physical binding read, independently
of any question or relation. -/
def OffsetReads (b : Body T) (j : Nat) (act : ActId) (s : Store) (val : Valuation) : Prop :=
  ∀ node e, b.nodes[j]? = some node → node.evs.head? = some e →
    ∀ n, e.capturesSymbol b (.at n) = true → Sym.at n ∈ (e.offsets ++ (e.writtenEvent.operandPlaces b).flatMap fun p => p.steps.flatMap StepR.offsets) →
      ∀ y, b.syms.find? (·.1 == Sym.at n) = some y →
      ∃ bits signed, s.get? (Place.binding act y.2) = some (.owned (.int bits signed (val (.at n))))

/-- Static identification of an integer occurrence. Key lookups are
captures too, but do not read an integer offset. -/
def OffsetAt (b : Body T) (j : Nat) (st : State σ) (i : Sym) : Prop :=
  ∀ node e, b.nodes[j]? = some node → node.evs.head? = some e → e.capturesSymbol b i = true →
    i ∈ (e.offsets ++ (e.writtenEvent.operandPlaces b).flatMap fun p => p.steps.flatMap StepR.offsets) ∧ ∀ r, b.syms.lookup i = some r → ∃ ver ty, st.rootVer r = some ver ∧ st.tyOf ver = some ty

structure Formation (b : Body T) (j : Nat) (st : State σ) (a : ArrivalAt σ) (act : ActId)
    (val : Valuation) : Prop where
  offsets : OffsetReads b j act a.store val
  bindings : ∀ x r, st.names.lookup x = some r → a.place r = some (Place.binding act r)

theorem offsetTerm (cover : CoversUnder σ st a u) (formation : Formation b j st a act val)
    {i : Sym} (site : OffsetAt b j st i) {t : Term} (tr : symTerm b j st i = some t) (keys : KeyVals val v) :
    Operand st a t ∧ evalInt σ.toRelSetting (a.frameOf st) t = some (v i : Int) := by
  cases i with
  | header => cases tr
  | «at» n =>
    cases hn : b.nodes[j]? with
    | none => simp [symTerm, hn] at tr
    | some node =>
      cases he : node.evs.head? with
      | none => simp [symTerm, hn, he] at tr
      | some e =>
        by_cases cap : e.capturesSymbol b (.at n) = true
        · obtain ⟨offset, typed⟩ := site node e hn he cap
          cases hs : b.syms.lookup (.at n) with
          | none => simp [symTerm, hn, hs] at tr
          | some r =>
            cases hx : st.sourceNameOf r with
            | none => simp [symTerm, hn, hs, hx] at tr
            | some x =>
              have eq : Term.name x = t := by simpa [symTerm, hn, he, cap, hs, hx, guard] using tr
              subst t
              obtain ⟨ver, ty, hv, ht⟩ := typed r hs
              obtain ⟨y, hy, hr⟩ := Option.map_eq_some_iff.mp ((foundSymbol _ _).trans hs)
              obtain ⟨bits, signed, get⟩ := formation.offsets node e hn he n cap offset y hy
              change y.2 = r at hr
              rw [hr] at get
              have name := sourceName hx
              have cell : Cell st a x r ty (Place.binding act r) (.owned (.int bits signed (val (.at n)))) :=
                ⟨name, ⟨ver, hv, ht⟩, formation.bindings x r name, get⟩
              refine ⟨⟨trivial, Or.inr (Or.inl ⟨_, _, _, _, cell⟩)⟩, ?_⟩
              rw [keys (.at n) rfl]
              have free : (a.frameOf st).bound = [] := rfl
              simp only [evalInt, evalVal, free, List.lookup, cell.lookup cover]
              rfl
        · simp [symTerm, hn, he, cap, guard] at tr; cases tr

/-- Both consequences of translating a question, before committing to
any one extension of the key identities. -/
structure Checked (st : State σ) (a : ArrivalAt σ) (u : SValuation) (o : Obligation) (answer : Prop) : Prop where
  reads : frameReads σ (a.frameOf st) o.rootReads = true
  sources : FrameSources σ st u (a.frameOf st) o.readUses
  agree : ObligationHolds σ.toRelSetting (a.frameOf st) o → answer

theorem Checked.sound {o : Obligation} {answer : Prop} (checked : Checked st a u o answer)
    {derive : State σ → Obligation → Bool} (sound : DerivesSound σ derive)
    (pt : AtPoint st a u) (yes : derive st o = true) : ObligationHolds σ.toRelSetting (a.frameOf st) o :=
  sound st o _ u yes (ArrivalAt.modelsUnder_of_coversUnder pt.cover) checked.reads checked.sources pt.folds

/-- An operand reads at the arrival as the value of the symbol it stands
for. A translation without a term owes nothing. -/
def OffsetValue (st : State σ) (a : ArrivalAt σ) (t : Option Term) (n : Nat) : Prop :=
  ∀ x, t = some x → Operand st a x ∧ evalInt σ.toRelSetting (a.frameOf st) x = some (n : Int)

theorem offsetValue (cover : CoversUnder σ st a u) (formation : Formation b j st a act val)
    {i : Sym} (site : OffsetAt b j st i) (keys : KeyVals val v) : OffsetValue st a (symTerm b j st i) (v i) :=
  fun _ tr => offsetTerm cover formation site tr keys

theorem comparison (pt : AtPoint st a u) {op : Cmp} {l t : Term} {m n : Nat}
    (left : Operand st a l ∧ evalInt σ.toRelSetting (a.frameOf st) l = some (m : Int))
    (right : Operand st a t ∧ evalInt σ.toRelSetting (a.frameOf st) t = some (n : Int))
    {answer : Prop} (transfer : op.eval m n = true → answer) :
    Checked st a u (.entails [] (.rel (.cmp op l t))) answer := by
  obtain ⟨reads, sources⟩ := comparisonReads pt op left.1 right.1
  refine ⟨reads, sources, fun holds => transfer ?_⟩
  exact (holds_cmp_ints left.2 right.2).mp (holds (by simp))

theorem twoOffsets (pt : AtPoint st a u) {op : Cmp} {x y : Option Term} {m n : Nat}
    (left : OffsetValue st a x m) (right : OffsetValue st a y n)
    {o : Obligation} (tr : cmpObligation op x y = some o)
    {answer : Prop} (transfer : op.eval m n = true → answer) : Checked st a u o answer := by
  cases x <;> cases y <;> simp [cmpObligation] at tr
  subst o
  exact comparison pt (left _ rfl) (right _ rfl) transfer

end Kernel.ArrivalValues
