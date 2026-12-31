module

public import Whitefoot.DescribeProof.Expressions.DescriptorActs
public import Whitefoot.DescribeProof.Expressions.Operands

/-!
# The case at one descriptor borrow

The obligation at one occurrence and the stop before its range is formed.
-/

@[expose] public section

namespace Kernel.DescribeProof

variable {σ : StateSetting} {Q : Type} {E : Prop} {act : ActId}

/-- At this cut the content of the captured value is needed
only for an actual slot walk. An invalid selector has no such walk. -/
def DescriptorNamed (d : DescriptorBorrow) (input : DescriptorInput) (form : List (Act σ))
    (name : String) (st : State σ) (a : ArrivalAt σ) (out : SValuation → Prop) : Prop :=
  match input.2 with
  | none => FormStops st form a out
  | some (lo,hi) => lo ≤ hi ∧ ∀ r, RunMade (some d.sub) a.store lo hi input.1.borrowed r →
      RunFormed st form name r a out

/-- At the first absent segment or page, the failing act follows
the extent name. No range formation needs to be taken. -/
theorem descriptor_stops {st : State σ} {a b : ArrivalAt σ} {before after : SValuation → Prop}
    {d : DescriptorBorrow} {q : KeyedPlace} {name root i : String} {path : SPath} {ty : σ.Ty}
    (taken : ActsTaken σ st [.own (name ++ " extent") (σ.int 64 false)] a b before after)
    (past : ∀ v, after v → CoversUnder σ (st.perform (.own (name ++ " extent") (σ.int 64 false))) b v →
      PastDescriptor σ (st.perform (.own (name ++ " extent") (σ.int 64 false))) v
        (.formRange name (name ++ " length") root path ty (d.selector.capture i) (.name (name ++ " extent")))) :
    DescriptorNamed d (q, none) (descriptorActs name root path ty d.selector i) name st a before :=
  ⟨[.own (name ++ " extent") (σ.int 64 false)], _, [], b, after, rfl, taken,
    fun v hv cov => .inr (.inl (past v hv cov))⟩

open FormsProof StateProof

/-- The data needed at the cut, before taking either act. At a bad
offset the count is available in the version. Otherwise check the state
selector against the independently computed list of logical slots. -/
def DescriptorChecks (d : DescriptorBorrow) (input : DescriptorInput) (name root : String)
    (path : SPath) (ty : σ.Ty) (i : String) (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  let own := extentAct σ name
  let cut := st.perform own
  let next := fun n : Nat => FromKnown st own a a prior (name ++ " extent") (.owned (.int 64 false n))
  match input.2 with
  | none =>
    typedHeld σ (.owned (.int 64 false 0)) (σ.int 64 false) = true ∧
    ∀ v, next 0 v → CoversUnder σ cut a v →
      PastDescriptor σ cut v (captureAct name root path ty d.selector i)
  | some (lo,hi) =>
    lo ≤ hi ∧ typedHeld σ (.owned (.int 64 false (hi-lo : Nat))) (σ.int 64 false) = true ∧
    ∀ h c : Int,
      (d.sub.reads = true → a.store.get? (input.1.place.below [Layout.head]) = some (.owned (.int 64 false h)) ∧
        a.store.get? (input.1.place.below [Layout.cap]) = some (.owned (.int 64 false c))) →
      (d.sub.reads = false → h = 0 ∧ c = 0) →
      ∀ v, next (hi-lo) v → CoversUnder σ cut a v →
        CaptureChecks cut a name root path ty d.selector i (input.1.place.run.advance lo)
          (slotPlaces d.sub input.1.place h.toNat c.toNat (offsets lo hi)) input.1.keys v

/-- The obligation at one occurrence, with the same continuation and
the same act prefix as the whole edge. -/
abbrev DescriptorCase (K : Walking σ Q act E) (prm : RowParams) (src : Source)
    (names : List (String × String)) (fuel : Nat) (d : DescriptorBorrow) (name root : String)
    (base : SPath) (ty : σ.Ty) (i : String) (as : List (Act σ)) (st : State σ) (b : ArrivalAt σ)
    (held : SValuation → Prop) (acc : List RowEvent) (k : Held → Row Q) : Prop :=
    ∃ says : Says σ DescriptorInput,
      Evaluated K (descriptorInputs prm src act names fuel d)
        (fun x => descriptorSlots d x k) as says Eq [] acc st b held ∧
      ∀ input (c : ArrivalAt σ) out events,
        K.Ends b.store (descriptorInputs prm src act names fuel d)
          (.gives c.store events input) →
        K.Stands (descriptorSlots d input k) (acc ++ events) (st.applyAll as) c →
        ActsTaken σ st as b c held out →
        (∀ v, out v → CoversUnder σ (st.applyAll as) c v → says (st.applyAll as) c v input) →
        DescriptorChecks d input name root base ty i (st.applyAll as) c out

end Kernel.DescribeProof
