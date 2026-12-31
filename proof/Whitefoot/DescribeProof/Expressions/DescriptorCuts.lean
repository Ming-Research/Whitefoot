module

public import Whitefoot.DescribeProof.Expressions.DescriptorActs
public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.DescribeProof.Expressions.RunParts
public import Whitefoot.DescribeProof.Expressions.RunWalks

/-! # The cut between reading a descriptor and forming its range -/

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

theorem descriptor_named {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop}
    {d : DescriptorBorrow} {input : DescriptorInput} {name root i : String} {path : SPath} {ty : σ.Ty}
    (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed (descriptorActs name root path ty d.selector i) = true)
    (checks : DescriptorChecks d input name root path ty i st a prior) :
    DescriptorNamed d input (descriptorActs name root path ty d.selector i) name st a prior := by
  simp only [descriptorActs, State.actsFormed, Bool.and_eq_true] at formed
  have first : (extentAct σ name).formedIn st = true := formed.1
  have next := (StateProof.ValueActs.perform_wf transfersExtend laws well first).2
  obtain ⟨q,_ | ⟨lo,hi⟩⟩ := input
  · exact descriptor_stops (taken_own formed.1 checks.1 a prior) checks.2
  · simp only [DescriptorChecks] at checks
    obtain ⟨order, count, each⟩ := checks
    refine ⟨order, fun r made => ?_⟩
    obtain ⟨sub, h, c, same, read, skip, rfl⟩ := made
    cases same
    simp only [Int.toNat_natCast]
    have length := (DescriptorFormation.ordered d.sub q.place h.toNat c.toNat lo hi).1
    have typed : σ.typed (.int 64 false (hi-lo : Nat)) (σ.int 64 false) = true :=
      (Bool.and_eq_true_iff.mp count).2
    have taken := taken_own formed.1 count a prior
    obtain ⟨roots,last,second,named⟩ := capture_taken (name := name) (root := root) (path := path)
      (sel := d.selector) (i := i) (ty := ty) laws next formed.2.1 (by rw [length]; exact typed) (each h c read skip)
    exact ⟨roots.trans (addValue_roots st (name ++ " extent") .own (σ.int 64 false)),last,taken.append second,named⟩

/-- The reference type comes from the formed edge, independently of
the values supplied by the place and index correspondence. -/
theorem descriptor_refers {st : State σ} {name root i : String} {base : SPath} {sel : RunSelector} {ty : σ.Ty}
    (formed : st.actsFormed (descriptorActs name root base ty sel i) = true) :
    ∃ target, σ.referent ty = some target := by
  simp only [descriptorActs, State.actsFormed, Bool.and_eq_true] at formed
  have valid := formed.2.1
  simp only [Act.formedIn, Bool.and_eq_true] at valid
  have ref := valid.1.1.1.2
  cases e : σ.referent ty with
  | some r => exact ⟨r,rfl⟩
  | none => simp [State.referenceRange,e] at ref

theorem descriptor_evaluated {K : Walking σ Q act E} {d : DescriptorBorrow} {input : DescriptorInput}
    {form : List (Act σ)} {name : String} {ty : σ.Ty} {st : State σ} {a : ArrivalAt σ}
    {out : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} {rd : ActReads σ} {e : Tree}
    (laws : StateLaws σ) (refers : ∃ target, σ.referent ty = some target)
    (typed : rd.exprTy e = some ty) (named : DescriptorNamed d input form name st a out)
    (row : K.Stands (descriptorSlots d input k) acc st a) :
    Evaluated K (descriptorSlots d input) k form (fun st _ v h => StandsFor rd st e name v h)
      (Alike E) [] acc st a out := by
  obtain ⟨q,_ | ⟨lo,hi⟩⟩ := input
  · refine .stops _ (K.outside _ _) ?_
    have stop : FormStops st form a out := named
    simpa only [List.append_nil] using stop.walk (α := Held) (target := [])
      (leaves := fun _ _ => True) (says := fun _ _ _ => True) [] "a run past the elements of the run it is taken of"
  · simp only [DescriptorNamed] at named
    refine run_evaluated (V := fun r k => k r) (base := q.borrowed) (sub? := some d.sub)
      (l' := .owned (.int 64 false lo)) (h' := .owned (.int 64 false hi)) row
      (.refl _) (.refl _) ?_ ?_ ?_
    · intro z u ez eu less
      cases ez; cases eu
      have := named.1
      omega
    · intro _ _ _ _ _ _ _ _ is
      cases is
    · intro z u r evs ez eu _ made stands
      cases ez; cases eu
      obtain ⟨roots,last,taken,holds⟩ := named.2 r made
      refine .here stands (.refl _) taken roots fun v hv covers => ⟨holds v hv covers,?_⟩
      intro t e
      cases typed.symm.trans e
      obtain ⟨_,ref⟩ := refers
      obtain ⟨rb,es,eq⟩ := made.range
      rw [eq]
      exact range_refers laws ref _ _ _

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

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt}

/-- Correspondence for the base, optional index and descriptor word,
up to the cut where the two range acts must account for the selected
positions. The slot reads themselves are proved by descriptor_evaluated. -/
def DescriptorCuts (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn)
    (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree) (n : Nat) : Prop :=
  ∀ fuel ≤ n, ∀ o p d, runBorrow? p = none → entriesBorrow? rd.key p = none →
    rd.descriptorFor p = some d →
    (q, written (atomExpr (.node "atom" [.node "borrow_expr" [o,p]]))) ∈ typedExprs fn →
    RowOrigin R src f fn rd q written p →
    ∀ fuel' name as at_ ty root path base i, placeActs rd name fuel' p = some (as,at_) →
    rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o,p]])) = some ty →
    at_.storageRoot = some (root,path) → d.selector.target path = some (base,i) →
    ∀ later st b held acc k, K.Edge ((as ++ descriptorActs name root base ty d.selector i) ++ later) st b held →
    NamesPlaced rd.names f.readAct st b held →
    K.Stands (descriptorRow (R.params src) (R.source src) f.readAct rd.names fuel d k) acc st b →
    DescriptorCase K (R.params src) (R.source src) rd.names fuel d name root base ty i as st b held acc k

end Kernel.DescribeProof
