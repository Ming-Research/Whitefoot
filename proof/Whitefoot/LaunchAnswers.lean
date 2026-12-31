module

public import Whitefoot.LaunchFrames
public import Whitefoot.QuotientProof

/-! # Answers from the two members' states [STATE-3, PAR-1, PAR-2]

The two solo runs give numbers to offsets. Only equal value numbers in
the joint numbering share a symbol. The derivation uses the state for the
actual order of the two iterations. A missing state gives no positive answer.
-/

@[expose] public section


namespace Kernel.LaunchFrame

variable {src : Source} {p q : SitePlace} {v w : Valuation} {ask : Option (List Stated)}

def numbers (R : SoloReader src) (p q : SitePlace) : List (Option Nat) × List (Option Nat) :=
  Id.run (StateT.run' (do
    let ps ← p.numbers R
    return (ps, ← q.numbers R)) {})

private theorem matched {R : SoloReader src} {i j : Nat}
    (h : (sameOffsets R p q)[j]? = some (some i)) :
    ∃ n, (numbers R p q).1[i]? = some (some n) ∧ (numbers R p q).2[j]? = some (some n) := by
  unfold sameOffsets at h
  split at h
  · change (((numbers R p q).2.zipIdx.map fun (k, t) => k.bind fun n =>
      if (numbers R p q).1[t]? == some (some n) then some t
      else (numbers R p q).1.findIdx? (· == some n))[j]?) = _ at h
    rw [List.getElem?_map, List.getElem?_zipIdx] at h
    obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    cases k with
    | none => contradiction
    | some n =>
      refine ⟨n, ?_, hk⟩
      simp only [Option.bind_some, Nat.zero_add] at eq
      split at eq
      · rename_i yes
        cases Option.some.inj eq
        exact beq_iff_eq.mp yes
      · obtain ⟨lt, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp eq
        rw [List.getElem?_eq_getElem lt, beq_iff_eq.mp hit]
  · simp at h

/-- One interpretation of the numbers assigned while reading both places.
Common offsets already fixed at the launch need no symbolic description. -/
def Numbered (R : SoloReader src) (p q : SitePlace) (v w : Valuation) : Prop :=
  ∃ value : Nat → Nat, ∀ i j n, (numbers R p q).1[i]? = some (some n) →
    (numbers R p q).2[j]? = some (some n) →
    (∃ o, p.offsets[i]? = some o ∧ q.offsets[j]? = some o ∧
      p.localOffset o = false ∧ q.localOffset o = false) ∨
      (v (.at i) = value n ∧ w (.at j) = value n)

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {f : Frame SourcePt}

abbrev reads (c : Started SiteCode) := memberReads c.code.base.params c.code.base.source

theorem shared {history : Machine SourcePt → Ledger} {k k' : Nat} (a : SiteValue c env m f k p v history) (b : SiteValue c env m f k' q w history)
    (desc : Numbered (reads c) p q v w) :
    ∀ i j, (c.code.same p q)[j]? = some (some i) → v (.at i) = w (.at j) := by
  intro i j h
  obtain ⟨n, x, y⟩ := matched (R := reads c) (p := p) (q := q) h
  obtain ⟨_, num⟩ := desc
  rcases num i j n x y with ⟨_, l, r, given⟩ | ⟨l, r⟩
  · exact a.same b l r given
  · exact l.trans r.symm

/-- The description of the actual ordered state, when present. The
certificate premises and the reads used in a derivation belong to that state. -/
structure Describes (src : Source) (p q : SitePlace) (ask : Option (List Stated)) (v : Valuation)
    (st : State (siteStateSetting src)) (fr : RelFrame (siteStateSetting src).toRelSetting)
    (sv : SValuation) : Prop where
  /-- The same valuation describes the facts at each question, including
  the OP-17 instances selected by its literals. -/
  model : ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
    ∀ t, rowProblem st (.entails (ask.getD []) (.rel r)) = some t →
      ModelsUnder (siteStateSetting src) t fr sv
  constants : ConstantsInStore (siteStateSetting src).toRelSetting fr
  steps : ∀ s ∈ ask.getD [], Holds (siteStateSetting src).toRelSetting fr s
  offsets : ∀ i t, offsetTerm p q i = some t →
    evalVal (siteStateSetting src).toRelSetting fr t = some (.int (v i))
  available : ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
    let o := Obligation.entails (ask.getD []) (.rel r)
    frameReads (siteStateSetting src) fr o.rootReads = true ∧
      ∀ t, rowProblem st o = some t → FrameSources (siteStateSetting src) t sv fr o.readUses

/-- Use the same frame for every comparison and for falsum, including
questions that select different instances of an operation family. -/
theorem Describes.ofPublished {st : SiteState src}
    {fr : RelFrame (siteStateSetting src).toRelSetting} {sv : SValuation}
    (model : ModelsUnder (siteStateSetting src) st fr sv)
    (published : QuotientProof.Published st.facts)
    (constants : ConstantsInStore (siteStateSetting src).toRelSetting fr)
    (steps : ∀ s ∈ ask.getD [], Holds (siteStateSetting src).toRelSetting fr s)
    (offsets : ∀ i t, offsetTerm p q i = some t →
      evalVal (siteStateSetting src).toRelSetting fr t = some (.int (v i)))
    (available : ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
      let o := Obligation.entails (ask.getD []) (.rel r)
      frameReads (siteStateSetting src) fr o.rootReads = true ∧
        FrameSources (siteStateSetting src) st sv fr o.readUses) :
    Describes src p q ask v st fr sv where
  model := fun _ _ _ selected => QuotientProof.selected_model selected published model
  constants
  steps
  offsets
  available := fun r used =>
    ⟨(available r used).1, fun _ selected =>
      QuotientProof.selected_sources selected (available r used).2⟩

#print axioms Describes.ofPublished

def Described (R : SoloReader src) (ask : Option (List Stated)) (p q : SitePlace) (v : Valuation) : Prop :=
  ∃ choice ∈ (pairStates R ask p q).get, ∀ st, choice = some st →
    ∃ fr sv, Describes src p q ask v st fr sv

private theorem trueAt {R : SoloReader src} {r : Rel} (laws : StateLaws (siteStateSetting src))
    (desc : Described R ask p q v) (used : r = falsumRel ∨ ∃ x, questionRel p q x = some r)
    (proved : (pairStates R ask p q).get.all fun st =>
      st.any fun s => siteDerives src s (.entails (ask.getD []) (.rel r))) :
    ∃ fr : RelFrame (siteStateSetting src).toRelSetting,
      (∀ i t, offsetTerm p q i = some t → evalVal (siteStateSetting src).toRelSetting fr t = some (.int (v i))) ∧
      evalRel (siteStateSetting src).toRelSetting fr r = some true := by
  obtain ⟨choice, mem, atOrder⟩ := desc
  have yes := List.all_eq_true.mp proved choice mem
  cases choice with
  | none => contradiction
  | some st =>
    obtain ⟨fr, sv, d⟩ := atOrder st rfl
    obtain ⟨read, sources⟩ := d.available r used
    let o := Obligation.entails (ask.getD []) (.rel r)
    change (rowProblem st o).any (fun t => ObligationProblem.derives t o) = true at yes
    cases selected : rowProblem st o with
    | none => simp [selected] at yes
    | some t =>
      rw [selected] at yes
      have sound := ObligationProblem.derives_sound laws t o fr sv
        yes (d.model r used t selected) read (sources t selected) d.constants
      exact ⟨fr, d.offsets, sound d.steps⟩

theorem answeredAt {R : SoloReader src} (laws : StateLaws (siteStateSetting src))
    (desc : Described R ask p q v) (s : Store) (act : ActId) (x : Query String)
    (no : x.isApart = false) (yes : siteAnswers R ask p q x = true) :
    x.holds siteCells v s act = true := by
  have get : (questionRel p q x).any (fun r => (pairStates R ask p q).get.all fun st =>
      st.any fun t => siteDerives src t (.entails (ask.getD []) (.rel r))) = true := by
    cases x <;> first | exact yes | cases no
  cases h : questionRel p q x with
  | none => rw [h] at get; contradiction
  | some r =>
    rw [h] at get
    obtain ⟨fr, offsets, hr⟩ := trueAt laws desc (.inr ⟨x, h⟩) get
    cases x <;> simp only [questionRel, questionRel.pair] at h <;> try contradiction
    all_goals
      split at h
      · rename_i a b ha hb
        cases Option.some.inj h
        rw [evalRel, offsets _ _ ha, offsets _ _ hb] at hr
        simp [Query.holds, Cmp.eval] at hr ⊢ <;> omega
      · contradiction

theorem made {R : SoloReader src} (laws : StateLaws (siteStateSetting src))
    (desc : Described R ask p q v) : siteNever R ask p q = false := by
  apply Bool.eq_false_iff.mpr
  intro never
  obtain ⟨_, _, bad⟩ := trueAt (r := falsumRel) laws desc (.inl rfl) (Bool.and_eq_true_iff.mp never).2
  simp [falsumRel, evalRel, evalVal, Cmp.eval] at bad

end Kernel.LaunchFrame
