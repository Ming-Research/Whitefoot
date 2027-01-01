module

public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.ReferentVersions.Acts

/-!
# The writes a function's acts name (#2199)

The source reading writes at a root of its own bindings or through a
reference, and never stands an act for an effect (`KnownReferents.Calm`). So a
direct write reaches no parameter's referent in the state it is made in
(`write_beside`). A write through a reference has the rest from
`ThroughWritesFilled`.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof

section Walk

variable {σ : StateSetting} {F : KnownReferents.Fixes}

/-- What the source reading says of the writes among a function's acts. -/
def NamesWrite : Act σ → Prop
  | .write root _ wk _ => (∀ y, root ≠ referentName y) ∧ wk ≠ .effect
  | .through _ _ wk _ => wk ≠ .effect
  | _ => True

theorem calm_names {a : Act σ} (h : KnownReferents.Calm F a) : NamesWrite a := by
  cases a with
  | write root path wk ver =>
    obtain ⟨_, plain, kind⟩ : ¬ F.Whole root ∧ DescribeProof.RootsMade.PlainRoot root ∧ wk ≠ .effect := h
    exact ⟨plain.no_referent, kind⟩
  | through ref path wk ver =>
    obtain ⟨x, rfl⟩ := (show _ ∧ ∃ x, wk = .value x from h).2
    exact fun eq => by cases eq
  | _ => exact trivial

theorem walks_names {as : List (Act σ)} (h : KnownReferents.Walks F as) : ∀ a ∈ as, NamesWrite a := by
  induction h with
  | nil => exact fun _ h => by cases h
  | calm c _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact calm_names c
    · exact ih a ha
  | pair c p _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact calm_names c
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨_, _, _, _, rfl, _⟩ := p
      exact trivial
    · exact ih a ha

end Walk

/-- What each write of a list of acts needs beside being taken. -/
def FillsAt {σ : StateSetting} (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ)
    (prior : SValuation → Prop) : Prop :=
  ∀ pre action post, acts = pre ++ action :: post → action.writes = true →
    ∀ c d inputs, ActsTaken σ st pre a c prior inputs →
    ∀ x (batch : List (String × Option Held)), inputs x →
      (∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) →
      CoversUnder σ (st.applyAll pre) c (x.supply batch) →
      ActTaken σ (st.applyAll pre) (x.supply batch) c d action →
      WritesFilled (st.applyAll pre) (x.supply batch) c action

section Source

variable {R : Reader} {src : SourceProgram} {g : SourceFn} {p : SPt} {st : State (R.setting src)}

theorem listed_names (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) : ∀ a ∈ acts, NamesWrite a :=
  walks_names (KnownReferents.transfer_walks (G := KnownReferents.sourceFixes (R.stateParams src)) reads
    (KnownReferents.source_walks R src accepts reads laws) hg listed name)

/-- A root the source writes at is no parameter's referent. -/
theorem write_beside (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {root : String}
    (own : ∀ y, root ≠ referentName y) : (st.applyAll pre).formal? root = none := by
  obtain ⟨wf, good⟩ := KnownReferents.good_along (G := KnownReferents.sourceFixes (R.stateParams src)) accepts
    reads laws (KnownReferents.source_sound accepts reads laws) (KnownReferents.source_walks R src accepts reads laws)
    hg p st (pre ++ post) pre post listed name rfl
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [KnownReferents.formal_known wf, good.known]
  cases found : (KnownReferents.sourceFixes (R.stateParams src) g).known.lookup root with
  | none => rfl
  | some d =>
    exact absurd (KnownReferents.known_param reads hg entry (EntryRows.entry_formed accepts reads hg entry) _
      (StateProof.mem_of_lookup _ found)).2 (own _)

/-- What a listed transfer from any start of an execution needs of its writes. -/
theorem fills_at {env : Env} {start : EntryStart} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (filled : ThroughWritesFilled R src env start m prior) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (from_ : TransferStart R src m prior p st a inputs)
    {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) : FillsAt st acts a inputs := by
  intro pre action post eq writes c d out taken x batch given fresh cover one
  subst eq
  have names := listed_names accepts reads laws hg name listed action
    (List.mem_append_right _ List.mem_cons_self)
  cases action with
  | write root path wk ver => exact ⟨names.2, write_beside accepts reads laws hg name listed names.1⟩
  | through ref path wk ver =>
    exact ⟨names, filled p st a inputs from_ pre ref path wk ver post listed c out taken x batch given fresh cover d one⟩
  | _ => cases writes

end Source

end Kernel.ReferentVersions
