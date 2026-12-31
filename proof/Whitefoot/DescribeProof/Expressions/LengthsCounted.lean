module

public import Whitefoot.DescribeProof.Expressions.LengthTransfers

/-! # Counting the actual operand of a length read (#2272)

Start with the counts of the reached store. At a call continuation
the store has already passed through the argument prefix. The next
prefix is split at the producer of this particular length operand.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof HeldReferences

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ}
  {prior out : SValuation → Prop} {name ref : String} {w : SValuation}

/-- Split at the final length act, keeping its operand name and the
prefix that actually produced it. -/
theorem measure_counted (laws : StateLaws σ) {rd : ActReads σ} {p base : Tree}
    {how : MeasureRead} {fuel : Nat} {acts : List (Act σ)}
    (length : how = .elements ∨ how = .entries)
    (gives : measureActs rd name fuel p base how = some (acts ++ [.lengthOf name ref]))
    (entry : HasEntry st)
    (counts : StoreCounts a.store) (formed : st.actsFormed (acts ++ [.lengthOf name ref]) = true)
    (taken : ActsTaken σ st acts a b prior out) (holds : out w)
    (cover : CoversUnder σ (st.applyAll acts) b w)
    {rb es ks} (value : contentIn (evalAll σ w (st.applyAll acts))
      ((st.applyAll acts).canon ref) = some (.range rb es ks)) :
    (Held.range rb es ks).counted := by
  cases borrow : runBorrow? base with
  | none =>
    obtain ⟨_, _, _, _, found, empty, through, eq⟩ := measureActs_held length borrow gives
    obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := held_base found empty through borrow
    obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
    cases (List.cons.inj last).1
    have reading := RootTypes.formed_one (RootTypes.formed_append formed).1
    have source := OperandCount.read laws entry reading
    exact source counts taken w holds cover _ value
  | some run =>
    obtain ⟨_, _, _, found, eq⟩ := measureActs_run length borrow gives
    obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
    cases (List.cons.inj last).1
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    exact runActs_counted (rest := []) (a := a) (b := b) (held := prior) (out := out) (w := w) laws found entry.1 (by simpa using formed.1)
      (by simpa using taken) holds (by simpa using value)

theorem lengths_counted {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {past : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) (counts : StoreCounts m.store) :
    LengthsCounted R src m past s f := by
  rintro recorded n x later S c vals ⟨edge, _⟩ v given cover rb es ks value
  obtain ⟨initial, atStart, before, after, initialVals, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  have entry : HasEntry initial :=
    transfer_entry know accepts (pre := []) (post := before ++ .lengthOf n x :: (later ++ after)) listed
  have located : LengthEdges.Located (before ++ .lengthOf n x :: (later ++ after)) :=
    LengthEdges.transfer know.reads listed
  have whole : (before ++ .lengthOf n x :: (later ++ after)).filter (fun _ => true) =
      before ++ .lengthOf n x :: (later ++ after) := List.filter_eq_self.mpr fun _ _ => rfl
  obtain ⟨rd, prior, inside, tail, rfl, kept, ops, walk⟩ :=
    located (fun _ => true) (fun _ h => nomatch h) know.laws entry (by rw [whole]; exact formed)
      before (later ++ after) n x whole
  obtain ⟨_, _, _, _, pre, acts, length, gives, rfl⟩ := walk inside tail n x rfl
  have keeps : KeepsCounts initial (prior ++ pre) := KeepsCounts.append kept (KeepsCounts.operands (acts := pre)
    (fun act mem => ops act (List.mem_append_left _ mem)))
  rw [← List.append_assoc prior pre acts] at taken cover value formed
  obtain ⟨mid, midVals, left, right⟩ := taken_split (prior ++ pre) taken
  rw [State.applyAll_append initial (prior ++ pre)] at cover value
  have admitted := (acts_back right ⟨v, given, cover⟩).1
  obtain ⟨u, first, _⟩ := (acts_back left admitted).1
  have counted := keeps left admitted (edge_counts know.reads counts origin ⟨u, first⟩)
  rw [List.append_assoc (prior ++ pre) acts] at formed
  obtain ⟨early, late⟩ := RootTypes.formed_append formed
  have ok : (initial.applyAll (prior ++ pre)).actsFormed (acts ++ [.lengthOf n x] ++ (later ++ after)) = true := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using late
  exact measure_counted know.laws length gives (entry.acts know.laws early) counted
    (RootTypes.formed_append ok).1 right given cover value

/-- At the callers of the operand walk the count at the reached machine
is provided by the ownership invariant, before any part of the row. -/
theorem lengths_at_machine {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {witness : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {past : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (atMachine : LandsAt witness permits src env start received m) :
    LengthsCounted R src m past s f :=
  lengths_counted (FormalsApart.runsKnown covered formed atMachine.toStaticPremises)
    atMachine.accepts atMachine.countedAt

end Kernel.DescribeProof
