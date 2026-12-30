import Whitefoot.CallProof.HandBackVisit
import Whitefoot.ConcurrencyProof.ReplayKeep
import Whitefoot.DescribeProof.SiteReturn

/-! A non-copy receiver of a reference handback still holds a reference
after the row and the return. The read evidence is indexed by the actual
prefix, so even a later write to the same binding must have its own evidence. -/

namespace Kernel.CallProof

variable {x : ActId} {owner : String → ActId} {names : List String}
  {st : Strand SourcePt} {initial u final : Store} {acc events : List RowEvent}
  {start : Row SourcePt} {a : Access}

/-- The private selection needed at a write to this particular receiver.
A successful read and the non-departure check alone permit owned values. -/
def SelectedReturns (st : Strand SourcePt) (x : ActId) (owner : String → ActId)
    (start : Row SourcePt) (initial : Store) (root : Root) : Prop :=
  ∀ key rest now pre v,
    RowPrefix st.reach start initial (Row.handBackEach x owner (key :: rest)) now pre →
    now.get? (handBackRead st.reach x key).place = some v →
    HandBack.departing x v = false →
    (handBackWrite st.reach (owner key) key).place.root = root →
    ∃ z, v.sel? = some z

private theorem retainedRow
    (targets : ∀ p, st.reached p = p ∨ CopyRoot (st.reached p).root)
    (outside : ¬ CopyRoot a.place.root) (kind : a.kind = .write)
    (values : SelectedReturns st x owner start initial a.place.root)
    (pre : RowPrefix st.reach start initial (Row.handBackEach x owner names) u acc)
    (run : execRow st.reach (Row.handBackEach (P := SourcePt) x owner names) u acc =
      .ok final events (.ret [])) :
    ∃ tail, RowEvent.accesses events = RowEvent.accesses acc ++ tail ∧
      (u.holdsReference a.place.root = true ∨ a ∈ tail → final.holdsReference a.place.root = true) := by
  induction names generalizing u acc with
  | nil =>
    rw [Row.handBackEach, execRow] at run
    cases run
    exact ⟨[], (List.append_nil _).symm, fun h => h.resolve_right (by simp)⟩
  | cons key rest ih =>
    let rd := handBackRead st.reach x key
    let wr := handBackWrite st.reach (owner key) key
    have notRead : a ≠ rd := by
      intro eq
      rw [eq] at kind
      cases kind
    have before := pre
    rw [Row.handBackEach] at pre run
    rw [execRow] at run
    split at run
    · rename_i v valid get
      have next := RowPrefix.step (a := rd) pre (.read (v := v) rfl valid get)
      split at run
      · rename_i skip
        simp only [if_pos skip] at next
        obtain ⟨tail, eq, keep⟩ := ih next run
        refine ⟨rd :: tail, ?_, ?_⟩
        · rw [eq, RowEvent.accesses_append, List.append_assoc] <;> rfl
        · simpa only [List.mem_cons, notRead, false_or] using keep
      · rename_i stay
        simp only [if_neg stay] at next
        rw [execRow] at run
        split at run
        · rename_i after writable put
          have written := RowPrefix.step (a := wr) next (.write rfl writable put)
          obtain ⟨tail, eq, keep⟩ := ih written run
          refine ⟨rd :: wr :: tail, ?_, ?_⟩
          · have one : RowEvent.accesses (RowEvent.ofWrite wr wr.place v) = [wr] := by
              unfold RowEvent.ofWrite
              split <;> rfl
            change RowEvent.accesses events = RowEvent.accesses
              (acc ++ [.access rd none] ++ RowEvent.ofWrite wr wr.place v) ++ tail at eq
            rw [eq, RowEvent.accesses_append, one, RowEvent.accesses_append,
              List.append_assoc, List.append_assoc] <;> rfl
          intro occurs
          apply keep
          by_cases hit : wr.place.root = a.place.root
          · left
            obtain ⟨z, sel⟩ := values key rest u acc v before get (Bool.eq_false_iff.mpr stay) hit
            have ref : v.targets.isSome = true := by cases v <;> first | rfl | cases sel
            have noCopy : ¬ CopyRoot wr.place.root := fun copy => outside (hit ▸ copy)
            have direct : wr.place = Place.binding (owner key) key :=
              (targets (Place.binding (owner key) key)).resolve_right noCopy
            change u.put wr.place (some v) = some after at put
            rw [direct] at put hit
            change some (u.setRoot (Place.binding (owner key) key).root (some v)) = some after at put
            cases put
            rw [Store.holdsReference, ← hit, Store.root?_setRoot_self]
            exact ref
          · simp only [List.mem_cons, notRead, false_or] at occurs
            rcases occurs with held | same | later
            · left
              rw [Store.holdsReference, ReplayKeep.put_root_other put (Ne.symm hit)]
              exact held
            · exact (hit (congrArg (fun b : Access => b.place.root) same.symm)).elim
            · exact .inr later
        · cases run
    · cases run

private theorem exitRoot {env : Env} {m n : Machine SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} {as : List Access} {eff es : List Effect} {root : Root}
    (other : ∀ key, root ≠ .binding f.act key)
    (step : applyControl env m st f fs (.ret []) as eff = .next n es) :
    n.store.root? root = m.store.root? root := by
  have drop : ((m.emit st.id (activationEnd m f.act)).dropActivation f.act).store.root? root =
      m.store.root? root := by
    rw [Machine.dropActivation_store, Machine.emit_store, FrameStep.root?_drop_other _ _ other]
  cases fs with
  | cons g rest =>
    rw [DescribeProof.MemberStacks.ret_next step]
    exact drop
  | nil =>
    have last : (m.lastReturn st.id f.act).store.root? root = m.store.root? root := by
      unfold Machine.lastReturn
      split
      · rfl
      · exact drop
    simp only [applyControl, List.isEmpty_nil, ↓reduceIte, List.any_nil,
      Bool.and_false, Bool.false_eq_true] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact last)
      | (cases step; rw [Machine.emit_store] <;> rfl)

variable {T : Type} {c : Started SiteCode} {r : Realization T SourcePt}
  {env : Env} {ms : Nat → Machine SourcePt} {p t n : Nat} {s : StrandId} {A : ActId}

/-- Retention uses the same turn as the passed write. The hypothesis
only concerns selections through the exact executed return prefixes. -/
theorem PassedHandBack.retained (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (below : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (typed : ∀ strand fr name dest keys store evs now,
      HandBackAt c r env ms t n s strand fr name dest keys store evs a now →
      SelectedReturns strand fr.act dest (Code.rowAt c fr.point fr.act) (ms t).store a.place.root) :
    (ms (t+1)).store.holdsReference a.place.root = true := by
  obtain ⟨strand, fr, name, dest, keys, store, evs, now, h, rfl, key, _, _, _, eq, _⟩ := back
  obtain ⟨reach, _, look, empty, mode, fs, frames⟩ := h.running
  have values := typed _ _ _ _ _ _ _ _ h
  rw [h.shape] at values
  have kind : a.kind = .write := by rw [eq] <;> rfl
  obtain ⟨tail, list, keep⟩ := retainedRow
    (reached_or_copy reach (List.mem_of_find?_eq_some look)) passed.1 kind values
    .entry h.trace
  have mem := List.mem_of_getElem? h.index
  rw [list] at mem
  have held := keep (.inr mem)
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, _⟩ := cause reach step made.listed
  have mine := by_strand step same live look (by rw [mode]; exact id)
  have row : execRow strand.reach (Code.rowAt c fr.point fr.act) (ms t).store [] =
      .ok store evs (.ret []) := by rw [h.shape]; exact h.trace
  obtain ⟨next, eff, ctl, done⟩ := ReplaySteps.rowNextOf mine look empty mode frames row
  have root := exitRoot (root := a.place.root) (fun _ e => passed.not_own e below) ctl
  rw [ReplaySteps.rowMachine_store] at root
  rw [done]
  change next.store.holdsReference a.place.root = true
  rw [Store.holdsReference, root]
  exact held

#print axioms PassedHandBack.retained

end Kernel.CallProof
