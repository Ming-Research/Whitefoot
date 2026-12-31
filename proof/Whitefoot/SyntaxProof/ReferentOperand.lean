module

public import Whitefoot.ReferentOperand
public import Whitefoot.OpProof.DomainFailure

/-!
# The value of a referent operand

Follow the row to the operation and then, for an assignment, follow its
continuation to the edge. Neither an access failure nor the control at
that edge can report an operation's Domain failure.
-/

@[expose] public section


namespace Kernel

theorem referentBinding_referentName (r : String) :
    referentBinding (referentName r) = some r := by
  simp [referentBinding, referentName, String.toList_append,
    show "^".toList = ['^'] by decide]

namespace ReferentOperand

variable {P Q α β : Type} {R : StrandReach} {keep : Bool}

private theorem different (why : String) (h : why.toList.take 5 ≠ "the d".toList) (sp : String) :
    why ≠ domainFailureText sp := by
  intro eq
  apply h
  rw [eq]
  change (("the domain of " ++ sp ++ "'s row does not hold at its operands").toList.take 5) = _
  rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]
  decide

private theorem other {why : String} (h : why.toList.take 5 ≠ "the d".toList) :
    OtherStuck (P := P) (.stuck why) := ⟨why, rfl, different why h⟩

/-- Run the same accesses with two continuations. If the first run gets
past them, both continuations receive the same value, store and events.
The second continuation can then observe the value in isolation. -/
def Through (R : StrandReach) (keep : Bool) (k : α → Row P) (l : α → Row Q)
    (row : Row P) (otherRow : Row Q) : Prop :=
  ∀ s acc, OtherStuck (execRow R row s acc) ∨
    ∃ x s' acc', (keep = true → s' = s) ∧
      execRow R row s acc = execRow R (k x) s' acc' ∧
      execRow R otherRow s acc = execRow R (l x) s' acc'

private theorem doneAt {k : α → Row P} {l : α → Row Q} (x : α) :
    Through R keep k l (k x) (l x) :=
  fun _ _ => .inr ⟨x, _, _, fun _ => rfl, rfl, rfl⟩

private theorem outside {k : α → Row P} {l : α → Row Q} {row : Row Q} {why : String}
    (h : why.toList.take 5 ≠ "the d".toList) : Through R keep k l (.outside why) row := by
  intro s acc
  rw [execRow]
  exact .inl (other h)

private theorem via {k : α → Row P} {l : α → Row Q} {g : β → Row P} {g' : β → Row Q}
    {row : Row P} {otherRow : Row Q} (first : Through R keep g g' row otherRow)
    (next : ∀ y, Through R keep k l (g y) (g' y)) :
    Through R keep k l row otherRow := by
  intro s acc
  rcases first s acc with stop | ⟨y, u, es, hu, eq, also⟩
  · exact .inl stop
  rw [eq, also]
  rcases next y u es with stop | ⟨x, v, fs, hv, eq', also'⟩
  · exact .inl stop
  exact .inr ⟨x, v, fs, fun h => (hv h).trans (hu h), eq', also'⟩

private theorem reading {p : Place} {g : Held → Row P} {g' : Held → Row Q}
    {k : α → Row P} {l : α → Row Q}
    (next : ∀ h, Through R keep k l (g h) (g' h)) :
    Through R keep k l (.read p g) (.read p g') := by
  intro s acc
  rw [execRow]
  split
  · rename_i h ok got
    rw [execRow, ok, got]
    exact next h s _
  · left
    apply other
    decide

private theorem runBase {held : Bool} {p : KeyedPlace} {g : Held → Row P} {g' : Held → Row Q}
    {k : α → Row P} {l : α → Row Q} (next : ∀ h, Through R keep k l (g h) (g' h)) :
    Through R keep k l (withRunBase held p g) (withRunBase held p g') := by
  cases held with
  | true => exact reading next
  | false => exact next _

private theorem run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P} {l : Held → Row Q} :
    Through R keep k l (withRun sub? base lo hi k) (withRun sub? base lo hi l) := by
  simp only [withRun]
  repeat' first
    | exact doneAt _
    | (apply reading; intro)
    | (apply outside; decide)
    | split

private theorem throughDescriptor {d : DescriptorBorrow} {q : KeyedPlace} {i : Held}
    {k : Held → Row P} {l : Held → Row Q} :
    Through R keep k l (withDescriptor d q i k) (withDescriptor d q i l) := by
  simp only [withDescriptor]
  repeat' first | exact run | (apply reading; intro) | (apply outside; decide) | split

private theorem consuming {p : Place} {k : Held → Row P} {l : Held → Row Q} (move : keep ≠ true) :
    Through R keep k l (.consume p k) (.consume p l) := by
  intro s acc
  rw [execRow]
  split
  · rename_i h s' ok got put
    rw [execRow, ok, got, put]
    exact .inr ⟨h, s', _, fun h => (move h).elim, rfl, rfl⟩
  · left
    apply other
    decide

private theorem literalFailure {t : Tok} {why : String} (h : literalValue t = .error why) :
    why.toList.take 5 ≠ "the d".toList := by
  unfold literalValue at h
  (repeat' split at h) <;> cases h <;> decide

private theorem counting {k : Held → Row P} {l : Held → Row Q} (h : Held) :
    Through R keep k l (withCount k h) (withCount l h) := by
  simp only [withCount]
  split
  · exact doneAt _
  · apply outside; decide

private theorem paging {size : Nat} {k : Held → Row P} {l : Held → Row Q} (h : Held) :
    Through R keep k l (withPageCount size k h) (withPageCount size l h) := by
  simp only [withPageCount]
  split
  · exact doneAt _
  · apply outside; decide

private theorem entriesLength {g : Place → List Place → Row P} {g' : Place → List Place → Row Q}
    {k : α → Row P} {l : α → Row Q} (next : ∀ q ks, Through R keep k l (g q ks) (g' q ks)) (h : Held) :
    Through R keep k l (withEntriesLength g h) (withEntriesLength g' h) := by
  simp only [withEntriesLength]
  split
  · exact next _ _
  · apply outside; decide

private theorem keyBytes {ps : List Place} {g : Prelude.MapKey → Row P} {g' : Prelude.MapKey → Row Q}
    {k : α → Row P} {l : α → Row Q} (next : ∀ key, Through R keep k l (g key) (g' key)) :
    Through R keep k l (Row.readKeyBytes ps g) (Row.readKeyBytes ps g') := by
  induction ps generalizing g g' with
  | nil => exact next []
  | cons p ps ih =>
    refine reading fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => next (b :: key)
      | none => apply outside; decide
    | ref | range => apply outside; decide

private theorem mapEntries {p q : KeyedPlace} {k : Held → Row P} {l : Held → Row Q} :
    Through R keep k l (Row.mapEntries p.borrowed q.borrowed k) (Row.mapEntries p.borrowed q.borrowed l) := by
  refine reading fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact doneAt _
    | none => apply outside; decide
  | ref | range => apply outside; decide

theorem entries_last {key : Tree → Option KeyOffset} {p m set : Tree}
    (found : entriesBorrow? key p = some (m, set)) : ∃ step, placedLast? p = some (m, step, set) := by
  unfold entriesBorrow? at found
  cases last : placedLast? p with
  | none => rw [last] at found; cases found
  | some ends =>
    obtain ⟨m', step, set'⟩ := ends
    rw [last] at found
    simp only [Option.bind_some] at found
    split at found
    · cases found
      exact ⟨step, rfl⟩
    · cases found

theorem measured_last {prm : RowParams} {src : Source} {p b : Tree} {how : MeasureRead}
    (found : measured? prm src p = some (b, how)) : ∃ step, namedLast? p = some (b, step) := by
  unfold measured? at found
  cases last : namedLast? p with
  | none => rw [last] at found; cases found
  | some last' =>
    obtain ⟨b', step⟩ := last'
    rw [last] at found
    simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, _, same, _⟩ := found
    exact ⟨step, by rw [same]⟩

/-- The induction follows the mutual walks over atoms, places, steps and runs
together. Only a move consumes. Subscripts and range steps recurse through
their offsets. -/
private theorem paths (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (R : StrandReach) (keep : Bool) (fuel : Nat) :
    (∀ a (k : Held → Row P) (l : Held → Row Q), (keep = true → atomKeepsStore fuel a = true) →
      Through R keep k l (withAtom prm src act scope fuel a k) (withAtom prm src act scope fuel a l)) ∧
    (∀ p (k : KeyedPlace → Row P) (l : KeyedPlace → Row Q), (keep = true → placeKeepsStore fuel p = true) →
      Through R keep k l (withPlace prm src act scope fuel p k) (withPlace prm src act scope fuel p l)) ∧
    (∀ p ss (k : KeyedPlace → Row P) (l : KeyedPlace → Row Q), (keep = true → stepsKeepStore fuel ss = true) →
      Through R keep k l (withSteps prm src act scope fuel p ss k)
        (withSteps prm src act scope fuel p ss l)) ∧
    (∀ r (k : Held → Row P) (l : Held → Row Q), (keep = true → runKeepsStore fuel r = true) →
      Through R keep k l (withRunOf prm src act scope fuel r k) (withRunOf prm src act scope fuel r l)) ∧
    (∀ h s ss (k : KeyedPlace → Row P) (l : KeyedPlace → Row Q), (keep = true → rangeKeepsStore fuel s ss = true) →
      Through R keep k l (withRangeStep prm src act scope fuel h s ss k)
        (withRangeStep prm src act scope fuel h s ss l)) ∧
    (∀ h ss (k : KeyedPlace → Row P) (l : KeyedPlace → Row Q), (keep = true → elementKeepsStore fuel ss = true) →
      Through R keep k l (withElement prm src act scope fuel h ss k)
        (withElement prm src act scope fuel h ss l)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;>
        apply outside <;> decide
  | succ n ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    have plain (p : Tree) (k : Held → Row P) (l : Held → Row Q)
        (ok : keep = true → placeKeepsStore n p = true ∧
              (match namedLast? p with
              | some (b, _) =>
                placeKeepsStore n b &&
                  ((match runBorrow? b with
                    | some run => runKeepsStore n run
                    | none => true) &&
                    ((match referentHolder? b with
                      | some holder => placeKeepsStore n holder
                      | none => true) &&
                      (atomKeepsStore n (borrowAtom b) && placeKeepsStore n ((pagedOwner? b).getD b))))
              | none => true) = true) :
        Through R keep k l
          (match measured? prm src p with
          | some (b, .constant m) => withPlace prm src act scope n b fun _ => k (.owned (.int 64 false m))
          | some (b, .word path) => withPlace prm src act scope n b fun q => .read (q.below path).place k
          | some (b, .pages path size) =>
            match pagedOwner? b with
            | some owner =>
              withPlace prm src act scope n owner fun q => .read (q.below path).place (withPageCount size k)
            | none => .outside "a page count of a place that selects no pages"
          | some (b, .elements) =>
            match runBorrow? b with
            | some run => withRunOf prm src act scope n run (withCount k)
            | none =>
              match referentHolder? b with
              | some holder => withPlace prm src act scope n holder fun q => .read q.place (withCount k)
              | none =>
                match descriptorBorrow? (prm.storage src) b with
                | some _ => withAtom prm src act scope n (borrowAtom b) (withCount k)
                | none => .outside "a length of a place that is no run"
          | some (b, .entries) =>
            match referentHolder? b with
            | some holder =>
              withPlace prm src act scope n holder fun q => .read q.place (withEntriesLength fun p _ => .read p k)
            | none => .outside "a length of a place that selects no entries"
          | none => withPlace prm src act scope n p fun q => .read q.place k)
          (match measured? prm src p with
          | some (b, .constant m) => withPlace prm src act scope n b fun _ => l (.owned (.int 64 false m))
          | some (b, .word path) => withPlace prm src act scope n b fun q => .read (q.below path).place l
          | some (b, .pages path size) =>
            match pagedOwner? b with
            | some owner =>
              withPlace prm src act scope n owner fun q => .read (q.below path).place (withPageCount size l)
            | none => .outside "a page count of a place that selects no pages"
          | some (b, .elements) =>
            match runBorrow? b with
            | some run => withRunOf prm src act scope n run (withCount l)
            | none =>
              match referentHolder? b with
              | some holder => withPlace prm src act scope n holder fun q => .read q.place (withCount l)
              | none =>
                match descriptorBorrow? (prm.storage src) b with
                | some _ => withAtom prm src act scope n (borrowAtom b) (withCount l)
                | none => .outside "a length of a place that is no run"
          | some (b, .entries) =>
            match referentHolder? b with
            | some holder =>
              withPlace prm src act scope n holder fun q => .read q.place (withEntriesLength fun p _ => .read p l)
            | none => .outside "a length of a place that selects no entries"
          | none => withPlace prm src act scope n p fun q => .read q.place l) := by
      rcases found : measured? prm src p with _ | ⟨b, cell⟩
      · exact via (place p _ _ fun h => (ok h).1) fun _ => reading fun v => doneAt v
      have base (h : keep = true) : placeKeepsStore n b = true ∧
          (match runBorrow? b with
          | some run => runKeepsStore n run
          | none => true) = true ∧
          (match referentHolder? b with
          | some holder => placeKeepsStore n holder
          | none => true) = true ∧ atomKeepsStore n (borrowAtom b) = true ∧
          placeKeepsStore n ((pagedOwner? b).getD b) = true := by
        have kept := (ok h).2
        obtain ⟨step, last⟩ := measured_last found
        rw [last] at kept
        have parts := Bool.and_eq_true_iff.mp kept
        have more := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts.2).2
        exact ⟨parts.1, (Bool.and_eq_true_iff.mp parts.2).1, more.1, Bool.and_eq_true_iff.mp more.2⟩
      cases cell with
      | constant m =>
        exact via (place b (fun _ => k (.owned (.int 64 false m))) (fun _ => l (.owned (.int 64 false m)))
          fun h => (base h).1) fun _ => doneAt _
      | word path => exact via (place b _ _ fun h => (base h).1) fun _ => reading fun v => doneAt v
      | pages path size =>
        dsimp only
        cases held : pagedOwner? b with
        | some owner =>
          exact via (place owner _ _ fun h => by simpa only [held, Option.getD_some] using (base h).2.2.2.2)
            fun _ => reading fun h => paging h
        | none => apply outside; decide
      | elements =>
        dsimp only
        cases run : runBorrow? b with
        | some r =>
          exact via (runOf r _ _ fun h => by simpa only [run] using (base h).2.1) fun h => counting h
        | none =>
          dsimp only
          cases holds : referentHolder? b with
          | some holder =>
            exact via (place holder _ _ fun h => by simpa only [holds] using (base h).2.2.1)
              fun _ => reading fun h => counting h
          | none =>
            dsimp only
            cases descriptorBorrow? (prm.storage src) b with
            | some _ => exact via (atom _ _ _ fun h => (base h).2.2.2.1) fun h => counting h
            | none => apply outside; decide
      | entries =>
        dsimp only
        cases holds : referentHolder? b with
        | some holder =>
          exact via (place holder _ _ fun h => by simpa only [holds] using (base h).2.2.1)
            fun _ => reading fun h => entriesLength (fun _ _ => reading fun v => doneAt v) h
        | none => apply outside; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a k l safe
      rw [withAtom, withAtom]
      split
      · split
        · exact doneAt _
        · rename_i why err
          exact outside (literalFailure err)
      · rename_i t p kids
        have move : keep ≠ true := by
          intro h
          simpa [atomKeepsStore, kids] using safe h
        exact via (place p _ _ (fun h => (move h).elim)) (fun _ => consuming move)
      · rename_i x p kids
        cases found : runBorrow? p with
        | none =>
          have keeps (h : keep = true) : placeKeepsStore n p = true ∧
              (match namedLast? p with
              | some (b, _) =>
                match referentHolder? b with
                | some holder => placeKeepsStore n holder
                | none => true
              | none => true) = true := by
            have ok := safe h
            simp only [atomKeepsStore, kids, found] at ok
            exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
          have singlePlace := via (place p (fun q => k q.borrowed) (fun q => l q.borrowed) fun h => (keeps h).1)
            (fun q => doneAt (k := k) (l := l) q.borrowed)
          have whole : Through R keep k l
              (match descriptorBorrow? (prm.storage src) p with
              | some d => withPlace prm src act scope n d.base fun q =>
                match d.index with
                | some a => withAtom prm src act scope n a fun h => withDescriptor d q h k
                | none => withDescriptor d q (.owned (.int 64 false 0)) k
              | none => withPlace prm src act scope n p fun q => k q.borrowed)
              (match descriptorBorrow? (prm.storage src) p with
              | some d => withPlace prm src act scope n d.base fun q =>
                match d.index with
                | some a => withAtom prm src act scope n a fun h => withDescriptor d q h l
                | none => withDescriptor d q (.owned (.int 64 false 0)) l
              | none => withPlace prm src act scope n p fun q => l q.borrowed) := by
            cases desc : descriptorBorrow? (prm.storage src) p with
            | none => exact singlePlace
            | some d =>
              dsimp only
              have ok := fun h => keeps_descriptor kids found desc (safe h)
              refine via (place d.base _ _ fun h => (ok h).1) fun q => ?_
              cases ei : d.index with
              | some i =>
                exact via (atom i _ _ fun h => (ok h).2 _ ei) fun _ => throughDescriptor
              | none => exact throughDescriptor
          dsimp only
          cases chosen : entriesBorrow? (prm.key src) p with
          | some ends =>
            obtain ⟨m, set⟩ := ends
            have parts (h : keep = true) : placeKeepsStore n m = true ∧ placeKeepsStore n set = true := by
              have ok := safe h
              simp only [atomKeepsStore, kids, found] at ok
              obtain ⟨step, last⟩ := entries_last chosen
              have kept := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
              rw [last] at kept
              exact Bool.and_eq_true_iff.mp kept
            exact via (place m _ _ fun h => (parts h).1) fun _ => via (place set _ _ fun h => (parts h).2)
              fun _ => mapEntries
          | none =>
          dsimp only
          rcases cell : measured? prm src p with _ | ⟨b, how⟩
          · exact whole
          cases how with
          | constant | elements | word | pages => exact whole
          | entries =>
            dsimp only
            cases holds : referentHolder? b with
            | none => apply outside; decide
            | some holder =>
              refine via (place holder _ _ fun h => ?_)
                fun _ => reading fun h => entriesLength (fun q ks => doneAt (Held.ref q ks)) h
              obtain ⟨step, last⟩ := measured_last cell
              have kept := (keeps h).2
              rw [last] at kept
              simpa only [holds] using kept
        | some r =>
          exact runOf r k l fun h => by simpa only [atomKeepsStore, kids, found] using safe h
      · refine plain _ k l fun h => ?_
        have ok := safe h
        rw [atomKeepsStore] at ok
        split at ok <;> first | grind | simp_all
      · apply outside; decide
    · intro p k l safe
      rw [withPlace, withPlace]
      split
      · rename_i x ss kids
        split
        · apply steps
          intro h
          simpa only [placeKeepsStore, kids, List.tail_cons] using safe h
        · apply outside
          change ("the name " ++ x.text ++ " is not in scope").toList.take 5 ≠ _
          rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]
          decide
      · apply outside; decide
    · intro p ss k l safe
      cases ss with
      | nil => rw [withSteps, withSteps]; exact doneAt _
      | cons s rest =>
        have tail (h : keep = true) : stepsKeepStore n rest = true := by
          have ok := safe h
          rw [stepsKeepStore.eq_def] at ok
          exact (Bool.and_eq_true_iff.mp ok).1
        rw [withSteps, withSteps]
        split
        · split
          · exact steps _ _ _ _ tail
          · apply outside; decide
        · split
          · exact steps _ _ _ _ tail
          · apply outside; decide
        · rename_i t kids
          apply reading
          intro held
          cases held with
          | owned => apply outside; decide
          | ref q ks => exact steps ⟨q, ks⟩ rest k l tail
          | range base elems =>
            cases rest with
            | nil => apply outside; decide
            | cons s' more =>
              have next (h : keep = true) :
                  (if hasNode s'.kids "range_tail" then rangeKeepsStore n s' more
                    else elementKeepsStore n (s' :: more)) = true := by
                have ok := safe h
                rw [stepsKeepStore.eq_def] at ok
                simpa only [kids] using (Bool.and_eq_true_iff.mp ok).2
              dsimp only
              split
              · rename_i ranged
                exact range _ _ _ _ _ fun h => (ite_eq_left ranged).symm.trans (next h)
              · rename_i ranged
                exact element _ _ _ _ fun h => (ite_eq_right ranged).symm.trans (next h)
        · have next (h : keep = true) := by
            have ok := safe h
            rw [stepsKeepStore.eq_def] at ok
            exact (Bool.and_eq_true_iff.mp ok).2
          split
          · refine range _ _ _ _ _ fun h => ?_
            have offset := next h
            split at offset <;> grind
          split
          · refine via (atom _ _ _ ?_) ?_
            · intro h
              have offset := next h
              split at offset <;> grind
            · intro i
              split
              · simp only [withSlot]
                repeat' first
                  | exact steps _ _ _ _ tail
                  | (apply reading; intro)
                  | (apply outside; decide)
                  | split
              · apply outside; decide
          · refine via (atom _ _ _ ?_) ?_
            · intro h
              have offset := next h
              split at offset <;> grind
            · intro i
              split
              · exact keyBytes fun _ => steps _ _ _ _ tail
              · apply outside; decide
          · apply outside; decide
        · apply outside; decide
    · intro r k l safe
      have parts (h : keep = true) : placeKeepsStore n (r.holder.getD r.base) = true ∧
          atomKeepsStore n r.lo = true ∧ atomKeepsStore n r.hi = true := by
        simpa only [runKeepsStore, Bool.and_eq_true] using safe h
      rw [withRunOf, withRunOf]
      exact via (place (r.holder.getD r.base) _ _ fun h => (parts h).1) fun _ => runBase fun _ =>
        via (atom r.lo _ _ fun h => (parts h).2.1) fun _ =>
          via (atom r.hi _ _ fun h => (parts h).2.2) fun _ => run
    · intro h s ss k l safe
      rw [withRangeStep, withRangeStep]
      split
      · rename_i a b ends
        have parts (h : keep = true) : atomKeepsStore n a = true ∧ atomKeepsStore n b = true ∧
            elementKeepsStore n ss = true := by
          simpa only [rangeKeepsStore, ends, Bool.and_eq_true] using safe h
        exact via (atom a _ _ fun h => (parts h).1) fun _ => via (atom b _ _ fun h => (parts h).2.1) fun _ =>
          via run fun formed => element formed ss k l fun h => (parts h).2.2
      · apply outside; decide
    · intro h ss k l safe
      cases ss with
      | nil => rw [withElement, withElement]; apply outside; decide
      | cons s rest =>
        rw [withElement, withElement]
        split
        · rename_i tok a ts kids
          split
          · apply outside; decide
          split
          · apply outside; decide
          have offsets (h : keep = true) :
              atomKeepsStore n a = true ∧ stepsKeepStore n rest = true := by
            simpa only [elementKeepsStore, kids, Bool.and_eq_true] using safe h
          refine via (atom a _ _ (fun h => (offsets h).1)) ?_
          intro i
          split
          · split
            · exact steps _ _ _ _ (fun h => (offsets h).2)
            · apply outside; decide
          · apply outside; decide
        · apply outside; decide

/-- A single referent step has precisely two reads, with no intervening
write. The whole referent must be a plain reference's target. -/
private theorem referent (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (b : Tree) (k : Held → Row P) (R : StrandReach) (s : Store) (acc : List RowEvent)
    (r : String) (site : referentAtom? scope b = some r) :
    let res := execRow R (withAtom prm src act scope fuel b k) s acc
    OtherStuck res ∨ ∃ q ks h,
      s.get? ((Place.binding act r).redirectBy R.redirect) = some (.ref q ks) ∧
      s.get? (q.redirectBy R.redirect) = some h ∧
      res = execRow R (k h) s
        ((acc ++ [.access { kind := .read, place := (Place.binding act r).redirectBy R.redirect } none]) ++
          [.access { kind := .read, place := q.redirectBy R.redirect } none]) := by
  unfold referentAtom? at site
  split at site <;> try contradiction
  rename_i name x suffix kids
  split at site <;> try contradiction
  rename_i tok step
  dsimp only
  cases fuel with
  | zero => rw [withAtom, execRow]; left; apply other; decide
  | succ n =>
    by_cases borrow : name = "borrow_expr"
    · subst name
      have whole : runBorrow? suffix = none := by
        unfold runBorrow?
        rw [step]
        rfl
      have unmeasured : measured? prm src suffix = none := by
        unfold measured? namedLast?
        rw [step]
        rfl
      have single : entriesBorrow? (prm.key src) suffix = none := by
        unfold entriesBorrow? placedLast?
        rw [step]
        rfl
      have desc : descriptorBorrow? (prm.storage src) suffix = none := by
        unfold descriptorBorrow?
        rw [step]
        rfl
      cases n <;> simp only [withAtom, kids, whole, single, desc, unmeasured, withPlace, step, execRow] <;>
        left <;> apply other <;> decide
    have unmeasured : measured? prm src (.node name [.node "pbase" [.leaf x], suffix]) = none := by
      cases suffix with
      | leaf => cases step
      | node p ks =>
        cases (show ks = [.leaf tok] from step)
        rfl
    have plain : withAtom prm src act scope (n + 1) b k =
        withPlace prm src act scope n (.node name [.node "pbase" [.leaf x], suffix])
          (fun p => .read p.place k) := by
      rw [withAtom, kids]
      split
      · grind
      · grind
      · grind
      · rename_i p same
        simp only [List.cons.injEq, and_true] at same
        subst same
        rw [unmeasured]
      · grind
    rw [plain]
    cases n with
    | zero => rw [withPlace, execRow]; left; apply other; decide
    | succ n =>
      simp only [withPlace, Tree.kids, site]
      cases n with
      | zero => rw [withSteps, execRow]; left; apply other; decide
      | succ n =>
        simp only [withSteps, step]
        rw [execRow]
        split
        · rename_i held _ ref
          cases held with
          | owned | range => rw [execRow]; left; apply other; decide
          | ref q ks =>
            cases n with
            | zero =>
              simp only [derefStep, withSteps, execRow]
              left; apply other; decide
            | succ n =>
              simp only [derefStep, withSteps]
              rw [execRow]
              split
              · rename_i h _ got
                exact .inr ⟨q, ks, h, ref, got, rfl⟩
              · left; apply other; decide
        · left; apply other; decide

end ReferentOperand

open ReferentOperand

theorem infixReadsReferent : InfixReadsReferent := by
  intro P prm src act scope fuel e a op b k R s acc r kids site
  let app := fun (x y : Held) =>
    match ownedAll [x, y] with
    | some vs => fromResult (prm.operation (String.join (op.tokens.map Tok.text)) [] vs) k
    | none => Row.outside "an operation on a reference"
  let right := fun x => withAtom prm src act scope fuel b (app x)
  have row : withExpr prm src act scope fuel e k = withAtom prm src act scope fuel a right := by
    simp only [withExpr, kids, withAtoms, right, app]
    rfl
  dsimp only
  rw [row]
  rcases (paths (P := P) (Q := Held) prm src act scope R (atomKeepsStore fuel a) fuel).1
      a right finishAtom id s acc with stop | ⟨x, u, es, same, first, alone⟩
  · exact .inl stop
  rw [finishAtom, execRow] at alone
  rw [first]
  rcases referent prm src act scope fuel b (app x) R u es r site with
    stop | ⟨q, ks, y, ref, got, second⟩
  · exact .inl stop
  dsimp only [right]
  rw [second]
  cases x <;> cases y <;>
    try (left; simp only [app, ownedAll, Option.map, execRow]; apply other; decide)
  rename_i va vb
  refine .inr ⟨va, u, es, q, ks, vb, alone, same, ref, got, ?_⟩
  simp only [app, ownedAll, Option.map]
  cases opResult : prm.operation (String.join (op.tokens.map Tok.text)) [] [va, vb] with
  | error why => exact .inl ⟨why, rfl, rfl⟩
  | ok v => exact .inr ⟨v, _, rfl, rfl⟩

namespace ReferentOperand

variable {P : Type}

/-- Where the row can report this stop, including through its control
after the accesses are complete. -/
def Reports (sp : String) : RowResult P → Prop
  | .stuck why => why = domainFailureText sp
  | .ok _ _ ctl => ∃ env m st f callers accs eff,
      applyControl env m st f callers ctl accs eff = .stop (.stuck (domainFailureText sp))

private theorem other_not_report {res : RowResult P} (h : OtherStuck res) (sp : String) :
    ¬ Reports sp res := by
  obtain ⟨why, rfl, ne⟩ := h
  exact ne sp

private theorem reportRow (c : SourceCodeK) (env : Env) (m : Machine SourcePt)
    (st : Strand SourcePt) (f : Frame SourcePt) (callers : List (Frame SourcePt)) (sp : String)
    (frames : st.frames = f :: callers)
    (stop : rowStep c env m st = .stop (.stuck (domainFailureText sp))) :
    Reports sp (execRow st.reach (Code.rowAt c f.point f.act) m.store []) := by
  unfold rowStep at stop
  rw [frames] at stop
  cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | stuck why =>
    simp only [hr, StrandStep.stop.injEq, Stop.stuck.injEq] at stop
    exact stop
  | ok u evs ctl =>
    simp only [hr] at stop
    exact ⟨env, _, st, f, callers, _, _, stop⟩

private theorem reportStep (c : SourceCodeK) (env : Env) (m : Machine SourcePt) (s : StrandId)
    (st : Strand SourcePt) (f : Frame SourcePt) (sp : String)
    (ready : Ready m s f) (hs : m.strand? s = some st)
    (stop : stepStrand c env m s = .stop (.stuck (domainFailureText sp))) :
    Reports sp (execRow st.reach (sourceRowOf c.params c.source posInfo f.point f.act) m.store []) := by
  obtain ⟨he, st', hs', hc, hp, hm, callers, hf⟩ := ready
  have eq := Option.some.inj (hs'.symm.trans hs)
  subst st'
  cases hx : m.exhausted env with
  | true => simp [stepStrand, he, hs, hc, hx] at stop
  | false =>
    have row : rowStep c env m { st with steps := st.steps + 1 } =
        .stop (.stuck (domainFailureText sp)) := by
      simpa only [stepStrand, he, hs, hc, hx, Bool.false_eq_true, ↓reduceIte, hp, hm] using stop
    exact reportRow c env m { st with steps := st.steps + 1 } f callers sp hf row

private theorem edge_not_report (mk : SourcePt → List Passed → P) (prm : RowParams)
    (info : PosLookup) (fn : SourceFn) (act : ActId) (pos : SPos) (ph : Nat)
    (established : List String) (target : Option Arrival) (first : List (Place × (Owned → List ObjId)))
    (R : StrandReach) (s : Store) (acc : List RowEvent) (sp : String) :
    ¬ Reports sp (execRow R (edge mk prm info fn act pos ph established target first) s acc) := by
  unfold edge
  split
  · rw [execRow, Reports]
    apply different; decide
  · dsimp only
    split
    · rw [execRow, Reports]
      rintro ⟨env, m, st, f, callers, accs, eff, stop⟩
      simp [applyControl] at stop
    · rw [execRow, Reports]
      rintro ⟨env, m, st, f, callers, accs, eff, stop⟩
      simp only [applyControl] at stop
      split at stop <;> try contradiction
      exact different _ (by decide) sp (Stop.stuck.inj (StrandStep.stop.inj stop))

/-- An assignment's write over its target `q`, with the read of the value it
displaces. -/
def displace (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (jump : List (Place × (Owned → List ObjId)) → Row P) (v : Held) (q : KeyedPlace) : Row P :=
  match prm.displaced src pt act with
  | none => .outside "whether an assignment's target holds a value waits for part L4"
  | some .vacant => .write q.place v (jump [])
  | some (.held walk) =>
    .read q.place fun o => .write (Place.binding act displacedName) o
      (.write q.place v (jump [(Place.binding act displacedName, walk)]))

/-- The continuation of the right side of an assignment. -/
def assign (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) (pi : PosInfo)
    (jump : List (Place × (Owned → List ObjId)) → Row P) (v : Held) : Row P :=
  match pi.stmt.kids.find? (·.prod == "place") with
  | some p => withPlace prm src act pi.scope pi.fuel p (displace prm src pt act jump v)
  | none => .outside "an assignment with no target"

/-- An assignment of an operation over an atom that keeps the store and a
referent moves no part of a binding. -/
private theorem noPartMoves {scope refScope : List (String × String)} {fuel : Nat} {s e a op b : Tree} {r : String}
    (kind : s.prod = "set_stmt") (he : s.kids.find? (·.prod == "expr") = some e)
    (kids : e.kids = [a, .node "infix_tail" [op, b]]) (keep : atomKeepsStore (fuel + 1) a = true)
    (site : referentAtom? refScope b = some r) : partMove? scope s = none := by
  have first : movedPart? a = none := by
    unfold movedPart?
    split
    · rename_i eq
      simp [atomKeepsStore, eq] at keep
    · rfl
  have second : movedPart? b = none := by
    unfold referentAtom? at site
    split at site
    · rename_i eq
      simp [movedPart?, eq]
    · cases site
  have none_ended : endedOwners scope s = [] := by
    have operands : (rowExprs s).flatMap operandsOf = [a, b] := by simp [rowExprs, kind, he, operandsOf, kids]
    unfold endedOwners updateOperands
    rw [operands]
    cases isInPlaceUpdate s.kids <;> simp [first, second] <;> rfl
  simp only [partMove?, none_ended]

set_option maxHeartbeats 1000000 in
private theorem set_row (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (fn : SourceFn) (pi : PosInfo)
    (e a op b : Tree) (hf : src.fn? pt.fn = some fn) (hi : info fn pt.pos = some pi)
    (ordinary : pt.caller = none) (phase : pt.phase = 0) (kind : pi.stmt.prod = "set_stmt")
    (he : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (kids : e.kids = [a, .node "infix_tail" [op, b]]) (moves : partMove? pi.scope pi.stmt = none) :
    sourceRowWith mk prm src info pt act =
      withExpr prm src act pi.scope pi.fuel e
        (assign prm src pt act pi (fun rel => edge mk prm info fn act pt.pos 0 [] pi.next rel)) := by
  have call : callOf prm src e = none := by simp only [callOf, kids]
  have target : instanceOf? prm src pt.fn none e = none := by simp only [instanceOf?, kids]
  have object : objectOf prm src e = none := by simp only [objectOf, kids]
  have update : updateOf prm src pi.stmt = none := by simp only [updateOf, he, Option.bind_some, call]
  have targetUpdate : targetUpdateOf? prm src pt.fn pi.stmt = none := by
    simp only [targetUpdateOf?, he, Option.bind_some, target]
  have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by
    unfold listStage?
    rw [kind]
    rfl
  simp only [sourceRowWith, ordinary, hf, hi, stage, moves]
  simp only [stmtRow, phase, kind, update, targetUpdate, he, call, object, target, beq_self_eq_true, ↓reduceIte,
    show ¬ leavePhase 0 ≤ 0 from by decide, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true]
  rfl

private theorem displace_not_report (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (R : StrandReach) (sp : String) (jump : List (Place × (Owned → List ObjId)) → Row P)
    (next : ∀ rel s acc, ¬ Reports sp (execRow R (jump rel) s acc)) (v : Held) (q : KeyedPlace) (s : Store)
    (acc : List RowEvent) : ¬ Reports sp (execRow R (displace prm src pt act jump v q) s acc) := by
  have write : ∀ (p : Place) (h : Held) (row : Row P), (∀ s acc, ¬ Reports sp (execRow R row s acc)) →
      ∀ s acc, ¬ Reports sp (execRow R (.write p h row) s acc) := by
    intro p h row after s acc
    rw [execRow]
    split
    · exact after _ _
    · rw [Reports]
      apply different; decide
  unfold displace
  split
  · rw [execRow, Reports]
    apply different; decide
  · exact write _ _ _ (next _) _ _
  · rw [execRow]
    split
    · exact write _ _ _ (write _ _ _ (next _)) _ _
    · rw [Reports]
      apply different; decide

private theorem assign_not_report (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) (pi : PosInfo)
    (R : StrandReach) (sp : String) (jump : List (Place × (Owned → List ObjId)) → Row P)
    (next : ∀ rel s acc, ¬ Reports sp (execRow R (jump rel) s acc)) (v : Held) (s : Store)
    (acc : List RowEvent) : ¬ Reports sp (execRow R (assign prm src pt act pi jump v) s acc) := by
  unfold assign
  split
  · rename_i p _
    rcases (paths (P := P) (Q := KeyedPlace) prm src act pi.scope R false pi.fuel).2.1 p
        (displace prm src pt act jump v) (fun q => .finish (.goto q)) (by simp) s acc with
      stop | ⟨q, u, es, _, eq, _⟩
    · exact other_not_report stop sp
    rw [eq]
    exact displace_not_report prm src pt act R sp jump next v q _ _
  · rw [execRow, Reports]
    apply different; decide

end ReferentOperand

theorem stepStuckAtDomain : StepStuckAtDomain := by
  intro c sp r env m s f st route ready hs direct site stop
  have report := reportStep c env m s st f sp ready hs stop
  unfold referentOperandSite? at site
  split at site <;> try contradiction
  rename_i fn hf
  split at site <;> try contradiction
  rename_i pi hi
  split at site <;> try contradiction
  rename_i kind
  split at site <;> try contradiction
  rename_i e he
  split at site <;> try contradiction
  rename_i a op b kids
  split at site <;> try contradiction
  rename_i keep
  obtain ⟨name, refSite, pair⟩ := Option.map_eq_some_iff.mp site
  injection pair with spelling binding
  subst name
  let jump := fun rel => edge (fun q _ => q) c.params posInfo fn f.act f.point.pos 0 [] pi.next rel
  let k := assign c.params c.source f.point f.act pi jump
  unfold sourceRowOf at report
  have ordinary : f.point.caller = none := by
    cases h : f.point.caller with
    | none => rfl
    | some _ =>
      simp only [sourceRowWith, h, execRow, Reports] at report
      exact False.elim (different _ (by decide) sp report)
  have moves : partMove? pi.scope pi.stmt = none := by
    have fuel : pi.fuel = (pi.fuel - 1) + 1 := by
      obtain ⟨s0, _, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ _ = some pi from hi)
      rfl
    rw [fuel] at keep
    exact noPartMoves kind.2 he kids keep refSite
  rw [set_row _ _ _ _ _ _ fn pi e a op b hf hi ordinary kind.1 kind.2 he kids moves] at report
  rcases infixReadsReferent c.params c.source f.act pi.scope pi.fuel e a op b k st.reach
      m.store [] r kids refSite with before | ⟨va, u, events, q, _, vb, alone, same, ref, got, outcome⟩
  · exact False.elim (other_not_report before sp report)
  have first : firstOperandAt c f st.reach m.store = some (.ok m.store events (.goto (.owned va))) := by
    rw [same keep] at alone
    simp [firstOperandAt, hf, hi, he, kids, alone]
  have noCopies : st.reach.redirect = [] := by
    unfold Strand.reach
    split <;> exact direct
  rw [same keep, noCopies] at ref got
  have held : rootHeld m.store f.act (referentName r) = some (.owned vb) := by
    simp only [Place.redirectBy, List.find?_nil] at ref got
    simp [rootHeld, referentBinding_referentName, ref, got]
  rcases outcome with ⟨why, fail, eq⟩ | ⟨v, es, _, eq⟩
  · rw [eq, Reports] at report
    rw [spelling, route, report] at fail
    obtain ⟨o, ts, resolved⟩ := (tableDomainFailure sp [] [va, vb]).mp fail
    exact ⟨va, vb, o, ts, events, first, held, resolved⟩
  · rw [eq] at report
    refine False.elim (assign_not_report c.params c.source f.point f.act pi st.reach sp jump ?_
      (.owned v) u es report)
    exact fun _ _ _ => edge_not_report _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem divisionStuckOnlyAtZero : DivisionStuckOnlyAtZero := by
  intro c r env m s f st route ready hs direct site stop
  obtain ⟨va, vb, o, ts, _, _, held, row⟩ :=
    stepStuckAtDomain c "/" r env m s f st route ready hs direct site stop
  have fail := (tableDomainFailure "/" [] [va, vb]).mpr ⟨o, ts, row⟩
  obtain ⟨t, a, b, eq, _, _, domain⟩ := (divisionDomainFailure [va, vb]).mp fail
  obtain ⟨rfl, rest⟩ := List.cons.inj eq
  obtain ⟨rfl, _⟩ := List.cons.inj rest
  exact ⟨t, a, b, held, domain, fun h => (divDomain_unsigned h a b).mp domain⟩

end Kernel
