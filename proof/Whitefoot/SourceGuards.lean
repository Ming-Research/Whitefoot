module

public import Whitefoot.BodyPositions
public import Whitefoot.RowReasons.Sites
public import Whitefoot.SourceRowsProof
public import Whitefoot.SourceViews
public import Whitefoot.SyntaxProof.ReferentOperand

/-!
# A guard of an accepted source only reads

SHARE-2 lets a guard only read, and a consumption is a write [EXEC-3]. Where
the judgments of chapter 12 reject nothing of a source, no operand of a guard
consumes and no guard calls the exchange (`guardWritesOf_nil`), so the row that
evaluates a guard makes reads alone (`withExpr_onlyReads`), and the test the
machine takes from it never stops for a guard that writes, consumes or claims
(`atomicHeaderBy_onlyReads`).

The walk over operands follows `atomKeepsStore`, which finds a `move` along
the way `withAtom` evaluates an operand. It holds for any tree. It splits the
same matches as the proof in `SyntaxProof/ReferentOperand.lean`, and Lean
generates the lemmas of a split under one name in each file, so this file
imports that one.
-/

@[expose] public section


namespace Kernel

/-- A row that makes reads alone and goes on at a point, or stops for a reason
that is none of a guard's. -/
inductive OnlyReads {P : Type} : Row P → Prop where
  | read (p : Place) (k : Held → Row P) : (∀ h, OnlyReads (k h)) → OnlyReads (.read p k)
  | outside (why : String) : why ∉ guardStops → OnlyReads (.outside why)
  | goto (p : P) : OnlyReads (.finish (.goto p))

/-- No reason a guard's test gives by itself is one of a guard's. -/
def Test.OnlyReads : Test → Prop
  | .read _ k => ∀ h, (k h).OnlyReads
  | .result _ => True
  | .outside why => why ∉ guardStops

namespace SourceGuards

/-! ## Reasons -/

theorem guardStops_contexts : ∀ why ∈ guardStops, stuckOwner why = some .contexts := by decide +kernel

private theorem other {why : String} (h : stuckOwner why ≠ some .contexts) : why ∉ guardStops :=
  fun mem => h (guardStops_contexts why mem)

private theorem begins {why : String} (h : why.toList.take 3 ≠ "a g".toList) : why ∉ guardStops := by
  have all : ∀ r ∈ guardStops, r.toList.take 3 = "a g".toList := by decide +kernel
  exact fun mem => h (all why mem)

private theorem name_reason (x : String) : s!"the name {x} is not in scope" ∉ guardStops := by
  apply begins
  change ("the name " ++ x ++ " is not in scope").toList.take 3 ≠ _
  rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]
  decide

private theorem instance_reason (x : String) : s!"no instance of {x} at a call position here" ∉ guardStops := by
  apply begins
  change ("no instance of " ++ x ++ " at a call position here").toList.take 3 ≠ _
  rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]
  decide

private theorem literal_reason {t : Tok} {why : String} (h : literalValue t = .error why) : why ∉ guardStops := by
  unfold literalValue at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

/-! ## Operands -/

section Operands

variable {P : Type} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem reads_runBase {held : Bool} {p : KeyedPlace} {k : Held → Row P} (hk : ∀ h, OnlyReads (k h)) :
    OnlyReads (withRunBase held p k) := by
  cases held with
  | true => exact .read p.place k hk
  | false => exact hk _

private theorem reads_run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hk : ∀ h, OnlyReads (k h)) : OnlyReads (withRun sub? base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | (apply OnlyReads.read; intro)
    | split

private theorem reads_descriptor {d : DescriptorBorrow} {q : KeyedPlace} {i : Held}
    {k : Held → Row P} (hk : ∀ h, OnlyReads (k h)) : OnlyReads (withDescriptor d q i k) := by
  unfold withDescriptor
  repeat' first | exact reads_run hk | exact .outside _ (by decide +kernel) | (apply OnlyReads.read; intro) | split

private theorem reads_count {k : Held → Row P} (hk : ∀ h, OnlyReads (k h)) (h : Held) :
    OnlyReads (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem reads_pages {size : Nat} {k : Held → Row P} (hk : ∀ h, OnlyReads (k h)) (h : Held) :
    OnlyReads (withPageCount size k h) := by
  simp only [withPageCount]
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem reads_entries {k : Place → List Place → Row P} (hk : ∀ p ks, OnlyReads (k p ks)) (h : Held) :
    OnlyReads (withEntriesLength k h) := by
  simp only [withEntriesLength]
  split
  · exact hk _ _
  · exact .outside _ (by decide +kernel)

private theorem reads_keyBytes {ps : List Place} {k : Prelude.MapKey → Row P} (hk : ∀ key, OnlyReads (k key)) :
    OnlyReads (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine .read _ _ fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside _ (by decide +kernel)
    | ref | range => exact .outside _ (by decide +kernel)

private theorem reads_mapEntries {p q : KeyedPlace} {k : Held → Row P} (hk : ∀ h, OnlyReads (k h)) :
    OnlyReads (Row.mapEntries p.borrowed q.borrowed k) := by
  refine .read _ _ fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside _ (by decide +kernel)
  | ref | range => exact .outside _ (by decide +kernel)

/-- The walks over atoms, places, steps and runs together: each consumes only
at a `move`, which its check finds. -/
private theorem reads_operands (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) :
    (∀ n (k : Held → Row P), atomKeepsStore fuel n = true → (∀ h, OnlyReads (k h)) →
      OnlyReads (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), placeKeepsStore fuel n = true → (∀ q, OnlyReads (k q)) →
      OnlyReads (withPlace prm src act scope fuel n k)) ∧
    (∀ p ss (k : KeyedPlace → Row P), stepsKeepStore fuel ss = true → (∀ q, OnlyReads (k q)) →
      OnlyReads (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), runKeepsStore fuel r = true → (∀ h, OnlyReads (k h)) →
      OnlyReads (withRunOf prm src act scope fuel r k)) ∧
    (∀ h s ss (k : KeyedPlace → Row P), rangeKeepsStore fuel s ss = true → (∀ q, OnlyReads (k q)) →
      OnlyReads (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ h ss (k : KeyedPlace → Row P), elementKeepsStore fuel ss = true → (∀ q, OnlyReads (k q)) →
      OnlyReads (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;>
      exact .outside _ (by decide +kernel)
  | succ n ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    have plain (p : Tree) (k : Held → Row P)
        (ok : placeKeepsStore n p = true ∧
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
              | none => true) = true) (hk : ∀ h, OnlyReads (k h)) :
        OnlyReads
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
          | none => withPlace prm src act scope n p fun q => .read q.place k) := by
      rcases found : measured? prm src p with _ | ⟨b, cell⟩
      · exact place p _ ok.1 fun q => .read q.place k hk
      have base : placeKeepsStore n b = true ∧
          (match runBorrow? b with
          | some run => runKeepsStore n run
          | none => true) = true ∧
          (match referentHolder? b with
          | some holder => placeKeepsStore n holder
          | none => true) = true ∧ atomKeepsStore n (borrowAtom b) = true ∧
          placeKeepsStore n ((pagedOwner? b).getD b) = true := by
        have kept := ok.2
        obtain ⟨step, last⟩ := ReferentOperand.measured_last found
        rw [last] at kept
        have parts := Bool.and_eq_true_iff.mp kept
        have more := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts.2).2
        exact ⟨parts.1, (Bool.and_eq_true_iff.mp parts.2).1, more.1, Bool.and_eq_true_iff.mp more.2⟩
      cases cell with
      | constant m => exact place b _ base.1 fun _ => hk _
      | word path => exact place b _ base.1 fun q => .read _ k hk
      | pages path size =>
        dsimp only
        cases held : pagedOwner? b with
        | some owner =>
          exact place owner _ (by simpa only [held, Option.getD_some] using base.2.2.2.2) fun q =>
            .read _ _ (reads_pages hk)
        | none => exact .outside _ (by decide +kernel)
      | elements =>
        dsimp only
        cases run : runBorrow? b with
        | some r => exact runOf r _ (by simpa only [run] using base.2.1) (reads_count hk)
        | none =>
          dsimp only
          cases holds : referentHolder? b with
          | some holder =>
            exact place holder _ (by simpa only [holds] using base.2.2.1) fun q => .read q.place _ (reads_count hk)
          | none =>
            dsimp only
            cases descriptorBorrow? (prm.storage src) b with
            | some _ => exact atom _ _ base.2.2.2.1 (reads_count hk)
            | none => exact .outside _ (by decide +kernel)
      | entries =>
        dsimp only
        cases holds : referentHolder? b with
        | some holder =>
          exact place holder _ (by simpa only [holds] using base.2.2.1) fun q =>
            .read q.place _ (reads_entries fun p _ => .read p k hk)
        | none => exact .outside _ (by decide +kernel)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a k safe hk
      rw [withAtom]
      split
      · split
        · exact hk _
        · rename_i why err
          exact .outside _ (literal_reason err)
      · rename_i t p kids
        exfalso
        simp [atomKeepsStore, kids] at safe
      · rename_i x p kids
        cases found : runBorrow? p with
        | none =>
          have ok := safe
          simp only [atomKeepsStore, kids, found] at ok
          have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
          have keeps := Bool.and_eq_true_iff.mp both.1
          have singlePlace := place p (fun q => k q.borrowed) keeps.1 fun q => hk q.borrowed
          have whole : OnlyReads (match descriptorBorrow? (prm.storage src) p with
              | some d => withPlace prm src act scope n d.base fun q =>
                match d.index with
                | some a => withAtom prm src act scope n a fun h => withDescriptor d q h k
                | none => withDescriptor d q (.owned (.int 64 false 0)) k
              | none => withPlace prm src act scope n p fun q => k q.borrowed) := by
            cases desc : descriptorBorrow? (prm.storage src) p with
            | none => exact singlePlace
            | some d =>
              dsimp only
              have ok := keeps_descriptor kids found desc safe
              refine place d.base _ ok.1 fun q => ?_
              cases ei : d.index with
              | some i => exact atom i _ (ok.2 _ ei) fun _ => reads_descriptor hk
              | none => exact reads_descriptor hk
          dsimp only
          cases chosen : entriesBorrow? (prm.key src) p with
          | some ends =>
            obtain ⟨m, set⟩ := ends
            obtain ⟨step, last⟩ := ReferentOperand.entries_last chosen
            have kept := both.2
            rw [last] at kept
            have parts := Bool.and_eq_true_iff.mp kept
            exact place m _ parts.1 fun q => place set _ parts.2 fun s => reads_mapEntries hk
          | none =>
          dsimp only
          rcases cell : measured? prm src p with _ | ⟨b, how⟩
          · exact whole
          cases how with
          | constant | elements | word | pages => exact whole
          | entries =>
            dsimp only
            cases holds : referentHolder? b with
            | none => exact .outside _ (by decide +kernel)
            | some holder =>
              refine place holder _ ?_ fun q => .read q.place _ (reads_entries fun p ks => hk (.ref p ks))
              obtain ⟨step, last⟩ := ReferentOperand.measured_last cell
              have kept := keeps.2
              rw [last] at kept
              simpa only [holds] using kept
        | some r => exact runOf r k (by simpa only [atomKeepsStore, kids, found] using safe) hk
      · refine plain _ k ?_ hk
        have ok := safe
        rw [atomKeepsStore] at ok
        split at ok <;> first | grind | simp_all
      · exact .outside _ (by decide +kernel)
    · intro p k safe hk
      rw [withPlace]
      split
      · rename_i x ss kids
        split
        · exact steps _ _ k (by simpa only [placeKeepsStore, kids, List.tail_cons] using safe) hk
        · exact .outside _ (name_reason _)
      · exact .outside _ (by decide +kernel)
    · intro p ss k safe hk
      cases ss with
      | nil => rw [withSteps]; exact hk _
      | cons s rest =>
        have tail : stepsKeepStore n rest = true := by
          have ok := safe
          rw [stepsKeepStore.eq_def] at ok
          exact (Bool.and_eq_true_iff.mp ok).1
        rw [withSteps]
        split
        · split
          · exact steps _ _ _ tail hk
          · exact .outside _ (by decide +kernel)
        · split
          · exact steps _ _ _ tail hk
          · exact .outside _ (by decide +kernel)
        · rename_i t kids
          refine .read _ _ fun held => ?_
          cases held with
          | owned => exact .outside _ (by decide +kernel)
          | ref q ks => exact steps ⟨q, ks⟩ rest k tail hk
          | range base elems =>
            cases rest with
            | nil => exact .outside _ (by decide +kernel)
            | cons s' more =>
              have next : (if hasNode s'.kids "range_tail" then rangeKeepsStore n s' more
                  else elementKeepsStore n (s' :: more)) = true := by
                have ok := safe
                rw [stepsKeepStore.eq_def] at ok
                simpa only [kids] using (Bool.and_eq_true_iff.mp ok).2
              dsimp only
              split
              · rename_i ranged
                exact range _ _ _ _ ((ite_eq_left ranged).symm.trans next) hk
              · rename_i ranged
                exact element _ _ _ ((ite_eq_right ranged).symm.trans next) hk
        · have next := by
            have ok := safe
            rw [stepsKeepStore.eq_def] at ok
            exact (Bool.and_eq_true_iff.mp ok).2
          split
          · refine range _ _ _ _ ?_ hk
            have offset := next
            split at offset <;> grind
          have offset := next
          split
          · refine atom _ _ ?_ fun i => ?_
            · split at offset <;> grind
            · split
              · simp only [withSlot]
                repeat' first
                  | exact steps _ _ _ tail hk
                  | (apply OnlyReads.read; intro)
                  | exact .outside _ (by decide +kernel)
                  | split
              · exact .outside _ (by decide +kernel)
          · refine atom _ _ ?_ fun i => ?_
            · split at offset <;> grind
            · split
              · exact reads_keyBytes fun _ => steps _ _ _ tail hk
              · exact .outside _ (by decide +kernel)
          · exact .outside _ (by decide +kernel)
        · exact .outside _ (by decide +kernel)
    · intro r k safe hk
      have parts : placeKeepsStore n (r.holder.getD r.base) = true ∧
          atomKeepsStore n r.lo = true ∧ atomKeepsStore n r.hi = true := by
        simpa only [runKeepsStore, Bool.and_eq_true] using safe
      rw [withRunOf]
      exact place _ _ parts.1 fun _ => reads_runBase fun _ =>
        atom r.lo _ parts.2.1 fun _ => atom r.hi _ parts.2.2 fun _ => reads_run hk
    · intro h s ss k safe hk
      rw [withRangeStep]
      split
      · rename_i a b ends
        have parts : atomKeepsStore n a = true ∧ atomKeepsStore n b = true ∧
            elementKeepsStore n ss = true := by
          simpa only [rangeKeepsStore, ends, Bool.and_eq_true] using safe
        exact atom a _ parts.1 fun _ => atom b _ parts.2.1 fun _ => reads_run fun formed =>
          element formed ss k parts.2.2 hk
      · exact .outside _ (by decide +kernel)
    · intro h ss k safe hk
      cases ss with
      | nil => rw [withElement]; exact .outside _ (by decide +kernel)
      | cons s rest =>
        rw [withElement]
        split
        · rename_i tok a ts kids
          split
          · exact .outside _ (by decide +kernel)
          split
          · exact .outside _ (by decide +kernel)
          have offsets : atomKeepsStore n a = true ∧ stepsKeepStore n rest = true := by
            simpa only [elementKeepsStore, kids, Bool.and_eq_true] using safe
          refine atom a _ offsets.1 fun i => ?_
          split
          · split
            · exact steps _ _ _ offsets.2 hk
            · exact .outside _ (by decide +kernel)
          · exact .outside _ (by decide +kernel)
        · exact .outside _ (by decide +kernel)

private theorem reads_atoms {ns : List Tree} {k : List Held → Row P} (keeps : ∀ a ∈ ns, atomKeepsStore fuel a = true)
    (hk : ∀ hs, OnlyReads (k hs)) : OnlyReads (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk []
  | cons n ns ih =>
    rw [withAtoms]
    exact (reads_operands prm src act scope fuel).1 n _ (keeps n List.mem_cons_self) fun v =>
      ih (fun a ha => keeps a (List.mem_cons_of_mem _ ha)) fun vs => hk (v :: vs)

private theorem reads_result {r : Except String Owned} {k : Held → Row P}
    (hr : ∀ why, r = .error why → why ∉ guardStops) (hk : ∀ h, OnlyReads (k h)) : OnlyReads (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why (hr why rfl)

private theorem callee_reason (texts : ReaderTexts prm src) {call : Tree} {why : String}
    (h : resolveCall prm src call = .unresolved why) : why ∉ guardStops := by
  unfold resolveCall at h
  split at h
  · exact other (texts.callee _ _ h).2
  · cases h
    decide +kernel

/-- An expression none of whose operands consumes, and which is no call of the
exchange, is evaluated by reads alone. -/
theorem withExpr_onlyReads (texts : ReaderTexts prm src) {e : Tree} {k : Held → Row P}
    (keeps : ∀ a ∈ operandsOf e, atomKeepsStore fuel a = true)
    (ordinary : ∀ ck, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange)
    (hk : ∀ h, OnlyReads (k h)) : OnlyReads (withExpr prm src act scope fuel e k) := by
  have operated : ∀ row targs (hs : List Held),
      OnlyReads (match ownedAll hs with
        | some vs => fromResult (prm.operation row targs vs) k
        | none => .outside "an operation on a reference") := by
    intro row targs hs
    split
    · exact reads_result (fun _ eq => other (texts.operation _ _ _ _ eq).2) hk
    · exact .outside _ (by decide +kernel)
  simp only [withExpr]
  split
  · rename_i a op b kids
    refine reads_atoms (fun x hx => keeps x ?_) fun hs => operated _ _ hs
    simpa only [operandsOf, kids] using hx
  · rename_i ak kids
    refine (reads_operands prm src act scope fuel).1 _ _ (keeps _ ?_) hk
    simp only [operandsOf, kids, List.mem_singleton]
  · rename_i row rest kids
    refine reads_atoms (fun x hx => keeps x ?_) fun hs => operated _ _ hs
    simpa only [operandsOf, kids] using hx
  · rename_i ck kids
    have args : ∀ x ∈ (callArgs ck).map (·.2), atomKeepsStore fuel x = true := fun x hx => keeps x (by
      simpa only [operandsOf, kids] using hx)
    split
    · exact reads_atoms args fun hs => operated _ _ hs
    · refine reads_atoms args fun hs => ?_
      repeat' first
        | exact .outside _ (by decide +kernel)
        | exact hk _
        | split
    · rename_i callee
      exact absurd callee (ordinary ck kids)
    · exact .outside _ (by decide +kernel)
    · exact .outside _ (by decide +kernel)
    · exact .outside _ (instance_reason _)
    · rename_i callee
      exact .outside _ (callee_reason texts callee)
  · exact .outside _ (by decide +kernel)

/-- The test of a row that makes reads alone stops for no reason of a
guard's. -/
theorem rowTest_onlyReads {row : Row Bool} (h : OnlyReads row) : (rowTest row).OnlyReads := by
  induction h with
  | read p k _ ih => exact fun h => ih h
  | outside why no => exact no
  | goto b => exact True.intro

/-- So does the test of a statement whose guard only reads. -/
theorem atomicHeader_onlyReads (texts : ReaderTexts prm src) {pt : SourcePt} {pi : PosInfo} {readOnly : Bool}
    (keeps : ∀ g, atomicGuard? pi.stmt = some g → ∀ a ∈ operandsOf g, atomKeepsStore pi.fuel a = true)
    (ordinary : ∀ g, atomicGuard? pi.stmt = some g → ∀ ck, g.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) ≠ .exchange) (vs : List Held) :
    ((atomicHeader prm src pt act pi readOnly).test vs).OnlyReads := by
  simp only [atomicHeader]
  split
  · rename_i g guard
    refine rowTest_onlyReads (withExpr_onlyReads texts (keeps g guard) (ordinary g guard) fun h => ?_)
    repeat' first
      | exact .goto _
      | exact .outside _ (by decide +kernel)
      | split
  · exact True.intro

end Operands

/-! ## What acceptance gives -/

private theorem own_call {g : Tree} {ck : List Tree} (kids : g.kids = [.node "call" ck]) :
    Tree.node "call" ck ∈ g.own := by
  cases g with
  | leaf t => cases kids
  | node p ks =>
    obtain rfl : ks = [.node "call" ck] := kids
    unfold Tree.own
    obtain ⟨n, eq⟩ : ∃ n, ((Tree.node p [.node "call" ck]).tokens.length + 1) * 128 = n + 1 + 1 :=
      ⟨((Tree.node p [.node "call" ck]).tokens.length + 1) * 128 - 2, by omega⟩
    rw [eq]
    simp [ownNodes, Tree.prod]

/-- Every call in a silent guard passed the resolved write check. -/
theorem guardCallWrite_nil {prm : RowParams} {src : Source} {caller : String} {s g c : Tree}
    (h : guardWritesOf prm src caller s = []) (guard : atomicGuard? s = some g)
    (mem : c ∈ g.own.filter (·.prod == "call")) : guardCallWrite prm src caller c = none := by
  unfold guardWritesOf at h
  rw [guard] at h
  exact List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 c mem

/-- A guard that writes nothing has no operand that consumes and is no call of
the exchange. -/
theorem guardWritesOf_nil {prm : RowParams} {src : Source} {caller : String} {s g : Tree}
    (h : guardWritesOf prm src caller s = []) (guard : atomicGuard? s = some g) :
    (∀ a ∈ operandsOf g, atomKeepsStore (s.tokens.length * 4 + 8) a = true) ∧
      ∀ ck, g.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange := by
  unfold guardWritesOf at h
  rw [guard] at h
  obtain ⟨calls, moves⟩ := List.append_eq_nil_iff.mp h
  refine ⟨fun a ha => ?_, fun ck kids exchange => ?_⟩
  · have kept := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp moves) a ha
    simpa using kept
  · have mem : Tree.node "call" ck ∈ g.own.filter (·.prod == "call") :=
      List.mem_filter.mpr ⟨own_call kids, beq_self_eq_true "call"⟩
    have silent := List.filterMap_eq_nil_iff.mp calls _ mem
    have callee : prm.callee src (callPath (.node "call" ck)) = .exchange := by
      unfold resolveCall at exchange
      unfold callPath
      split at exchange
      · rename_i c found
        rw [found]
        exact exchange
      · cases exchange
    unfold guardCallWrite at silent
    rw [callee] at silent
    cases silent

/-- The judgment of SHARE-2 refuses a guard that writes. -/
private theorem accepted_guard {T : TypeTable} {a : AtomicStmt} (h : atomicRejection T a = none) :
    a.guardWrites = [] := by
  have share : atomicStatement T a = none := by
    unfold atomicRejection at h
    cases waits : atomicInWaitingFunction a with
    | none =>
      rw [waits] at h
      exact h
    | some r =>
      rw [waits] at h
      cases h
  cases writes : a.guardWrites with
  | nil => rfl
  | cons p ps =>
    exfalso
    simp only [atomicStatement, writes] at share
    repeat' split at share
    all_goals cases share

/-- Where chapter 12's judgments reject nothing of a source, they reject none
of its atomic statements. -/
theorem atomic_of_accepted {prm : RowParams} {src : Source} {ty : SourceTyping}
    (accepted : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {p : SPos} {s : Tree}
    (found : stmtAt f.body p = some s) {a : AtomicStmt} (view : atomicStmtAt prm src ty f p = some a) :
    atomicRejection ty.table a = none := by
  have mem : a ∈ atomicStmtsOf prm src ty :=
    List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨p, mem_bodyPositions found, view⟩⟩
  have silent : (atomicStmtsOf prm src ty).filterMap (atomicRejection ty.table) = [] := by
    unfold sourceRejections at accepted
    exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp accepted).1).2
  exact List.filterMap_eq_nil_iff.mp silent a mem

/-- The SHARE-2 check applies to each occurrence before any objects are
deduplicated. Relating this list to the body's writes is a reader obligation. -/
theorem readOnlyWrites_of_accepted {prm : RowParams} {src : Source} {ty : SourceTyping}
    (accepted : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {p : SPos} {s : Tree}
    (found : stmtAt f.body p = some s) {a : AtomicStmt} (view : atomicStmtAt prm src ty f p = some a)
    {h : NamedHandle} (mem : h ∈ a.handles) (ro : h.kind = .sharedRead) :
    h.readOnlyWrites = [] := by
  have ok := atomic_of_accepted accepted hf found view
  unfold atomicRejection at ok
  cases waits : atomicInWaitingFunction a with
  | some r => rw [waits] at ok; cases ok
  | none =>
    rw [waits] at ok
    change atomicStatement ty.table a = none at ok
    cases writes : a.handles.findSome? (fun t =>
        if t.kind == .sharedRead then t.readOnlyWrites.head? else none) with
    | some path =>
      simp only [atomicStatement, writes] at ok
      repeat' split at ok
      all_goals cases ok
    | none =>
      have empty := List.findSome?_eq_none_iff.mp writes h mem
      cases eq : h.readOnlyWrites <;> simp [ro, eq] at empty ⊢

/-- The SHARE-2 check applies to each occurrence before any objects are
deduplicated. Relating this list to the body's writes is a reader obligation. -/
theorem externalWrites_of_accepted {prm : RowParams} {src : Source} {ty : SourceTyping}
    (accepted : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {p : SPos} {s : Tree}
    (found : stmtAt f.body p = some s) {a : AtomicStmt} (view : atomicStmtAt prm src ty f p = some a)
    {h : NamedHandle} (mem : h ∈ a.handles) (ro : h.externalSettling = true) :
    h.readOnlyWrites = [] := by
  have ok := atomic_of_accepted accepted hf found view
  unfold atomicRejection at ok
  cases waits : atomicInWaitingFunction a with
  | some r => rw [waits] at ok; cases ok
  | none =>
    rw [waits] at ok
    change atomicStatement ty.table a = none at ok
    cases writes : a.handles.findSome? (fun t =>
        if t.externalSettling then t.readOnlyWrites.head? else none) with
    | some path =>
      simp only [atomicStatement, writes] at ok
      repeat' split at ok
      all_goals cases ok
    | none =>
      have empty := List.findSome?_eq_none_iff.mp writes h mem
      cases eq : h.readOnlyWrites <;> simp [ro, eq] at empty ⊢

/-- Where chapter 12's judgments reject nothing of a source, the guard of each
of its atomic statements writes nothing [SHARE-2, EXEC-3]. -/
theorem guard_of_accepted {prm : RowParams} {src : Source} {ty : SourceTyping}
    (accepted : sourceRejections prm src ty = []) {f : SourceFn} (hf : f ∈ src.fns) {p : SPos} {s : Tree}
    (found : stmtAt f.body p = some s) (kind : s.stmt.prod = "atomic_stmt") : guardWritesOf prm src f.name s.stmt = [] := by
  obtain ⟨a, view, writes⟩ : ∃ a, atomicStmtAt prm src ty f p = some a ∧
      a.guardWrites = guardWritesOf prm src f.name s.stmt := by
    have is : (s.stmt.prod != "atomic_stmt") = false := by simp [kind]
    unfold atomicStmtAt
    simp only [found, is, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  rw [← writes]
  exact accepted_guard (atomic_of_accepted accepted hf found view)

end SourceGuards

/-- Where chapter 12's judgments reject nothing of a source, the test of the
header at an atomic statement of it stops for no guard that writes, consumes
or claims [SHARE-2, EXEC-3]. -/
theorem atomicHeaderBy_onlyReads {prm : RowParams} {src : Source} {ty : SourceTyping}
    (accepted : sourceRejections prm src ty = []) (texts : ReaderTexts prm src) {pt : SourcePt} {act : ActId}
    (stands : ∃ f pi, src.fn? pt.fn = some f ∧ posInfo f pt.pos = some pi ∧ pi.stmt.prod = "atomic_stmt")
    (vs : List Held) : ((atomicHeaderBy posInfo prm src pt act).test vs).OnlyReads := by
  obtain ⟨f, pi, fn, info, kind⟩ := stands
  simp only [atomicHeaderBy, fn, info]
  split
  · have read := info
    unfold posInfo at read
    obtain ⟨s, found, same⟩ := Option.map_eq_some_iff.mp read
    have stmt : pi.stmt = s.stmt := by subst same; rfl
    have fuel : pi.fuel = s.stmt.tokens.length * 4 + 8 := by subst same; rfl
    have silent := SourceGuards.guard_of_accepted accepted (List.mem_of_find?_eq_some fn) found
      (by rw [← stmt]; exact kind)
    refine SourceGuards.atomicHeader_onlyReads texts (fun g guard => ?_) (fun g guard => ?_) vs
    · rw [fuel]
      exact (SourceGuards.guardWritesOf_nil silent (by rw [← stmt]; exact guard)).1
    · exact (SourceGuards.guardWritesOf_nil silent (by rw [← stmt]; exact guard)).2
  · exact True.intro

/-- The header of an atomic statement a control begins stops for no guard that
writes, consumes or claims. -/
def Control.GuardReads {P : Type} : Control P → Prop
  | .atomicBegin _ h _ => ∀ vs, (h.test vs).OnlyReads
  | _ => True

private theorem test_onlyReads (w : MemberAt) (own : ActId) : ∀ {t : Test}, t.OnlyReads → (w.test own t).OnlyReads
  | .read _ _, h => fun v => test_onlyReads w own (h v)
  | .result _, _ => True.intro
  | .outside _, h => h

/-- A member's guard reads what the source's does, in the activations its names
belong to. -/
theorem MemberAt.control_guardReads (w : MemberAt) (own : ActId) {ctl : Control SourcePt} (h : ctl.GuardReads) :
    (w.control own ctl).GuardReads := by
  cases ctl with
  | atomicBegin _ header _ => exact fun vs => test_onlyReads w own (h vs)
  | _ => exact True.intro

/-- Each row of an accepted source's code begins atomic statements whose
guards only read. -/
theorem SiteCode.rowAt_guardReads {c : SiteCode} {ty : SourceTyping}
    (accepted : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.GuardReads (Code.rowAt c pt act) := by
  have source : ∀ (prm : RowParams), ReaderTexts prm c.base.source →
      sourceRejections prm c.base.source ty = [] → ∀ q,
        RowFinishes Control.GuardReads (sourceRowOf prm c.base.source posInfo q act) := by
    intro prm texts accepted q
    refine (sourceRowWith_fromSource _ _ _ _ _ _).mono fun ctl h => ?_
    cases ctl
    case atomicBegin =>
      obtain ⟨eq, stands⟩ := h
      intro vs
      rw [congrArg Atomic.test eq]
      exact atomicHeaderBy_onlyReads accepted texts stands vs
    all_goals exact True.intro
  have plain : ∀ q, RowFinishes Control.GuardReads (c.plainRow q act) := fun q =>
    c.plainRow_finishes q act (source _ texts accepted q) (fun _ => True.intro) fun _ _ _ _ => True.intro
  have marked : ∀ q, RowFinishes Control.GuardReads (c.marking.plainRow q act) := fun q =>
    c.marking.plainRow_finishes q act (source _ (RowReasons.marking_texts texts) accepted q) (fun _ => True.intro)
      fun _ _ _ _ => True.intro
  refine c.rowAt_cases pt act (fun s site => ?_) (source _ texts accepted pt) (fun _ => plain pt) (.finish _ True.intro)
    (fun w => w.handBack_finishes act True.intro)
    (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
    fun w _ _ => w.row_finishes act (fun _ => w.control_guardReads act) (marked _)
  refine (RowReasons.siteRow_controls site act).mono fun ctl h => ?_
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩ <;> exact True.intro

end Kernel
