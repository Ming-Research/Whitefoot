module

public import Whitefoot.SourceSites
public import Whitefoot.OwnProofs.Store

/-!
# What the operands and bindings of a source's row finish with

A row evaluates operands, moves and copies values and writes bindings before
its last control. These lemmas carry a property of the controls through each of
those steps, for the proofs about whole rows (`SourceRowsProof.lean` and those
of the reference flow).
-/

@[expose] public section


namespace Kernel

variable {P P' : Type}

/-! ## Evaluating operands and writing bindings

These builders pass on any property of the controls their continuations
can finish with, for every result of a read or consumption. -/

namespace RowFinishes

variable {Q : Control P → Prop} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

theorem of_writeAll {writes : List (Place × Held)} {next : Row P} (h : RowFinishes Q next) :
    RowFinishes Q (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w _ ih =>
    obtain ⟨p, v⟩ := w
    exact .write p v _ ih

theorem of_fromResult {r : Except String Owned} {k : Held → Row P}
    (hk : ∀ h, RowFinishes Q (k h)) : RowFinishes Q (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why

end RowFinishes

/-- The operations an argument can perform before its continuation.
Related evaluations read or consume the same place and continue with
the same value, or fail for the same reason. The two rows may name points of
two kinds. -/
structure OperandRelation (R : Row P → Row P' → Prop) : Prop where
  outside : ∀ why, R (.outside why) (.outside why)
  read : ∀ p {k : Held → Row P} {l : Held → Row P'}, (∀ h, R (k h) (l h)) → R (.read p k) (.read p l)
  consume : ∀ p {k : Held → Row P} {l : Held → Row P'} (mark : Bool), (∀ h, R (k h) (l h)) →
    R (.consume p k mark) (.consume p l mark)

namespace OperandRelation

variable {R : Row P → Row P' → Prop}

theorem runBase (rel : OperandRelation R) (held : Bool) (p : KeyedPlace) (k : Held → Row P) (l : Held → Row P')
    (hk : ∀ h, R (k h) (l h)) : R (withRunBase held p k) (withRunBase held p l) := by
  cases held with
  | true => exact rel.read p.place hk
  | false => exact hk _

theorem run (rel : OperandRelation R) (sub? : Option Subscript) (base lo hi : Held) (k : Held → Row P)
    (l : Held → Row P') (hk : ∀ h, R (k h) (l h)) : R (withRun sub? base lo hi k) (withRun sub? base lo hi l) := by
  simp only [withRun]
  repeat' first
    | exact rel.outside _
    | exact hk _
    | (apply rel.read; intro)
    | split

theorem descriptor (rel : OperandRelation R) (d : DescriptorBorrow) (q : KeyedPlace) (i : Held)
    (k : Held → Row P) (l : Held → Row P') (hk : ∀ h, R (k h) (l h)) :
    R (withDescriptor d q i k) (withDescriptor d q i l) := by
  unfold withDescriptor
  repeat' first
    | exact rel.outside _
    | exact rel.run _ _ _ _ _ _ hk
    | (apply rel.read; intro)
    | split

theorem count (rel : OperandRelation R) (k : Held → Row P) (l : Held → Row P')
    (hk : ∀ h, R (k h) (l h)) (h : Held) : R (withCount k h) (withCount l h) := by
  simp only [withCount]
  split <;> first | exact hk _ | exact rel.outside _

theorem pages (rel : OperandRelation R) (size : Nat) (k : Held → Row P) (l : Held → Row P')
    (hk : ∀ h, R (k h) (l h)) (h : Held) : R (withPageCount size k h) (withPageCount size l h) := by
  simp only [withPageCount]
  split <;> first | exact hk _ | exact rel.outside _

theorem entriesLength (rel : OperandRelation R) (k : Place → List Place → Row P) (l : Place → List Place → Row P')
    (hk : ∀ q ks, R (k q ks) (l q ks)) (h : Held) : R (withEntriesLength k h) (withEntriesLength l h) := by
  simp only [withEntriesLength]
  split <;> first | exact hk _ _ | exact rel.outside _

theorem keyBytes (rel : OperandRelation R) (ps : List Place) (k : Prelude.MapKey → Row P)
    (l : Prelude.MapKey → Row P') (hk : ∀ key, R (k key) (l key)) :
    R (Row.readKeyBytes ps k) (Row.readKeyBytes ps l) := by
  induction ps generalizing k l with
  | nil => exact hk []
  | cons p ps ih =>
    refine rel.read p fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih _ _ fun key => hk (b :: key)
      | none => exact rel.outside _
    | ref | range => exact rel.outside _

theorem mapEntries (rel : OperandRelation R) (p q : KeyedPlace) (k : Held → Row P) (l : Held → Row P')
    (hk : ∀ h, R (k h) (l h)) :
    R (Row.mapEntries p.borrowed q.borrowed k) (Row.mapEntries p.borrowed q.borrowed l) := by
  refine rel.read q.place fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact rel.outside _
  | ref | range => exact rel.outside _

/-- An atom may use a place or a run, and a step of the place may use an
atom. Each call decreases the same fuel. -/
theorem operands (rel : OperandRelation R) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) :
    (∀ n (k : Held → Row P) (l : Held → Row P'), (∀ h, R (k h) (l h)) →
      R (withAtom prm src act scope fuel n k) (withAtom prm src act scope fuel n l)) ∧
    (∀ n (k : KeyedPlace → Row P) (l : KeyedPlace → Row P'), (∀ q, R (k q) (l q)) →
      R (withPlace prm src act scope fuel n k) (withPlace prm src act scope fuel n l)) ∧
    (∀ p ss (k : KeyedPlace → Row P) (l : KeyedPlace → Row P'), (∀ q, R (k q) (l q)) →
      R (withSteps prm src act scope fuel p ss k) (withSteps prm src act scope fuel p ss l)) ∧
    (∀ r (k : Held → Row P) (l : Held → Row P'), (∀ h, R (k h) (l h)) →
      R (withRunOf prm src act scope fuel r k) (withRunOf prm src act scope fuel r l)) ∧
    (∀ h s ss (k : KeyedPlace → Row P) (l : KeyedPlace → Row P'), (∀ q, R (k q) (l q)) →
      R (withRangeStep prm src act scope fuel h s ss k) (withRangeStep prm src act scope fuel h s ss l)) ∧
    (∀ h ss (k : KeyedPlace → Row P) (l : KeyedPlace → Row P'), (∀ q, R (k q) (l q)) →
      R (withElement prm src act scope fuel h ss k) (withElement prm src act scope fuel h ss l)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact rel.outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k l hk
      rw [withAtom, withAtom]
      split
      · split <;> first | exact hk _ | exact rel.outside _
      · exact place _ _ _ fun q => rel.consume q.place false hk
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ _ fun q => place _ _ _ fun s => rel.mapEntries q s _ _ hk
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ _ fun q => rel.read _ (rel.entriesLength _ _ fun q ks => hk (.ref q ks))
              · exact rel.outside _
            · split
              · refine place _ _ _ fun q => ?_
                split
                · exact atom _ _ _ fun i => rel.descriptor _ q i _ _ hk
                · exact rel.descriptor _ q _ _ _ hk
              · exact place _ _ _ fun q => hk q.borrowed
        | some r => exact runOf _ _ _ hk
      · repeat' first
          | exact rel.outside _
          | exact place _ _ _ fun q => rel.read _ hk
          | exact place _ _ _ fun q => rel.read _ (rel.count _ _ hk)
          | exact place _ _ _ fun q => rel.read _ (rel.pages _ _ _ hk)
          | exact place _ _ _ fun q => rel.read _ (rel.entriesLength _ _ fun _ _ => rel.read _ hk)
          | exact place _ _ _ fun _ => hk _
          | exact runOf _ _ _ (rel.count _ _ hk)
          | exact atom _ _ _ (rel.count _ _ hk)
          | split
      · exact rel.outside _
    · intro n k l hk
      rw [withPlace, withPlace]
      split
      · split <;> first | exact steps _ _ _ _ hk | exact rel.outside _
      · exact rel.outside _
    · intro p ss k l hk
      cases ss with
      | nil => exact hk p
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact rel.outside _
          | exact steps _ _ _ _ hk
          | exact range _ _ _ _ _ hk
          | exact element _ _ _ _ hk
          | (apply rel.read; intro)
          | (apply rel.keyBytes; intro)
          | (apply atom; intro)
          | split
    · intro r k l hk
      rw [withRunOf, withRunOf]
      exact place _ _ _ fun q => rel.runBase _ _ _ _ fun base =>
        atom _ _ _ fun lo => atom _ _ _ fun hi => rel.run _ _ _ _ _ _ hk
    · intro h s ss k l hk
      rw [withRangeStep, withRangeStep]
      split
      · exact atom _ _ _ fun lo => atom _ _ _ fun hi =>
          rel.run _ _ _ _ _ _ fun run => element _ _ _ _ hk
      · exact rel.outside _
    · intro h ss k l hk
      cases ss with
      | nil => rw [withElement, withElement]; exact rel.outside _
      | cons s rest =>
        rw [withElement, withElement]
        repeat' first
          | exact rel.outside _
          | exact steps _ _ _ _ hk
          | (apply atom; intro)
          | split

theorem atoms (rel : OperandRelation R) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (ns : List Tree) (k : List Held → Row P) (l : List Held → Row P')
    (hk : ∀ hs, R (k hs) (l hs)) :
    R (withAtoms prm src act scope fuel ns k) (withAtoms prm src act scope fuel ns l) := by
  induction ns generalizing k l with
  | nil => exact hk []
  | cons n ns ih =>
    simp only [withAtoms]
    apply (rel.operands prm src act scope fuel).1
    intro h
    apply ih
    exact fun hs => hk (h :: hs)

theorem args (rel : OperandRelation R) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (as : List (String × Tree))
    (k : List (String × Held) → Row P) (l : List (String × Held) → Row P') (hk : ∀ hs, R (k hs) (l hs)) :
    R (withArgs prm src act scope fuel as k) (withArgs prm src act scope fuel as l) := by
  unfold withArgs
  apply rel.atoms
  exact fun _ => hk _

end OperandRelation

namespace RowFinishes

variable {Q : Control P → Prop} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

private theorem firstRow (Q : Control P → Prop) :
    OperandRelation (fun r (_ : Row P) => RowFinishes Q r) where
  outside := fun why => .outside why
  read := by
    intro p k l h
    exact .read p k h
  consume := by
    intro p k l mark h
    exact .consume p k h

theorem of_withAtom {n : Tree} {k : Held → Row P} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (withAtom prm src act scope fuel n k) :=
  ((firstRow Q).operands prm src act scope fuel).1 n k k hk

theorem of_withPlace {n : Tree} {k : KeyedPlace → Row P} (hk : ∀ q, RowFinishes Q (k q)) :
    RowFinishes Q (withPlace prm src act scope fuel n k) :=
  ((firstRow Q).operands prm src act scope fuel).2.1 n k k hk

theorem of_withHandles {ps : List Tree} {k : List ObjId → Row P} (hk : ∀ os, RowFinishes Q (k os)) :
    RowFinishes Q (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine of_withPlace fun q => .read _ _ fun h => ?_
    split
    · exact ih fun os => hk (_ :: os)
    · exact .outside _

theorem of_withSteps {p : KeyedPlace} {ss : List Tree} {k : KeyedPlace → Row P} (hk : ∀ q, RowFinishes Q (k q)) :
    RowFinishes Q (withSteps prm src act scope fuel p ss k) :=
  ((firstRow Q).operands prm src act scope fuel).2.2.1 p ss k k hk

theorem of_withAtoms {ns : List Tree} {k : List Held → Row P} (hk : ∀ hs, RowFinishes Q (k hs)) :
    RowFinishes Q (withAtoms prm src act scope fuel ns k) :=
  (firstRow Q).atoms prm src act scope fuel ns k k hk

theorem of_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row P}
    (hk : ∀ hs, RowFinishes Q (k hs)) : RowFinishes Q (withArgs prm src act scope fuel args k) :=
  (firstRow Q).args prm src act scope fuel args k k hk

theorem of_withExpr {e : Tree} {k : Held → Row P} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact hk _
    | exact of_withAtom hk
    | exact of_fromResult hk
    | exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (hk _))
    | (apply of_withAtoms; intro)
    | split

theorem of_withExprs {es : List Tree} {k : List Held → Row P} (hk : ∀ hs, RowFinishes Q (k hs)) :
    RowFinishes Q (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil => exact hk []
  | cons e es ih =>
    rw [withExprs]
    apply of_withExpr
    intro
    apply ih
    exact fun _ => hk _

/-- The forwarding construct's dispatch (`propagateCont`, [ERR-3]) passes on
what its two continuations finish with. -/
theorem of_propagateCont {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (hok : ∀ x, RowFinishes Q (onOk x)) (herr : ∀ h, RowFinishes Q (onErr h))
    (h : Held) : RowFinishes Q (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split <;> first | exact hok _ | exact herr _ | exact .outside _
  | ref _ => exact .outside _
  | range _ _ => exact .outside _

theorem of_withPassed {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (hk : ∀ args, RowFinishes Q (k args)) : RowFinishes Q (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _
  · exact .outside _

theorem of_tailRow {mk : SourcePt → List Passed → P} {info : PosLookup} {pt : SourcePt} {f : SourceFn}
    {as : List Tree}
    (tail : ∀ args gone, Q (.tail (mk (entryWith f).1 (entryWith f).2) args (prm.release pt act gone))) :
    RowFinishes Q (tailRow mk prm src info pt act scope fuel f as) :=
  of_withAtoms fun _ => of_withPassed fun _ => .finish _ (tail _ _)

theorem of_enterTarget {mk : SourcePt → List Passed → P} {t : CallTarget} {hs : List Held} {dest : Place}
    {resume : Option P} (call : ∀ e args dests r, Q (.call e args dests r))
    (host : ∀ fn vs waits d ws r, Q (.host fn vs waits d ws r)) (ends : ∀ fn vs st d, Q (.endExecution fn vs st d)) :
    RowFinishes Q (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine of_withPassed fun args => ?_
  repeat' first
    | exact .outside _
    | exact .finish _ (call _ _ _ _)
    | exact .finish _ (host _ _ _ _ _ _)
    | exact .finish _ (ends _ _ _ _)
    | dsimp only
    | split

theorem of_targetUpdateRow {mk : SourcePt → List Passed → P} {u : TargetUpdate} {resume : Option P}
    (call : ∀ e args dests r, Q (.call e args dests r))
    (host : ∀ fn vs waits d ws r, Q (.host fn vs waits d ws r)) (ends : ∀ fn vs st d, Q (.endExecution fn vs st d)) :
    RowFinishes Q (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => of_withAtoms fun _ => of_enterTarget call host ends
  · exact .read _ _ fun _ => of_withAtoms fun _ => of_enterTarget call host ends

theorem of_targetRow {mk : SourcePt → List Passed → P} {t : CallTarget} {as : List Tree} {dest : Place}
    {resume : Option P} (call : ∀ e args dests r, Q (.call e args dests r))
    (host : ∀ fn vs waits d ws r, Q (.host fn vs waits d ws r)) (ends : ∀ fn vs st d, Q (.endExecution fn vs st d)) :
    RowFinishes Q (targetRow mk prm src act scope fuel t as dest resume) :=
  of_withAtoms fun _ => of_enterTarget call host ends

theorem of_startTargetRow {mk : SourcePt → List Passed → P} {t : CallTarget} {as : List Tree} {dest : Option Place}
    {resume : Option P}
    (start : ∀ e args vs r, ownedAll (args.map (·.2)) = some vs →
      Q (.start (mk e []) args dest r (if dest.isNone then some t.release else none))) :
    RowFinishes Q (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine of_withAtoms fun hs => of_withPassed fun args => ?_
  try dsimp only
  split
  · exact .outside _
  · rename_i vs owned
    split
    · exact .finish _ (start _ _ vs _ owned)
    · exact .outside _
    · exact .outside _

theorem of_ite {c : Prop} [Decidable c] {a b : Row P} (yes : c → RowFinishes Q a) (no : ¬c → RowFinishes Q b) :
    RowFinishes Q (if c then a else b) := by
  split
  · exact yes (by assumption)
  · exact no (by assumption)

theorem of_takeOne {p : Place} {copy : Option Bool} {k : Held → Row P} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume _ _ hk
    | true => exact .read _ _ hk

theorem of_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row P} (hk : ∀ hs, RowFinishes Q (k hs)) :
    RowFinishes Q (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons e ps ih =>
    exact of_takeOne fun _ => ih fun _ => hk _

theorem of_edge {mk : SourcePt → List Passed → P} {info : PosLookup} {f : SourceFn}
    {pos : SPos} {ph : Nat} {established : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {own : List String}
    (go : ∀ n, Q (.goto n))
    (leave : ∀ ends rel n, (∀ e ∈ rel, e ∈ first ∨ ∃ pt gone, e ∈ prm.release pt act gone) →
      Q (.scopeExit ends rel n)) :
    RowFinishes Q (edge mk prm info f act pos ph established target first own) := by
  unfold edge
  repeat' first
    | exact .outside _
    | exact .finish _ (go _)
    | exact .finish _ (leave _ _ _ fun e he => (List.mem_append.mp he).imp id fun h => ⟨_, _, h⟩)
    | dsimp only
    | split

end RowFinishes

end Kernel
