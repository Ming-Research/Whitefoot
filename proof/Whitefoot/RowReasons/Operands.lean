module

public import Whitefoot.RowReasons.Defs

/-!
# The reasons the evaluation of operands gives

`ends_withAtom`, `ends_withPlace` and the lemmas beside them: each reason the
evaluation of a statement's operands gives is one a row may give (`RowFine`).
-/

@[expose] public section


namespace Kernel

private theorem fine_name (x : String) : RowFine s!"the name {x} is not in scope" :=
  .of_other (other_of_around (b := "the name ") (a := " is not in scope") (by decide +kernel) (by decide +kernel)
    (matches_around _ x _))

private theorem fine_instance (x : String) : RowFine s!"no instance of {x} at a call position here" :=
  .of_other (other_of_around (b := "no instance of ") (a := " at a call position here") (by decide +kernel)
    (by decide +kernel) (matches_around _ x _))

/-! ## Evaluating operands -/

variable {P : Type}

namespace RowReasons

section Operands

variable {K : Control P → Prop} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

theorem ends_writeAll {writes : List (Place × Held)} {next : Row P} (h : RowEnds K RowFine next) :
    RowEnds K RowFine (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w _ ih =>
    obtain ⟨p, v⟩ := w
    exact .write p v _ ih

theorem ends_fromResult {r : Except String Owned} {k : Held → Row P} (hr : ∀ why, r = .error why → RowFine why)
    (hk : ∀ h, RowEnds K RowFine (k h)) : RowEnds K RowFine (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why (hr why rfl)

private theorem literal_fine {t : Tok} {why : String} (h : literalValue t = .error why) : RowFine why := by
  unfold literalValue at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

private theorem ends_runBase {held : Bool} {p : KeyedPlace} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (withRunBase held p k) := by
  cases held with
  | true => exact .read p.place k hk
  | false => exact hk _

private theorem ends_run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hk : ∀ h, RowEnds K RowFine (k h)) : RowEnds K RowFine (withRun sub? base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | (apply RowEnds.read; intro)
    | split

private theorem ends_count {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) (h : Held) :
    RowEnds K RowFine (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem ends_pages {size : Nat} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) (h : Held) :
    RowEnds K RowFine (withPageCount size k h) := by
  simp only [withPageCount]
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem ends_entries {k : Place → List Place → Row P} (hk : ∀ q ks, RowEnds K RowFine (k q ks)) (h : Held) :
    RowEnds K RowFine (withEntriesLength k h) := by
  simp only [withEntriesLength]
  split
  · exact hk _ _
  · exact .outside _ (by decide +kernel)

private theorem ends_keyBytes {ps : List Place} {k : Prelude.MapKey → Row P} (hk : ∀ key, RowEnds K RowFine (k key)) :
    RowEnds K RowFine (Row.readKeyBytes ps k) := by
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

private theorem ends_mapEntries {p q : KeyedPlace} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (Row.mapEntries p.borrowed q.borrowed k) := by
  refine .read _ _ fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside _ (by decide +kernel)
  | ref | range => exact .outside _ (by decide +kernel)

private theorem ends_operands (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h, RowEnds K RowFine (k h)) →
      RowEnds K RowFine (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withPlace prm src act scope fuel n k)) ∧
    (∀ p ss (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (∀ h, RowEnds K RowFine (k h)) →
      RowEnds K RowFine (withRunOf prm src act scope fuel r k)) ∧
    (∀ h s ss (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ h ss (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;>
      exact .outside _ (by decide +kernel)
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hk
      rw [withAtom]
      split
      · split
        · exact hk _
        · exact .outside _ (literal_fine (by assumption))
      · exact place _ _ fun q => .consume q.place k hk
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ fun q => place _ _ fun s => ends_mapEntries hk
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ fun _ => .read _ _ (ends_entries fun q ks => hk (.ref q ks))
              · exact .outside _ (by decide +kernel)
            · split
              · refine place _ _ fun q => ?_
                split
                · refine atom _ _ fun _ => ?_
                  unfold withDescriptor
                  repeat' first
                    | exact .outside _ (by decide +kernel)
                    | exact ends_run hk
                    | refine RowEnds.read _ _ fun _ => ?_
                    | split
                · unfold withDescriptor
                  repeat' first
                    | exact .outside _ (by decide +kernel)
                    | exact ends_run hk
                    | refine RowEnds.read _ _ fun _ => ?_
                    | split
              · exact place _ _ fun q => hk q.borrowed
        | some r => exact runOf _ _ hk
      · repeat' first
          | exact .outside _ (by decide +kernel)
          | exact place _ _ fun q => .read _ _ hk
          | exact place _ _ fun q => .read _ _ (ends_count hk)
          | exact place _ _ fun q => .read _ _ (ends_pages hk)
          | exact place _ _ fun q => .read _ _ (ends_entries fun _ _ => .read _ _ hk)
          | exact place _ _ fun _ => hk _
          | exact runOf _ _ (ends_count hk)
          | exact atom _ _ (ends_count hk)
          | split
      · exact .outside _ (by decide +kernel)
    · intro n k hk
      rw [withPlace]
      split
      · split
        · exact steps _ _ _ hk
        · exact .outside _ (fine_name _)
      · exact .outside _ (by decide +kernel)
    · intro p ss k hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact .outside _ (by decide +kernel)
          | exact steps _ _ _ hk
          | exact range _ _ _ _ hk
          | exact element _ _ _ hk
          | (apply RowEnds.read; intro)
          | (apply ends_keyBytes; intro)
          | (apply atom; intro)
          | split
    · intro r k hk
      rw [withRunOf]
      exact place _ _ fun q => ends_runBase fun base => atom _ _ fun lo => atom _ _ fun hi => ends_run hk
    · intro h s ss k hk
      rw [withRangeStep]
      split
      · exact atom _ _ fun lo => atom _ _ fun hi => ends_run fun run => element _ _ _ hk
      · exact .outside _ (by decide +kernel)
    · intro h ss k hk
      cases ss with
      | nil =>
        rw [withElement]
        exact .outside _ (by decide +kernel)
      | cons s rest =>
        rw [withElement]
        repeat' first
          | exact .outside _ (by decide +kernel)
          | exact steps _ _ _ hk
          | (apply atom; intro)
          | split

theorem ends_withAtom {n : Tree} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (withAtom prm src act scope fuel n k) :=
  (ends_operands prm src act scope fuel).1 n k hk

theorem ends_withPlace {n : Tree} {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K RowFine (k q)) :
    RowEnds K RowFine (withPlace prm src act scope fuel n k) :=
  (ends_operands prm src act scope fuel).2.1 n k hk

theorem ends_withHandles {ps : List Tree} {k : List ObjId → Row P} (hk : ∀ os, RowEnds K RowFine (k os)) :
    RowEnds K RowFine (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine ends_withPlace fun q => .read _ _ fun h => ?_
    split
    · exact ih fun os => hk (_ :: os)
    · exact .outside _ (by decide +kernel)

theorem ends_withAtoms {ns : List Tree} {k : List Held → Row P} (hk : ∀ hs, RowEnds K RowFine (k hs)) :
    RowEnds K RowFine (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk []
  | cons n ns ih =>
    rw [withAtoms]
    exact ends_withAtom fun v => ih fun vs => hk (v :: vs)

theorem ends_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row P}
    (hk : ∀ hs, RowEnds K RowFine (k hs)) : RowEnds K RowFine (withArgs prm src act scope fuel args k) := by
  unfold withArgs
  exact ends_withAtoms fun _ => hk _

theorem resolveCall_fine (texts : ReaderTexts prm src) {call : Tree} {why : String}
    (h : resolveCall prm src call = .unresolved why) : RowFine why := by
  unfold resolveCall at h
  split at h
  · exact .of_other (texts.callee _ _ h)
  · cases h
    decide +kernel

theorem ends_withExpr (texts : ReaderTexts prm src) {e : Tree} {k : Held → Row P}
    (hk : ∀ h, RowEnds K RowFine (k h)) : RowEnds K RowFine (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | exact ends_withAtom hk
    | exact ends_fromResult (fun _ eq => .of_other (texts.operation _ _ _ _ eq)) hk
    | exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (hk _))
    | (apply ends_withAtoms; intro)
    | exact .outside _ (resolveCall_fine texts (by assumption))
    | exact .outside _ (fine_instance _)
    | split

theorem ends_withExprs (texts : ReaderTexts prm src) {es : List Tree} {k : List Held → Row P}
    (hk : ∀ hs, RowEnds K RowFine (k hs)) : RowEnds K RowFine (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil =>
    rw [withExprs]
    exact hk []
  | cons e es ih =>
    rw [withExprs]
    exact ends_withExpr texts fun h => ih fun hs => hk (h :: hs)

private theorem passArgs_fine : ∀ {ps : List (String × PassMode)} {hs : List Held} {why : String},
    passArgs ps hs = .error why → RowFine why
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by
    cases h
    decide +kernel
  | _ :: _, [], _, h => by
    cases h
    decide +kernel
  | (x, mode) :: ps, v :: hs, why, h => by
    rw [passArgs] at h
    split at h
    · rename_i rest
      cases h
      exact passArgs_fine rest
    · split at h
      all_goals first
        | (cases h; done)
        | (cases h; decide +kernel)

theorem ends_withPassed {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (hk : ∀ args, RowEnds K RowFine (k args)) : RowEnds K RowFine (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _
  · exact .outside _ (passArgs_fine (by assumption))

theorem ends_takeUpdated {place : Tree} {moves : Bool} {enter : Place → Held → Row P}
    (hk : ∀ q h, RowEnds K RowFine (enter q h)) :
    RowEnds K RowFine (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine ends_withPlace fun q => ?_
  split
  · exact .consume _ _ (hk q.place)
  · exact .read _ _ (hk q.place)

theorem ends_takeOne {p : Place} {copy : Option Bool} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _ (by decide +kernel)
  | some copy =>
    cases copy with
    | false => exact .consume _ _ hk
    | true => exact .read _ _ hk

theorem ends_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row P}
    (hk : ∀ hs, RowEnds K RowFine (k hs)) : RowEnds K RowFine (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons e ps ih => exact ends_takeOne fun _ => ih fun _ => hk _

theorem ends_ite {c : Prop} [Decidable c] {a b : Row P} (yes : RowEnds K RowFine a) (no : RowEnds K RowFine b) :
    RowEnds K RowFine (if c then a else b) := by
  split
  · exact yes
  · exact no

theorem ends_propagateCont {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ho : ∀ v why, outcome v = .error why → RowFine why)
    (hok : ∀ x, RowEnds K RowFine (onOk x)) (herr : ∀ h, RowEnds K RowFine (onErr h)) (h : Held) :
    RowEnds K RowFine (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split
    · exact hok _
    · exact herr _
    · exact .outside _ (ho _ _ (by assumption))
  | ref _ => exact .outside _ (by decide +kernel)
  | range _ _ => exact .outside _ (by decide +kernel)

/-! ## An atomic statement's header -/

theorem rowTest_fine {K : Control Bool → Prop} {row : Row Bool} (h : RowEnds K RowFine row) : (rowTest row).Fine := by
  have refused : RowFine "a guard that writes, consumes or claims" ∨
      "a guard that writes, consumes or claims" ∈ guardStops := .inr (by decide +kernel)
  induction h with
  | read p k _ ih => exact fun h => ih h
  | consume p k _ _ => exact refused
  | write p v n _ _ => exact refused
  | claim p u k _ _ => exact refused
  | outside why fine => exact .inl fine
  | finish c _ => cases c <;> first | exact True.intro | exact refused

theorem atomicHeader_settled (texts : ReaderTexts prm src) {pt : SourcePt} {pi : PosInfo}
    {readOnly : Bool} {beside : List ObjId} :
    ({ atomicHeader prm src pt act pi readOnly with beside } : Atomic).Settled := by
  refine ⟨rfl, fun _ => ?_⟩
  simp only [atomicHeader]
  split
  · refine rowTest_fine (K := fun _ => True) (ends_withExpr texts fun h => ?_)
    repeat' first
      | exact .finish _ True.intro
      | exact .outside _ (by decide +kernel)
      | split
  · exact True.intro

end Operands

end RowReasons

end Kernel
