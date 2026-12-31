module

public import Whitefoot.StatementCover

/-! # An operand's row apart from the row that uses its value

The row of a statement evaluates its operands and goes on from their values. An
operand's own row goes to its value (`back`), and `graft` puts what goes on from it
in place of that: the statement's row is the operand's
with the rest grafted on (`withAtom_graft`), and it runs as the two do one after
the other (`execRow_graft`). The rewriting of a member's names passes through
(`row_graft`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L2's rows for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

@[expose] public section


namespace Kernel
namespace Operand

variable {Q : Type}

/-- An operand's row with `k` in place of going to its value. Any other end stops
the row, for the reason a member's row gives a tail transfer
(`MemberAt.whyTail`), so that `row_graft` holds of every row. -/
def graft (k : Held → Row Q) : Row Held → Row Q
  | .read p g => .read p fun h => graft k (g h)
  | .consume p g mark => .consume p (fun h => graft k (g h)) mark
  | .write p v n => .write p v (graft k n)
  | .claim p u g => .claim p u fun h => graft k (g h)
  | .outside why => .outside why
  | .finish c =>
    match c with
    | .goto h => k h
    | _ => .outside MemberAt.whyTail

/-- The end of an operand's own row: it goes to the value. -/
def back (h : Held) : Row Held := .finish (.goto h)

/-! ## Running the two parts -/

theorem execRow_graft {r : StrandReach} {k : Held → Row Q} {R : Row Held} {s t : Store} {acc mid : List RowEvent}
    {h : Held} (first : execRow r R s acc = .ok t mid (.goto h)) :
    execRow r (graft k R) s acc = execRow r (k h) t mid := by
  induction R generalizing s acc with
  | read p g ih =>
    simp only [execRow] at first
    split at first <;> try contradiction
    rename_i d g'
    simp only [graft, execRow, d, g']
    exact ih _ first
  | consume p g mark ih =>
    simp only [execRow] at first
    split at first <;> try contradiction
    rename_i d g' w
    simp only [graft, execRow, d, g', w]
    exact ih _ first
  | write p v n ih =>
    simp only [execRow] at first
    split at first <;> try contradiction
    rename_i d w
    simp only [graft, execRow, d, w]
    exact ih first
  | claim p u g ih =>
    simp only [execRow] at first
    split at first <;> try contradiction
    rename_i d g'
    split at first
    · rename_i same
      simp only [graft, execRow, d, g', same]
      exact ih _ first
    · rename_i new
      split at first <;> try contradiction
      rename_i w
      simp only [graft, execRow, d, g', new, w]
      exact ih _ first
  | outside why => cases first
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at first
    obtain ⟨rfl, rfl, rfl⟩ := first
    rfl

/-- A grafted row that ends ran the operand's to a value, then the rest. -/
theorem of_execRow_graft {r : StrandReach} {k : Held → Row Q} {R : Row Held} {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control Q} (all : execRow r (graft k R) s acc = .ok s' evs ctl) :
    ∃ t mid h, execRow r R s acc = .ok t mid (.goto h) ∧ execRow r (k h) t mid = .ok s' evs ctl := by
  induction R generalizing s acc with
  | read p g ih =>
    simp only [graft, execRow] at all
    split at all <;> try contradiction
    rename_i d g'
    simp only [execRow, d, g']
    exact ih _ all
  | consume p g mark ih =>
    simp only [graft, execRow] at all
    split at all <;> try contradiction
    rename_i d g' w
    simp only [execRow, d, g', w]
    exact ih _ all
  | write p v n ih =>
    simp only [graft, execRow] at all
    split at all <;> try contradiction
    rename_i d w
    simp only [execRow, d, w]
    exact ih all
  | claim p u g ih =>
    simp only [graft, execRow] at all
    split at all <;> try contradiction
    rename_i d g'
    split at all
    · rename_i same
      simp only [execRow, d, g', same]
      exact ih _ all
    · rename_i new
      split at all <;> try contradiction
      rename_i w
      simp only [execRow, d, g', new, w]
      exact ih _ all
  | outside why => simp [graft, execRow] at all
  | finish c =>
    cases c with
    | goto h => exact ⟨s, acc, h, rfl, all⟩
    | _ => simp [graft, execRow] at all

/-! ## A member's names -/

theorem row_graft (w : MemberAt) (own : ActId) (k : Held → Row SourcePt) (R : Row Held) :
    w.row own (graft k R) = graft (fun h => w.row own (k h)) (w.operand own R) := by
  induction R with
  | read p g ih => simp only [graft, MemberAt.row, MemberAt.operand, ih]
  | consume p g mark ih => simp only [graft, MemberAt.row, MemberAt.operand, ih]
  | write p v n ih => simp only [graft, MemberAt.row, MemberAt.operand, ih]
  | claim p u g ih => simp only [graft, MemberAt.row, MemberAt.operand, ih]
  | outside why => rfl
  | finish c =>
    cases c <;> rfl

/-! ## The operand of a statement -/

section Operands

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}

theorem graft_runBase (k : Held → Row Q) (held : Bool) (p : KeyedPlace) (g : Held → Row Held) :
    graft k (withRunBase held p g) = withRunBase held p fun h => graft k (g h) := by
  cases held <;> rfl

theorem graft_count (k : Held → Row Q) (g : Held → Row Held) (h : Held) :
    graft k (withCount g h) = withCount (fun h => graft k (g h)) h := by
  unfold withCount
  split <;> rfl

theorem graft_pages (k : Held → Row Q) (size : Nat) (g : Held → Row Held) (h : Held) :
    graft k (withPageCount size g h) = withPageCount size (fun h => graft k (g h)) h := by
  unfold withPageCount
  split <;> rfl

theorem graft_entries (k : Held → Row Q) (g : Place → List Place → Row Held) (h : Held) :
    graft k (withEntriesLength g h) = withEntriesLength (fun p ks => graft k (g p ks)) h := by
  unfold withEntriesLength
  split <;> rfl

theorem graft_keyBytes (k : Held → Row Q) (ps : List Place) (g : Prelude.MapKey → Row Held) :
    graft k (Row.readKeyBytes ps g) = Row.readKeyBytes ps fun key => graft k (g key) := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [Row.readKeyBytes, graft]
    congr 1
    funext h
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih _
      | none => rfl
    | ref | range => rfl

theorem graft_mapEntries (k : Held → Row Q) (p q : KeyedPlace) (g : Held → Row Held) :
    graft k (Row.mapEntries p.borrowed q.borrowed g) =
      Row.mapEntries p.borrowed q.borrowed fun h => graft k (g h) := by
  simp only [KeyedPlace.borrowed, Row.mapEntries, Row.readKeySet, graft]
  congr 1
  funext h
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v <;> rfl
  | ref | range => rfl

theorem graft_slot (k : Held → Row Q) (sub : Subscript) (p : Place) (i : Nat) (g : Place → Row Held) :
    graft k (withSlot sub p i g) = withSlot sub p i fun q => graft k (g q) := by
  unfold withSlot
  dsimp only
  split
  · simp only [graft]
    congr 1
    funext h
    split
    · simp only [graft]
      congr 1
      funext c
      split <;> rfl
    · rfl
  · rfl

theorem graft_run (k : Held → Row Q) (sub? : Option Subscript) (base lo hi : Held) (g : Held → Row Held) :
    graft k (withRun sub? base lo hi g) = withRun sub? base lo hi fun h => graft k (g h) := by
  unfold withRun
  split
  · split
    · rfl
    · split
      · split <;> rfl
      · split
        · dsimp only
          split
          · simp only [graft]
            congr 1
            funext h
            split
            · simp only [graft]
              congr 1
              funext c
              split <;> rfl
            · rfl
          · rfl
        · rfl
      · rfl
  · rfl

/-- The walks over atoms, places, steps and runs go on alike from any rest. -/
private theorem graft_operands (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (k : Held → Row Q) (fuel : Nat) :
    (∀ n (g : Held → Row Held), graft k (withAtom prm src act scope fuel n g) =
      withAtom prm src act scope fuel n fun h => graft k (g h)) ∧
    (∀ n (g : KeyedPlace → Row Held), graft k (withPlace prm src act scope fuel n g) =
      withPlace prm src act scope fuel n fun q => graft k (g q)) ∧
    (∀ p ss (g : KeyedPlace → Row Held), graft k (withSteps prm src act scope fuel p ss g) =
      withSteps prm src act scope fuel p ss fun q => graft k (g q)) ∧
    (∀ r (g : Held → Row Held), graft k (withRunOf prm src act scope fuel r g) =
      withRunOf prm src act scope fuel r fun h => graft k (g h)) ∧
    (∀ h s ss (g : KeyedPlace → Row Held), graft k (withRangeStep prm src act scope fuel h s ss g) =
      withRangeStep prm src act scope fuel h s ss fun q => graft k (g q)) ∧
    (∀ h ss (g : KeyedPlace → Row Held), graft k (withElement prm src act scope fuel h ss g) =
      withElement prm src act scope fuel h ss fun q => graft k (g q)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement, graft]
  | succ n ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a g
      rw [withAtom, withAtom]
      split
      · split <;> rfl
      · exact place _ _
      · split
        · exact runOf _ _
        · split
          · refine (place _ _).trans (congrArg _ (funext fun q => ?_))
            refine (place _ _).trans (congrArg _ (funext fun s => ?_))
            exact graft_mapEntries k q s g
          · split
            · split
              · refine (place _ _).trans (congrArg _ (funext fun q => ?_))
                simp only [graft, graft_entries]
              · rfl
            · split
              · refine (place _ _).trans (congrArg _ (funext fun q => ?_))
                split
                · refine (atom _ _).trans (congrArg _ (funext fun i => ?_))
                  unfold withDescriptor
                  split <;> simp only [graft]
                  congr 1
                  funext v
                  split <;> first | rfl | exact graft_run k _ _ _ _ g
                · unfold withDescriptor
                  split <;> simp only [graft]
                  congr 1
                  funext v
                  split <;> first | rfl | exact graft_run k _ _ _ _ g
              · exact place _ _
      · split
        · exact place _ _
        · exact place _ _
        · split
          · refine (place _ _).trans (congrArg _ (funext fun q => ?_))
            simp only [graft, graft_pages]
          · rfl
        · split
          · refine (runOf _ _).trans (congrArg _ (funext fun h => ?_))
            exact graft_count k g h
          · split
            · refine (place _ _).trans (congrArg _ (funext fun q => ?_))
              simp only [graft, graft_count]
            · split
              · refine (atom _ _).trans (congrArg _ (funext fun h => ?_))
                exact graft_count k g h
              · rfl
        · split
          · refine (place _ _).trans (congrArg _ (funext fun q => ?_))
            simp only [graft, graft_entries]
          · rfl
        · exact place _ _
      · rfl
    · intro p g
      rw [withPlace, withPlace]
      split
      · split
        · exact steps _ _ _
        · rfl
      · rfl
    · intro p ss g
      cases ss with
      | nil => rw [withSteps, withSteps]
      | cons s rest =>
        rw [withSteps, withSteps]
        split
        · split
          · exact steps _ _ _
          · rfl
        · split
          · exact steps _ _ _
          · rfl
        · simp only [graft]
          congr 1
          funext h
          cases h with
          | owned => rfl
          | ref q ks =>
            dsimp only
            split
            · exact steps _ _ _
            · rfl
          | range base elems keys =>
            cases rest with
            | nil => rfl
            | cons s' more =>
              dsimp only
              split
              · exact range _ _ _ _
              · exact element _ _ _
        · split
          · exact range _ _ _ _
          · split
            · refine (atom _ _).trans (congrArg _ (funext fun h => ?_))
              split
              · split
                · refine (graft_slot k _ _ _ _).trans (congrArg _ (funext fun q => ?_))
                  exact steps _ _ _
                · rfl
              · rfl
            · refine (atom _ _).trans (congrArg _ (funext fun h => ?_))
              split
              · refine (graft_keyBytes k _ _).trans (congrArg _ (funext fun key => ?_))
                exact steps _ _ _
              · rfl
            · rfl
        · rfl
    · intro r g
      rw [withRunOf, withRunOf]
      refine (place _ _).trans (congrArg _ (funext fun q => ?_))
      refine (graft_runBase k _ _ _).trans (congrArg _ (funext fun base => ?_))
      refine (atom _ _).trans (congrArg _ (funext fun lo => ?_))
      refine (atom _ _).trans (congrArg _ (funext fun hi => ?_))
      exact graft_run k _ _ _ _ g
    · intro h s ss g
      rw [withRangeStep, withRangeStep]
      split
      · refine (atom _ _).trans (congrArg _ (funext fun lo => ?_))
        refine (atom _ _).trans (congrArg _ (funext fun hi => ?_))
        refine (graft_run k _ _ _ _ _).trans (congrArg _ (funext fun run => ?_))
        exact element _ _ _
      · rfl
    · intro h ss g
      cases ss with
      | nil => rw [withElement, withElement]; rfl
      | cons s rest =>
        rw [withElement, withElement]
        split
        · split
          · rfl
          · split
            · rfl
            · refine (atom _ _).trans (congrArg _ (funext fun i => ?_))
              split
              · split
                · exact steps _ _ _
                · rfl
              · rfl
        · rfl

/-- An atom's row goes on from its value as the row of the atom alone, which
goes to that value, does with the rest grafted on. -/
theorem withAtom_graft (fuel : Nat) (n : Tree) (k : Held → Row Q) :
    withAtom prm src act scope fuel n k = graft k (withAtom prm src act scope fuel n back) :=
  ((graft_operands prm src act scope k fuel).1 n back).symm

end Operands

end Operand
end Kernel
