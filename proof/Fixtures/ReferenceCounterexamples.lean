import Fixtures.StateCounterexamples
import Fixtures.StatementInstances

/-!
# Controls of `ReferencesSelect`

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says that each live
reference has one selected target, which resolves to the place the reference
holds. It reads "live" from `referenceValid`, so it holds only where validity
is what REF-2 says of the execution. Two things let an ended reference count as
valid (#1999):

- the setting's `refValid` is a free field of the reading, and no premise says
  that it reads the trace;
- `ActTaken` says nothing of the history after an act that changes the store,
  so the acts before a point may be taken into an arrival whose history does
  not have the write that ended the reference.

The program is `let r = &xs[1]; xs = short;`, where `short` has one element.
-/

namespace ReferenceCounterexamples

open Kernel RelProbe StateProbe StateCounter EqualExtents

/-- A window of two slots whose first alone holds an element. -/
def short : Owned :=
  .agg false 0 (Parts.ofList [some (u 1), some (u 2), some (u 0), some (.agg false 0 (Parts.ofList [some (u 5), none]))])

/-- The acts before the write. -/
def forming (σ : StateSetting) (ty : T → σ.Ty) : List (Act σ) :=
  [.lit "data" (storage 7) (ty T.wordStorage), .declare "xs" "xs" "data" "xs0", .lit "i1" (u 1) (ty u64),
   .lit "short" short (ty T.wordStorage), .form "ref" "xs" [.index "i1"] (ty (T.ref u64)) none, .declare "r" "r" "ref" "r0"]

def replacing (σ : StateSetting) : Act σ := .write "xs" [] (.value "short") "xs1"

/-- What the check of the acts' run says at its end: the state covers the
arrival; the reference's version reads a target; its binding counts as valid;
and the number of selected targets, with whether each resolves to the place the
binding holds. -/
structure Read where
  covered : Bool
  target : Bool
  valid : Bool
  selected : List Bool
  deriving BEq, Repr

def readAt {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ty : σ.Ty) : Read :=
  { covered := (checkCovers σ st a v fun _ => "").problems.isEmpty
    target := st.readsTarget "r0"
    valid := referenceValid st a v "r0"
    selected := ((st.targetsOf st.nodes.length "r0").filter (RefTarget.selected v (evalAll σ v st))).map fun t =>
      targetAt σ st v a.store t (.ref (slot 1)) ty }

def start (σ : StateSetting) (history : σ.History) : ArrivalAt σ :=
  { store := storeOf [], entry := storeOf [], history, place := fun x => some (pl x), took := fun _ => none }

def nothing : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun x => some (pl x) }

/-! ## A setting whose `refValid` does not read the trace -/

/-- The probes' setting with the `refValid` of the two whole programs'
settings. -/
def unread : StateSetting := { cx with refValid := fun _ _ => true }

instance : DecidableEq unread.Ty := inferInstanceAs (DecidableEq T)

/-- The arrival and the valuation after the acts, each act taken. -/
def unreadRun (acts : List (Act unread)) : Option (ArrivalAt unread × SValuation) :=
  StatementInstances.takeActs nothing {} acts (start unread ([] : List Root)) nothing

def unreadAt (acts : List (Act unread)) : Option Read :=
  (unreadRun acts).map fun (a, v) => readAt (({} : State unread).applyAll acts) a v u64

#guard unreadAt (forming unread id) == some ⟨true, true, true, [true]⟩
-- The write has ended the reference, which still counts as valid.
#guard unreadAt (forming unread id ++ [replacing unread]) == some ⟨true, true, true, [false]⟩

/-! ## A history that leaves out the write -/

/-- An act that changes the store is taken into the arrival with any history. -/
theorem write_any_history {σ : StateSetting} {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {root : String}
    {place : SPath} {w : WriteKind} {ver : String} (h : ActTaken σ st v a a' (.write root place w ver))
    (history : σ.History) : ActTaken σ st v a { a' with history } (.write root place w ver) := h

theorem through_any_history {σ : StateSetting} {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {ref : String}
    {place : SPath} {w : WriteKind} {ver : String} (h : ActTaken σ st v a a' (.through ref place w ver))
    (history : σ.History) : ActTaken σ st v a { a' with history } (.through ref place w ver) := h

theorem declare_any_history {σ : StateSetting} {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {y root x ver : String}
    (h : ActTaken σ st v a a' (.declare y root x ver)) (history : σ.History) :
    ActTaken σ st v a { a' with history } (.declare y root x ver) := h

/-- The probes' setting with REF-2's validity, read from the trace. -/
def traced : StateSetting := cx.withOwnership

instance : DecidableEq traced.Ty := inferInstanceAs (DecidableEq T)

def bound : Event := ⟨[], .refBind (rootOf "r") [slot 1] ⟨none, []⟩, [], false⟩
def wrote : Event := ⟨[], .access { kind := .write, place := pl "xs" }, [], false⟩

/-- The run of the acts, its history at the end being `history`: the write puts
no condition on it (`write_any_history`). -/
def tracedAt (acts : List (Act traced)) (history : History) : Option Read :=
  (StatementInstances.takeActs nothing {} acts (start traced #[]) nothing).map fun (a, v) =>
    readAt (({} : State traced).applyAll acts) { a with history := history } v u64

#guard tracedAt (forming traced id) #[bound] == some ⟨true, true, true, [true]⟩
-- With the write in the history the reference is ended, and nothing is asked.
#guard tracedAt (forming traced id ++ [replacing traced]) #[bound, wrote] == some ⟨true, true, false, [false]⟩
-- Without it the reference is valid and selects no place.
#guard tracedAt (forming traced id ++ [replacing traced]) #[bound] == some ⟨true, true, true, [false]⟩

end ReferenceCounterexamples
