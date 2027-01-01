import Fixtures.StateCounterexamples
import Fixtures.StatementInstances
import Whitefoot.DescribeStatements.References
import Whitefoot.RowActsStatements.Common

/-!
# Controls of what an arrival says of ended references

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says that each live
reference has one selected target, which resolves to the place the reference
holds, and the clauses' reads take that a live reference counts as valid. Both
hold only where the arrival counts as valid what REF-2 does of the execution.
Three conditions give it, each with its control here:

- the setting reads the validity of references of the trace (`ReadsTrace`);
- the history after an act that changes the store counts as valid the
  references the act leaves valid (`historyAfter`), no more and no fewer;
- part of the way along an edge, a reference that is valid after the row's
  records so far is valid at the arrival (`keepsValid`).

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
arrival; the reference reads a target; its binding counts as valid;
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
    target := st.readsTarget "ref"
    valid := referenceValid st a v "ref"
    selected := ((st.targetsOf st.nodes.length "ref").filter (RefTarget.selected v (evalAll σ v st))).map fun t =>
      targetAt σ st v a.store t (.ref (slot 1)) ty }

def start (σ : StateSetting) (history : σ.History) : ArrivalAt σ :=
  { store := storeOf [], entry := storeOf [], history, place := fun x => some (pl x), took := fun _ => none }

def nothing : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun x => some (pl x) }

/-! ## A setting whose `refValid` does not read the trace -/

/-- The probes' setting with a `refValid` that is always true. -/
def unread : StateSetting := { cx with refValid := fun _ _ => true }

instance : DecidableEq unread.Ty := inferInstanceAs (DecidableEq T)

/-- No reading of the trace makes it read validity there. -/
theorem unread_not_traced (hist : Array Event → unread.History) : ¬ ReadsTrace unread hist := by
  intro reads
  have valid : true = refValid #[] (.binding act0 "r") := (reads #[] (.binding act0 "r")).1
  exact absurd valid (by decide +kernel)

/-- With REF-2's validity over the trace every setting reads it there. -/
theorem withOwnership_traced (σ : StateSetting) : ReadsTrace σ.withOwnership id := fun _ _ => ⟨rfl, rfl⟩

def unreadAt (acts : List (Act unread)) : Option Read :=
  (StatementInstances.takeActs nothing {} acts (start unread ([] : List Root)) nothing).map fun (a, v) =>
    readAt (({} : State unread).applyAll acts) a v u64

#guard unreadAt (forming unread id) == some ⟨true, true, true, [true]⟩
-- The write ends the reference, and no history of this setting says so.
#guard unreadAt (forming unread id ++ [replacing unread]) == none

/-! ## The history after a write -/

/-- The probes' setting with REF-2's validity, read from the trace. -/
def traced : StateSetting := cx.withOwnership

instance : DecidableEq traced.Ty := inferInstanceAs (DecidableEq T)

def wrote (p : Place) : Event := ⟨[], .access { kind := .write, place := p }, [], false⟩
def bound : Event := ⟨[], .refBind (rootOf "r") [slot 1] ⟨none, []⟩, [], false⟩

/-- The trace with the events the row makes for an act of these programs. -/
def recorded : Act traced → History → History
  | .declare _ "r" _ _, t => (t.push (wrote (pl "r"))).push bound
  | .declare _ root _ _, t => t.push (wrote (pl root))
  | .write root path _ _, t => t.push (wrote (if path.isEmpty then pl root else slot 1))
  | .leave root, t => t.push ⟨[], .scopeEnd [rootOf root], [], false⟩
  | _, t => t

/-- The acts taken with the histories `history` gives. -/
def tracedAt (history : Act traced → History → History) (acts : List (Act traced)) : Option Read :=
  (StatementInstances.takeActsWith (fun act _ _ => history act) nothing {} acts (start traced #[]) nothing).map fun (a, v) =>
    readAt (({} : State traced).applyAll acts) a v u64

/-- The recorded histories, with another after each write. -/
def writing (other : History → History) : Act traced → History → History
  | .write .., t | .leave _, t => other t
  | act, t => recorded act t

/-- Another binding, written whole after `r` is bound. -/
def sibling : List (Act traced) := [.declare "ys" "ys" "i1" "ys0", .write "ys" [] (.value "i1") "ys1"]

#guard tracedAt recorded (forming traced id) == some ⟨true, true, true, [true]⟩
-- After the write the reference is ended, and nothing is asked of it.
#guard tracedAt recorded (forming traced id ++ [replacing traced]) == some ⟨true, true, false, [false]⟩
-- A history that leaves out the write, under which the reference is valid and
-- selects no place, is refused.
#guard tracedAt (writing id) (forming traced id ++ [replacing traced]) == none
-- A binding of the reference that the history does not have is refused too.
#guard tracedAt (fun _ t => t) (forming traced id) == none
-- A write to another binding, or to the referent itself, ends nothing.
#guard tracedAt recorded (forming traced id ++ sibling) == some ⟨true, true, true, [true]⟩
#guard tracedAt recorded (forming traced id ++ [.write "xs" [.index "i1"] (.value "i1") "xs1"]) ==
  some ⟨true, true, true, [true]⟩
-- A history that ends the reference there is refused.
#guard tracedAt (writing fun _ => #[]) (forming traced id ++ sibling) == none
#guard tracedAt (writing fun t => t.push (wrote (pl "xs"))) (forming traced id ++ sibling) == none

-- The end of the referent's scope ends the reference, that of another
-- binding does not, and no history may say otherwise.
#guard (tracedAt recorded (forming traced id ++ [.leave "xs"])).map (·.valid) == some false
#guard (tracedAt recorded (forming traced id ++ sibling ++ [.leave "ys"])).map (·.valid) == some true
#guard tracedAt (writing id) (forming traced id ++ [.leave "xs"]) == none
#guard tracedAt (writing fun _ => #[]) (forming traced id ++ sibling ++ [.leave "ys"]) == none

/-! ## Part of the way along an edge -/

def formed : State traced := ({} : State traced).applyAll (forming traced id)

/-- The trace after the binding of `r`. -/
def atForming : History := #[wrote (pl "xs"), wrote (pl "r"), bound]

/-- The trace after a row has then consumed `xs`. -/
def consumed : History := atForming.push ⟨[], .access { kind := .consume, place := pl "xs" }, [], false⟩

#guard keepsValid formed act0 atForming (start traced atForming)
-- An arrival under which no reference is valid is refused.
#guard !keepsValid formed act0 atForming (start traced #[])
-- Inside one evaluation the row may have ended the reference where the acts so
-- far have not: this holds, and the converse does not.
#guard keepsValid formed act0 consumed (start traced atForming)
#guard refValid atForming (rootOf "r") && !refValid consumed (rootOf "r")

end ReferenceCounterexamples
