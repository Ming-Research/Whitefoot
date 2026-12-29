import Whitefoot.SafetyProof.MemberControl
import Fixtures.MemberEntry
import Fixtures.AppendOrder
import Whitefoot.SafetyProof.MemberControlOrder

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

/-- The first access cannot be justified by a later successful event. -/
theorem outsideAtEntry :
    ¬ MemberEntry.RowReady {} (.outside "no value" : Row Pt) (born false).store := by
  intro ready
  exact ready _ _ _ .entry

/-- A claim always returns the old word, even when it installs a new one. -/
def claimRow (change : Bool) : Row Pt :=
  .claim x (fun _ => if change then some (.owned (u8 9)) else none) fun old =>
    if old = .owned (u8 0) then .finish (.goto (3, 1)) else .outside "wrong old word"

theorem claimProgress (change : Bool)
    (ready : MemberEntry.RowReady {} (claimRow change) (born false).store) :
    ∃ t evs ctl, RowPrefix {} (claimRow change) (born false).store (.finish ctl) t evs ∧
      execRow {} (claimRow change) (born false).store [] = .ok t evs ctl :=
  MemberEntry.runReady ready

open SerialMemberCalls in
theorem secondWrite {s t : Store}
    (h : Puts s [(x, .owned (u8 1)), (x, .owned (u8 9))] t) :
    ∃ u v, Puts s [(x, .owned (u8 1))] u ∧ u.placeExists x = true ∧
      u.put x (some (.owned (u8 9))) = some v ∧ Puts v [] t :=
  Puts.atIndex h (i := 1) (x := (x, .owned (u8 9))) rfl

theorem soloCovers :
    EnclosingCover sites.view sites.denotes (aloneWrite false) b writeX ∧
    EnclosingCover sites.view sites.denotes (aloneWrite true) child writeX := by
  constructor
  · exact ((outerPrefixes false).2 _ early.2.2.2.2.1).atMember.cover
      ((aloneWrite false).trace.size - 1) { strand := b, origin := b, kind := .access writeX }
      writeX (by decide +kernel) (by exact ⟨[], by simp⟩) rfl (by decide +kernel)
  · exact (innerPrefixes.2 _ nestedWrite.2.2.2.1).atMember.cover
      ((aloneWrite true).trace.size - 1) { strand := child, origin := child, kind := .access writeX }
      writeX (by decide +kernel) (by exact ⟨[], by simp⟩) rfl (by decide +kernel)

/-- Control accesses remain in order even when a reference binding
separates two writes to the same root. -/
theorem orderedControl {m n : M} {st : Strand Pt} {f : Frame Pt} {ctl : Control Pt}
    {accs : List Access} {eff es : List Effect} {next : Pt} {rel : List (Place × (Owned → List ObjId))}
    (goes : SerialRowShared.goesOn ctl = some (next, rel)) (hr : m.record = true)
    (ok : applyControl takeAll.solo m st f [] ctl accs eff = .next n es) :
    ∃ ks, StepUses.Lists m n ks ∧ ks.filterMap CallProof.access? =
      (SerialRowStore.writes takeAll.solo st.reached f.origin (m.counts f.origin) ctl).map
        (fun x => SerialMemberCalls.writeAt x.1) :=
  MemberEntry.controlOrder goes hr ok

theorem claimEvents (change : Bool) :
    (match execRow {} (claimRow change) (born false).store [] with
    | .ok t events (.goto (3, 1)) =>
      decide (t.get? x = some (.owned (u8 (if change then 9 else 0)))) &&
      decide (RowEvent.accesses events = [{ kind := .write, place := x, claim := true }])
    | _ => false) = true := by
  cases change <;> decide +kernel

def current : Frame Pt := { point := (3, 0), act := (b, 0), origin := b }
def actor : Strand Pt := { id := b, frames := [current], member := true }
def supplies : Env := { inputs := {
  hostWrites := fun _ _ => [.ref w, .owned (u8 1)]
  hostOutcome := fun _ _ => .owned (u8 9) } }

def supplyRow (dest : Place) : Control Pt := .host "fill" [] false dest [x, x] (3, 1)

def runControl (c : Control Pt) := applyControl supplies.solo (born false) actor current [] c [] []

theorem controlFailure :
    (match execRow {} (.finish (supplyRow (v ([99], 0) "missing"))) (born false).store [] with
     | .ok _ [] ctl =>
       match runControl ctl with
       | .stop (.stuck why) => decide (why = whyWriteUndefined)
       | _ => false
     | _ => false) = true := by decide +kernel

theorem hostOrder :
    (match runControl (supplyRow x) with
     | .next n _ =>
       let ks := (stepEvents (born false) n).map (·.kind)
       decide (ks.filterMap CallProof.access? = [writeX, writeX, writeX]) &&
       decide (ks.length = 5) && decide (n.store.get? x = some (.owned (u8 9)))
     | _ => false) = true := by decide +kernel

theorem createOrder :
    (match runControl (.create .frozen (fun _ => []) (u8 1) x (3, 1)) with
     | .next n _ =>
       let o := (b, ((born false).counts b).creations)
       decide (CallProof.accessesOf (stepEvents (born false) n) =
         [SerialMemberCalls.writeAt ⟨ObjKind.frozen.root o, []⟩, writeX]) &&
       decide (n.store.get? x = some (.owned (.handle o)))
     | _ => false) = true := by decide +kernel

theorem hostProgress : ∃ n es, runControl (supplyRow x) = .next n es :=
  MemberEntry.controlNext (env := supplies) (m := born false) (st := actor) (f := current)
    (ctl := supplyRow x) (accs := []) (eff := []) (by
      change MemberEntry.Destinations [] x (.owned (u8 9))
        [(x, .ref w), (x, .owned (u8 1))] (born false).store
      simp only [MemberEntry.Destinations, MemberEntry.Writable, MemberEntry.FitsWrite,
        Store.put, x, v, Place.binding, Option.some.injEq, forall_eq']
      decide +kernel)

theorem soleStep {i : Bool} {m : M} {y : StrandId} {st : Strand Pt} {f : Frame Pt}
    (ready : MemberEntry.Prepared (program i) takeAll m y st f) :
    ∃ n, stepBy (program i) takeAll.solo m y = some n ∧
      ∀ j e a, m.trace.size ≤ j → n.trace[j]? = some e → e.kind = .access a →
        e.strand = y ∧ e.origin = y ∧ MemberEntry.Occurrence (program i) takeAll m n st f j a := by
  obtain ⟨n, run⟩ := MemberEntry.firstRun ready
  exact ⟨n, run.committed, run.occurrences⟩

end Probe.MemberEntryCase
