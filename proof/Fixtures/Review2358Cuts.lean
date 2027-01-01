import Fixtures.FirstWrite
import Fixtures.FirstLaunch
import Fixtures.MemberRows

namespace Probe.Review2358
open Kernel Kernel.MemberEntry Probe.MemberEntryCase Probe.Concurrency Probe.JoinHandleProof

/-- Equality with the two existing definitions on all inputs. -/
example (st : Strand Pt) : tick st = Launch.tick st := rfl
example (xs : List RowEvent) : rowEffects xs = Launch.effects xs := rfl

def endRow : Row Pt := .finish (.goto (0,1))
def held : StrandReach := {holding := [([],0)]}

open Probe.MemberRows in
example : ReadyAt held aggregate (.write slot number endRow) ∧
    ReadyAt held keyed (.write slot option endRow) ∧
    ¬ RowReady held (.write slot number endRow) keyed ∧
    ¬ RowReady {held with readOnly := true} (.write slot option endRow) keyed := by
  refine ⟨ReadyAt.write (by decide +kernel) (by change aggregate.takesAt slot (.int 64 false 7) = true; decide +kernel),
    ReadyAt.write (by decide +kernel) (by exact rfl), ?_, ?_⟩
  all_goals
    intro bad
    obtain ⟨_, _, _, _, eq⟩ := runReady bad
    have fail : ∀ (s : Store) evs ctl, (RowResult.stuck whyWriteUndefined : RowResult Pt) ≠ .ok s evs ctl :=
      fun _ _ _ h => nomatch h
    exact fail _ _ _ eq

/-- After consuming x, even a no-update claim cannot read the old word. -/
def useTwice : Row Pt := .consume x (fun _ => .claim x (fun _ => none) (fun _ => endRow)) true

example : ReadyAt {} (born false).store useTwice ∧ ¬ RowReady {} useTwice (born false).store := by
  refine ⟨⟨by decide +kernel, fun _ => by decide +kernel, fun e => (nomatch e),
    fun _ => by decide +kernel, fun _ e => (nomatch e), trivial⟩, ?_⟩
  intro h
  have later := h _ _ _ (.step .entry (.consume rfl (by decide +kernel)
    (v := .owned (u8 0)) (by decide +kernel) (t := (born false).store.setRoot x.root none) rfl))
  obtain ⟨_, _, _, _, _, old, get, _⟩ := later
  have absent : ((born false).store.setRoot x.root none).get? x = none := by decide +kernel
  cases absent.symm.trans get

/-- A whole replacement destroys a later result slot, even though both
    destinations are live and writable initially. -/
def slot : Place := ⟨x.root,[0]⟩
def agg : Store := (born false).store.setRoot x.root (some (.owned (.agg false 0 (.vacant .nil))))
def one : Held := .owned (u8 1)
example : Writable agg [] x one ∧ Writable agg [] slot one ∧
    ¬ Destinations [] slot one [(x,one)] agg := by
  refine ⟨⟨by decide +kernel, rfl, rfl⟩, ⟨by decide +kernel, rfl, rfl⟩, fun h => ?_⟩
  have later : Writable (agg.setRoot x.root (some one)) [] slot one := h.2 _ rfl
  exact Bool.noConfusion (show false = true from later.1)

example : ¬ ControlReady supplies (born false) actor current (supplyRow (v ([99],0) "gone")) := by
  intro h
  obtain ⟨n, es, ok⟩ := controlNext (accs := []) (eff := []) h
  have bad : runControl (supplyRow (v ([99],0) "gone")) = .stop (.stuck whyWriteUndefined) := by rfl
  cases bad.symm.trans ok

/-- Test an actual decision word, not an ordinary variable. -/
def word : Place := ⟨.word ([],0),[]⟩
def sWord : Store := {roots := [(word.root, one)]}
example : ¬ RowReady {} (.write word one endRow) sWord ∧
    ReadyAt {} sWord (.claim word (fun _ => none) (fun _ => endRow)) := by
  constructor
  · intro h
    exact Bool.noConfusion (show false = true from (h _ _ _ .entry).2.2.2.1 (by decide))
  · exact ⟨rfl, fun h => (h rfl).elim, fun h => (nomatch h), fun _ => rfl,
      fun _ h => (nomatch h), one, rfl, fun _ h => (nomatch h)⟩

/-- The first and nested scripts also meet the negative part of MemberEntry.first. -/
example (i : Bool) : ∀ why, stepStrand (program i) takeAll.solo (startAt i) (writer i) ≠ .stop (.stuck why) := by
  obtain ⟨_, _, run, _⟩ := soloWriteCause i
  obtain ⟨_,_,_,_,_,_,ok⟩ := run.executed
  intro why bad
  rw [ok] at bad
  cases bad

/-- info: 'Kernel.MemberEntry.sourceFirstFromCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kernel.MemberEntry.sourceFirstFromCuts
end Probe.Review2358

/-- info: 'Probe.MemberEntryCase.vacantMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.MemberEntryCase.vacantMark
