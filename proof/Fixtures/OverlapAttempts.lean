import Whitefoot.SafetyProof.OverlapStops
import Whitefoot.SafetyProof.MemberCut
import Whitefoot.SafetyProof.FirstStop
import Whitefoot.OpTable
import Whitefoot.DescribeProof.Operations
import Fixtures.AppendBirth
import Whitefoot.Walk
import Whitefoot.OwnProofs.RowPart
import Fixtures.MemberComposition
import Whitefoot.ConcurrencyProof.RedirectAttempt
import Whitefoot.SafetyProof.MemberAttempt
import Whitefoot.SafetyProof.GuardAttempt

/-! Machine controls for the scope of isolated replay and the location of a failed attempt. -/

namespace OverlapAttempts
open Kernel

example : MemberJoinReplay := MemberComposition.replay
example : MemberJoinInputs := MemberComposition.inputs
example : MemberJoinObjects := MemberComposition.objects
example : MemberJoinOrder := MemberComposition.ordered
example : MemberJoinTransfers := MemberComposition.joins
example : TakenMemberStepsDefined := MemberComposition.taken

-- Host termination can preclude an input even with no exhaustion.
-- This checks the quantifiers on the machine, with no source reader.
namespace Boundary
open Probe
open Probe.MemberEntryCase (go go_ok)

def program : Script := ⟨[
  [fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [] (0, 1)),
   fun _ => .finish (.ret [statusOwned 0])],
  [fun a => .finish (.host "k" [] false (v a "h") [] (1, 1)),
   fun a => .finish (.input (v a "x") (1, 2)),
   fun _ => .finish (.ret [])]
]⟩

def env : Env :=
  { overlap := fun _ _ => true
    inputs := { termination := some (0, .owned (statusOwned 0))
                inputValue := fun _ _ => .ref (v ([], 0) "unused") } }

def start := Machine.start program
def launched := go program env [] start
def later := go program env.solo [0] launched
def key : MemberKey := ⟨[], 0, 0, true⟩

theorem birth : MemberStart program env launched [0] key launched :=
  ⟨start, [], .refl _, go_ok (by decide +kernel), .refl _, by decide +kernel, by decide +kernel, rfl⟩

def beforeInput (m : Machine Pt) : Bool :=
  m.strands.all fun t => t.frames.all fun f => f.point != (1, 1)

theorem actual {m : Machine Pt} (reach : Reaches program env start m) : beforeInput m = true := by
  have h : walk program env beforeInput (fun u _ => u) (fun _ _ => true) 4 () start = true := by
    decide +kernel
  exact walk_reaches h reach

theorem alone : StepsAlone program env.solo [0] (fun _ => True) launched later :=
  .step _ later _ trivial (go_ok (by decide +kernel)) (.refl _)

theorem turn :
    launched.exhausted env = false ∧
    (stepBy program env launched [0]).isSome = false ∧
    (stepBy program { env with inputs := { env.inputs with termination := none } }
      launched [0]).isSome = true := by decide +kernel

theorem missing : ¬ Reaches program env start later := by
  intro reach
  exact Bool.noConfusion ((show beforeInput later = false by decide +kernel).symm.trans (actual reach))

theorem notSoloRow : ¬ SoloRow program env later [0] := by
  intro h
  let f : Frame Pt := { point := (1, 1), act := ([0], 0), origin := [0] }
  let st : Strand Pt := { id := [0], member := true, frames := [f], steps := 1 }
  have row := h st f [] later.store [] (.input (v f.act "x") (1, 2)) rfl rfl rfl rfl rfl
  have invalid : false = true := row.2.1.1
  contradiction

theorem insufficient {Q : Type} (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (proved : J.obligations ((V [] 0).member 0) = .proved) :
    ¬ ObligationsSound program J V den env launched :=
  fun h => notSoloRow (h [0] key launched birth proved later alone).2.1

end Boundary

-- Compare the original and a neighbouring binding with the same contents.
namespace Targets
open Probe
def x := v ([], 0) "x"
def y := v ([], 0) "y"
def store : Store :=
  { acts := [([], 0)], roots := [(x.root, .owned (u8 7)), (y.root, .owned (u8 7))] }
def why := "a run whose lower endpoint is past its upper one"
def readAt (p : Place) : Row Pt := .read p fun _ => .outside why
def event (p : Place) : RowEvent := .access { kind := .read, place := p } none

theorem hit : RowPrefix {} (readAt x) store (.outside why) store [event x] :=
  .step (a := { kind := .read, place := x }) (added := [event x]) .entry
    (.read (p := x) (k := fun _ => .outside why) (v := .owned (u8 7)) rfl rfl rfl)

private def reason : RowResult Pt → Option String
  | .stuck message => some message
  | .ok .. => none

private theorem stopped {result : RowResult Pt} (h : reason result = some why) :
    result = .stuck why := by
  cases result with
  | ok => cases h
  | stuck message => exact congrArg RowResult.stuck (Option.some.inj h)

theorem sameFailure :
    execRow {} (readAt x) store [] = .stuck why ∧
    execRow {} (readAt y) store [] = .stuck why ∧
    stuckOwner why = some .operations :=
  ⟨stopped (by decide +kernel), stopped (by decide +kernel), by decide +kernel⟩

def checked : Row Pt → Store → List RowEvent → Bool
  | .outside _, _, es => decide (RowEvent.accesses es = [{ kind := .read, place := x }])
  | _, _, _ => true

theorem needsAccess {es : List RowEvent}
    (path : RowPrefix {} (readAt x) store (.outside why) store es) :
    checked (.outside why) store es = true :=
  Row.attempts_here (path.attemptsAll (check := checked) (by decide +kernel))

theorem controls :
    ¬ RowPrefix {} (readAt x) store (.outside why) store [] ∧
    ¬ RowPrefix {} (readAt x) store (.outside why) store [event y] :=
  ⟨fun h => Bool.noConfusion (needsAccess h), fun h => Bool.noConfusion (needsAccess h)⟩

def twice : Row Pt := .read x fun _ => readAt x

theorem repeated : RowPrefix {} twice store (.outside why) store [event x, event x] := by
  have first : RowPrefix {} twice store (readAt x) store [event x] :=
    .step (a := { kind := .read, place := x }) (added := [event x]) .entry
      (.read (p := x) (k := fun _ => readAt x) (v := .owned (u8 7)) rfl rfl rfl)
  exact .step (a := { kind := .read, place := x }) (added := [event x]) first
    (.read (p := x) (k := fun _ => .outside why) (v := .owned (u8 7)) rfl rfl rfl)

theorem omitted : ¬ RowPrefix {} twice store (.outside why) store [event x] := by
  intro path
  let check : Row Pt → Store → List RowEvent → Bool := fun row _ es =>
    match row with
    | .outside _ => decide (es.length = 2)
    | _ => true
  exact Bool.noConfusion (show false = true from
    Row.attempts_here (path.attemptsAll (check := check) (by unfold check; decide +kernel)))

open AttemptReplay

def copied : StrandReach := { redirect := [({ toPlace := x }, y)] }

def move (p : Place) := p.redirectBy copied.redirect

def readX : Access := { kind := .read, place := x }

theorem redirected :
    ∃ events out, RowAdvance copied (readAt x) store
      { kind := .read, place := y } events (.outside why) out := by
  have one : RowAdvance {} (readAt x) store readX [event x] (.outside why) store :=
    .read (p := x) (v := .owned (u8 7)) (k := fun _ => .outside why) rfl rfl rfl
  have obs : Projected {} copied move (readAt x) store store readX := by
    refine ⟨?_, rfl, fun _ => rfl, rfl, ?_⟩
    · intro p hp
      change some x = some p at hp
      cases hp
      rfl
    · intro v hv
      cases hv
  exact redirectAdvance one obs

theorem wrongCopy : ¬ Projected {} copied id (readAt x) store store readX := by
  intro obs
  have bad : y = x := obs.target x rfl
  exact (by decide +kernel : y ≠ x) bad

def other : Store := store.setRoot y.root (some (.owned (u8 99)))

theorem replayTwice : execRow {} twice other [] = .stuck why := by
  refine transfer ?_ repeated
  intro a mem
  change a ∈ [({ kind := .read, place := x } : Access), { kind := .read, place := x }] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
  subst a
  exact ⟨ReplayEdits.agrees_of_root rfl rfl, rfl⟩

def test : Test := .read x fun _ => .read x fun _ => .outside why

theorem guardReads : Guard [] store why test [(x, .owned (u8 7)), (x, .owned (u8 7))] :=
  .read (fun _ h => by cases h) rfl rfl
    (.read (fun _ h => by cases h) rfl rfl .stop)

theorem guardFailure : evalTest [] test store [] = .error why :=
  (guardReads.replay (u := store) (fun p _ _ => (StorePut.Agrees.refl store p).1)).failure []

def testRow : Row Bool :=
  .read x fun _ => .read x fun _ => .outside why

theorem guardPrefix :
    RowPrefix {} testRow store (.outside why) store [event x, event x] :=
  Guard.toRow (row := testRow) sameFailure.2.2 guardReads

theorem guardWrong : ¬ Guard [] store why (rowTest testRow)
    [(x, .owned (u8 7)), (y, .owned (u8 7))] := by
  intro path
  exact (by decide +kernel : [(x, Held.owned (u8 7)), (x, .owned (u8 7))] ≠
    [(x, .owned (u8 7)), (y, .owned (u8 7))]) (guardReads.unique path)

#guard match rowTest (.write x (.owned (u8 7)) (.outside why)) with
  | .outside reason => stuckOwner reason != some .operations
  | _ => false

theorem guardMissing : ¬ Guard [] store why test [(x, .owned (u8 7))] := by
  intro path
  cases path with
  | read _ _ _ tail => cases tail

/-- A successful claim changes the subsequent consume, a failed one
leaves it alone. Both read the preceding write, not the initial 7. -/
def edited (win : Bool) : Row Pt :=
  .write x (.owned (u8 8)) <| .read x fun h =>
    if h == .owned (u8 8) then
      .claim x (fun _ => if win then some (.owned (u8 9)) else none) fun old =>
        .consume x fun final =>
          if old == h && final == .owned (u8 (if win then 9 else 8)) then .outside why
          else .outside "wrong claim"
    else .outside "wrong read"

theorem edits (win : Bool) :
    ∃ out es, RowPrefix {} (edited win) store (.outside why) out es ∧
      (RowEvent.accesses es).map (·.kind) = [.write, .read, .write, .consume] ∧ out.get? x = none := by
  have stop : execRow {} (edited win) store [] = .stuck why := by
    apply stopped
    cases win <;> decide +kernel
  obtain ⟨out, es, path⟩ := rowCut sameFailure.2.2 stop
  let check : Row Pt → Store → List RowEvent → Bool := fun row t events =>
    match row with
    | .outside _ => t.get? x == none && (RowEvent.accesses events).map (·.kind) ==
        [.write, .read, .write, .consume]
    | _ => true
  have all : (edited win).attemptsAll {} check store [] = true := by
    unfold check
    cases win <;> decide +kernel
  have atEnd := Row.attempts_here (path.attemptsAll all)
  change (out.get? x == none && (RowEvent.accesses es).map (·.kind) ==
    [.write, .read, .write, .consume]) = true at atEnd
  obtain ⟨empty, kinds⟩ := Bool.and_eq_true_iff.mp atEnd
  exact ⟨out, es, path, eq_of_beq kinds, eq_of_beq empty⟩

def slice (lo hi : Int) : Row Pt :=
  withRun none (.range x.run [x]) (.owned (.int 64 false lo)) (.owned (.int 64 false hi))
    fun _ => .finish (.ret [])

theorem upper : execRow {} (slice 0 2) store [] =
    .stuck "a run past the elements of the run it is taken of" := rfl

theorem lower : execRow {} (slice 1 0) store [] = .stuck why := rfl

theorem empty : execRow {} (slice 1 1) store [] = .ok store [] (.ret []) := rfl

theorem immediate : RowPrefix {} (slice 1 0) store (.outside why) store [] := .entry

#guard stuckOwner "a run past the elements of the run it is taken of" == some .operations
#guard stuckOwner "a subscript past the elements of a range reference" == some .operations
#guard stuckOwner (domainFailureText "/") == some .operations

#guard match tableOperation "/" [] [u8 8, u8 0] with
  | .error reason => reason == domainFailureText "/"
  | _ => false
#guard match tableOperation "/" [] [u8 8, u8 1] with
  | .ok value => value == u8 8
  | _ => false

end Targets

#print axioms Boundary.actual
#print axioms Boundary.missing
#print axioms Boundary.turn
#print axioms Boundary.insufficient
#print axioms Targets.controls
#print axioms Targets.omitted
end OverlapAttempts

namespace OverlapAttempts.Interposed
open Kernel Probe
open Probe.MemberEntryCase (go go_ok)

def program : Script := ⟨[
  [fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [("n", .owned (u8 7))])] [] (0, 1)),
   fun _ => .finish (.ret [statusOwned 0])],
  [fun a => .write (v a "w") (.owned (u8 8)) (.finish (.goto (1, 1))),
   fun _ => .finish (.ret [])],
  [fun a => .read (v a "n") fun _ => .outside Targets.why]
]⟩

def env : Env := { overlap := fun _ _ => true }
def born := go program env [] (Machine.start program)
def afterWrite := go program env [0] born
def history : Nat → Machine Pt
  | 0 => Machine.start program
  | 1 => born
  | _ => afterWrite

theorem steps : RunTo program env history 2 := by
  refine ⟨rfl, ?_⟩
  intro i lt
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨.strand [], go_ok (c := program) (env := env) (s := []) (m := Machine.start program) (by decide +kernel)⟩
  · exact ⟨.strand [0], go_ok (c := program) (env := env) (s := [0]) (m := born) (by decide +kernel)⟩

def count (m : Machine Pt) (y : StrandId) := (m.strand? y).map (·.steps)

#guard count born [1] == some 0 && count afterWrite [1] == some 0
#guard count born [0] == some 0 && count afterWrite [0] == some 1

theorem unchanged : afterWrite.strand? [1] = born.strand? [1] := by
  have h : ((history 1).strand? [1]).isSome = true := by decide +kernel
  let child := ((history 1).strand? [1]).get h
  have found : (history 1).strand? [1] = some child := (Option.some_get h).symm
  have same := MemberEntry.sameCount steps (i := 1) (by decide) found rfl
    (show (history 2).ended = none from rfl) (show count afterWrite [1] = some child.steps from rfl)
  exact same.trans found.symm

theorem preserves : StorePut.Agrees born.store afterWrite.store (v ([1],0) "n") := by
  apply MemberEntry.betweenStores (ms := history) (i := 1) (p := 2) (by decide)
  intro j lo hi
  obtain rfl : j = 1 := by omega
  exact ⟨ReplayEdits.agrees_of_root rfl rfl, rfl⟩

theorem changed : ¬ StorePut.Agrees born.store afterWrite.store (v ([0],0) "w") := by
  intro agrees
  have impossible : (none : Option Held) = some (.owned (u8 8)) :=
    agrees.1.2 (v ([0],0) "w") rfl
  cases impossible

#guard match stepStrand program env afterWrite [1] with
  | .stop (.stuck why) => why == Targets.why
  | _ => false

-- The sibling's turn creates no new arrival for the reader.
#guard (stepArrivals (Machine.start program) born).any (·.strand == [1])
#guard !(stepArrivals born afterWrite).any (·.strand == [1])
#guard (stepArrivals born afterWrite).any (·.strand == [0])

example {f : Frame Pt} {t : Strand Pt} {out : Store} {es : List RowEvent}
    (ready : Ready afterWrite [1] f) (found : afterWrite.strand? [1] = some t)
    (path : RowPrefix t.reach (Code.rowAt program f.point f.act) afterWrite.store
      (.outside Targets.why) out es) :
    ∃ i ≤ 2, (∃ a ∈ arrivalsAt (fromStart (history 2 :: PrefixInduction.prior history 2)) i,
      a.strand = [1] ∧ a.frame = f) ∧ (history i).strand? [1] = some t := by
  obtain ⟨i, le, arrived, same, _⟩ := MemberEntry.atArrival steps ready found path
  exact ⟨i, le, arrived, same i (Nat.le_refl _) le⟩

end OverlapAttempts.Interposed

namespace OverlapAttempts.Offsets
open Kernel

def path : ActPath := ⟨.through "r", [.index "i", .index "j"]⟩

def reads (σ : StateSetting) (last : String) : List (Act σ) :=
  [.read "r" "base" [], .read "i" "first" [], .read last "second" []]

example (σ : StateSetting) :
    (evaluating (path.namesTo 1) (reads σ "j")).length = 2 ∧
    (evaluating (path.namesTo 2) (reads σ "j")).length = 3 ∧
    (evaluating (path.namesTo 1) (reads σ "i")).length = 3 ∧
    (evaluating (path.namesTo 1) (reads σ "r")).length = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The member's own judgment excludes a failure at its own cut. The state
is that of its acts, the views carry no row family, and neither the success
of the row nor a fact of the original program's state is among the inputs. -/
example {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
    {c : SrcCode (siteStateSetting src)} {p : SPt} {st : SiteState src}
    {pre rest post : List (Act (siteStateSetting src))} {act : Act (siteStateSetting src)}
    (laws : StateLaws (siteStateSetting src))
    (table : ∀ name r args ty, act = .row name r args ty →
      ∃ o, OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o))
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, (pre ++ rest) ++ act :: post) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    (wf : (siteActs st pre).WellFormed = true) (cover : CoversUnder _ (siteActs st pre) a v) (fold : StoresFold a)
    (plain : ∀ t, SoloMember.Asked (siteActs st pre) act t → ∀ x ∈ t.facts, rowFamily x = none) :
    ¬ UndefinedBefore (siteStateSetting src) (siteActs st pre) v pre rest act :=
  SoloMember.cutDefined laws table ok here edge wf cover fold fun t asked => .ofPlain (plain t asked)

/-- Asking the setting for a result of every row read as total would
contradict itself at the first such row. -/
example {src : Source} {s : SiteState src} {r : String} {args : List String} (ws : List Owned)
    (total : siteRowReading src s r args = some .always) :
    ¬ ((siteStateSetting src).apply r ws).isSome = true := by
  rw [SoloMember.alwaysOutside total ws]
  decide

/-- A member granted by its syntax alone has no judged subscript. -/
example {ctx : MemberCtx} (free : ctx.owesNothing = true) (d : MemberEntry.ActInput ctx) : False :=
  let ⟨_, _, node, suffix⟩ := d.suffix
  MemberCtx.noSuffix free node suffix

/-- A formation is judged with nothing left to evaluate before it. -/
example {ctx : MemberCtx} (d : MemberEntry.RangeInput ctx) : d.toAct.pre = d.before ∧ d.toAct.rest = [] :=
  ⟨rfl, rfl⟩

#print axioms DescribeProof.cutDefined
#print axioms SoloMember.cutDefined
end OverlapAttempts.Offsets

namespace OverlapAttempts.GuardHomes
open Kernel Kernel.AttemptReplay Probe

def own : ActId := ([1],0)
def member : MemberAt :=
  ⟨"f", [], ([],0), [("x", ([],0))], ["y"], [("x", ([],0)), ("y", ([],0))], []⟩

def row : Row Bool := .read (v own "x") fun _ =>
  .read (v own "y") fun _ => .outside Targets.why

def store : Store :=
  { acts := [([],0), own], roots := [(Targets.x.root, .owned (u8 7)),
    ((v own "y").root, .owned (u8 7)), (Targets.y.root, .owned (u8 7))] }

theorem reached : Guard [] store Targets.why (member.test own (rowTest row))
    [(Targets.x, .owned (u8 7)), (v own "y", .owned (u8 7))] :=
  .read (fun _ h => by cases h) rfl rfl (.read (fun _ h => by cases h) rfl rfl .stop)

example : RowPrefix {} (guardRow member own row) store (.outside Targets.why) store
    [Targets.event Targets.x, Targets.event (v own "y")] := by
  have path := reached
  rw [memberTest] at path
  exact Guard.toRow (row := guardRow member own row) Targets.sameFailure.2.2 path

example : ¬ Guard [] store Targets.why (member.test own (rowTest row))
    [(Targets.x, .owned (u8 7)), (Targets.y, .owned (u8 7))] := by
  intro path
  have eq := congrArg (fun xs : List (Place × Held) => xs.map Prod.fst) (reached.unique path)
  exact (by decide +kernel : [Targets.x, v own "y"] ≠ [Targets.x, Targets.y]) eq

end OverlapAttempts.GuardHomes

#print axioms Kernel.AttemptReplay.locate

namespace OverlapAttempts.Installed
open Kernel Kernel.CallProof

-- No restrictions on controls in other strands or on the new frame's next row.
example {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    {s t : StrandId} {x y : Strand P} {g f : Frame P} {ctl : Control P}
    (edge : BeginsAt c env m s x g n f.act) (row : RowAt c env m s x g ctl)
    (tail : ∀ entry args rel, ctl ≠ .tail entry args rel)
    (site : ∀ members cells next, ctl ≠ .overlap members cells next)
    (now : RunningFrame c env n t y f) :
    DescribeProof.Began c m n t f ∧ Ready n t f ∧
      ∃ a ∈ stepArrivals m n, a.strand = t ∧ a.frame = f :=
  SuppliedOrigin.installed edge row tail site now rfl

-- The binding follows from the row alone, for a call and for a start, with
-- no premise on the arrival or on what any other strand runs.
example {C : Type} [Code C SourcePt] {c : C} {env : Env} {m n : Machine SourcePt}
    {s : StrandId} {x y : Strand SourcePt} {g f : Frame SourcePt} {ctl : Control SourcePt}
    {out : Store} {events : List RowEvent} {entry : SourcePt} {args : List (String × Held)}
    (edge : BeginsAt c env m s x g n f.act) (mem : y ∈ n.strands) (live : f ∈ y.frames)
    (ran : execRow x.reach (Code.rowAt c g.point g.act) m.store [] = .ok out events ctl)
    (enters : DescribeProof.EntryRows.Entering ctl entry args) (distinct : (args.map (·.1)).Nodup) :
    n.store = bindArgs out f.act args ∧ ∀ z, out.root? (.binding f.act z) = none :=
  have bound := SuppliedOrigin.bindsArguments edge mem live rfl ran enters distinct
  ⟨bound.stored, bound.fresh⟩

-- A list with another value at a bound name does not describe the machine.
example {m : Machine SourcePt} {store : Store} {act : ActId} {args other : List (String × Held)}
    (bound : DescribeProof.EntryRows.Bound m store act args) (names : (other.map (·.1)).Nodup)
    {x : String} {v w : Held} (mine : (x, v) ∈ args) (theirs : (x, w) ∈ other) (differ : v ≠ w) :
    ¬ m.store = bindArgs store act other := by
  intro same
  have a := bindArgs_lookup store act args bound.distinct mine
  have b := bindArgs_lookup store act other names theirs
  rw [← bound.stored] at a
  rw [← same] at b
  exact differ (Option.some.inj (a.symm.trans b))

#print axioms SuppliedOrigin.installed
#print axioms SuppliedOrigin.Issue.bound
end OverlapAttempts.Installed

namespace OverlapAttempts.Installation
open Kernel Kernel.SuppliedOrigin

example {R : Reader} {src : SourceProgram} {p : SourcePt} {act : ActId}
    {reach : StrandReach} {store : Store} {ctl : Control SourcePt}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {sig : EntrySig (R.setting src)}
    (i : Issue R src p act reach store ctl f.point)
    (bound : DescribeProof.EntryRows.Bound m i.out f.act i.args)
    (signed : DescribeProof.EntryRows.Signed R src f.point i.info sig)
    (t : EntryTransfer (R.setting src) (R.history src) m s f sig)
    (info : t.info = i.info) (args : t.args = i.args) (out : t.store = i.out) :
    EntryMeets (R.setting src) sig (arrivalRead (R.setting src) (R.history src) referentBinding none s f m) :=
  i.meets bound signed t info args out

#print axioms Issue.distinct
#print axioms EntryTransfer.meets
end OverlapAttempts.Installation
