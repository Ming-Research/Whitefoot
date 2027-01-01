import Fixtures.MemberReading
import Fixtures.Review2358Reader
import Fixtures.Review2358Mixed
import Fixtures.Review2358Cuts

namespace Probe.Review2358Again
open Kernel Kernel.MemberEntry

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R}

theorem historyIff : BeforeLaunch w src start received env m b y k ↔
    LaunchPreparation w src start received env m b y k := by
  refine ⟨prepareLaunch, ?_⟩
  intro init ms p j run last post st g es cs q L batch layers _
  have data := init ms p j run last post st g es cs q L batch layers
  refine ⟨?_, fun s site form => (data.loop s site form).1, ?_, ?_⟩
  · intro ne
    cases eq : g.point.refs with
    | nil => exact (ne eq).elim
    | cons pair rest =>
      obtain ⟨x,v⟩ := pair
      exact ⟨x,v,data.prep x v (by rw [eq]; simp)⟩
  · intro s site form fn pi found loc
    obtain ⟨_,f,info,has,atPos,ok⟩ := data.loop s site form
    cases Option.some.inj (has.symm.trans found)
    cases Option.some.inj (atPos.symm.trans loc)
    exact ok
  · intro x v prior rest saved final c a place use ts eq
    obtain ⟨root,i,other,o⟩ := data.origins x v prior rest saved final c a place use
    cases Option.some.inj (o.targets.symm.trans eq)
    exact ⟨root,i,o.live,o.selected,o.history⟩

example {giv : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel giv src = .ok r) (same : R.code src = r.code) :
    ReleaseRoots (R.code src).base.params := by
  rw [same]
  exact Review2358Reader.readRoots read

example {P : Type} (st : Strand P) (es : List RowEvent) :
    tick st = Launch.tick st ∧ rowEffects es = Launch.effects es := ⟨rfl,rfl⟩

example {child : Strand SourcePt} {f : Frame SourcePt} {next : SourcePt}
    {dest : Place} {x : String} {o : ObjId} (target : child.reached dest = Place.binding (child.id,0) x) :
    CutOperands R src child f {} (.finish (.share o dest next)) ∧
    ¬ ({} : Store).placeExists (child.reached dest) = true := by
  constructor
  · intro a name hit different
    have eq : Root.binding (child.id,0) x = .binding a name := congrArg Place.root (target.symm.trans hit)
    exact (different (Root.binding.inj eq).1.symm).elim
  · rw [target]
    intro eq
    cases eq

end Probe.Review2358Again

namespace Probe.Review2358Mixed
open Kernel Kernel.MemberEntry Probe.MemberEntryCase
example : MemberEntry.Occurrence c supplies m n st f 3 a ∧
    (n.trace[3]?.map (·.kind)) ≠ some (.access a) := by
  refine ⟨?_,by decide +kernel⟩
  have h := causes 4 (by decide)
  unfold MemberEntry.Occurrence at h ⊢
  rw [show ordinal m n 3 = ordinal m n 4 by decide +kernel]
  exact h
end Probe.Review2358Mixed

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.SafetyControls

example : BeforeLaunch witness program {} EntryStart.formed_empty env post post [1] key ∧
    ¬ PrefixEvaluation witness program {} EntryStart.formed_empty env post post [1] key :=
  ⟨Review2358Again.historyIff.mpr (prepared witness), noEvaluation⟩

def divisorCheck : Bool := Id.run do
  let some n := stepBy started env.solo post [0] | return false
  let some child := n.strand? [1] | return false
  let [f] := child.frames | return false
  let .read p next := Code.rowAt started f.point f.act | return false
  let some (.owned (.int 64 false 0)) := n.store.get? (child.reached p) | return false
  let .outside why := next (.owned (.int 64 false 0)) | return false
  let .write _ (.owned (.int 64 false 1)) _ := next (.owned (.int 64 false 2)) | return false
  return why == domainFailureText "/"

example : divisorCheck = true := by decide +kernel

/-- info: 'Probe.MemberReading.noEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noEvaluation

end Probe.MemberReading

namespace Probe.Review2358Again
open Kernel Kernel.MemberEntry Kernel.CallProof

theorem fromBatchIff {u b : Machine SourcePt} {st g es cs q p h}
    (batch : Batch u b st g es cs q) :
    FromBatch u g es cs p h ↔ b.store.get? p = some h := by
  refine ⟨FromBatch.get batch, fun got => ?_⟩
  let act := fun i => (g.origin ++ [(u.counts g.origin).started + i], 0)
  by_cases fresh : ∃ i, i < es.length ∧ ∃ x, p.root = .binding (act i) x
  · obtain ⟨i,lt,x,eq⟩ := fresh
    refine .inr ⟨i,_,x,List.getElem?_eq_getElem lt,eq,?_⟩
    unfold Store.get? at got ⊢
    rw [eq, batch.bindings i _ (List.getElem?_eq_getElem lt) x] at got
    rw [eq]
    exact got
  · have apart : ∀ i, i < es.length → ∀ x, p.root ≠ .binding (act i) x :=
      fun i lt x eq => fresh ⟨i,lt,x,eq⟩
    exact .inl ⟨apart, ((batch.installed.agrees p apart).2 p (ov_covers_refl p)).trans got⟩

theorem keptIff {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {row : Row SourcePt} (c : FirstCut w src start received env m b y k row)
    {p h} (kept : ∀ a ∈ RowEvent.accesses c.events, a.writes = true → a.place.overlaps p = false) :
    Observation (FromBatch (c.ms c.j) c.g c.es c.cs) c.child.reach c.initial b.store c.events p h ↔
    c.t.get? p = some h := by
  refine ⟨fun e => e.get (fun _ _ => FromBatch.get c.batch.batch) c.path, fun got => ?_⟩
  rw [keptSince .entry c.path (Nat.zero_le _) _ kept] at got
  exact .birth ((fromBatchIff c.batch.batch).mpr got) kept

open Probe.MemberRows in
example (r : StrandReach) (start : Row SourcePt) :
    Slot (fun p h => keyed.get? p = some h) r start keyed [] slot option ∧
    ¬ Slot (fun p h => keyed.get? p = some h) r start keyed [] slot number ∧
    Slot (fun p h => aggregate.get? p = some h) r start aggregate [] slot number := by
  refine ⟨.key (path := []) (entries := .cell 0 .nil (.nil false)) (.birth rfl (by intro a ha; cases ha)) rfl,
    fun h => ?_, .part (path := []) (hp := false) (tag := 0) (parts := .vacant .nil)
      (.birth rfl (by intro a ha; cases ha)) (by decide)⟩
  have fit := (h.writable (fun _ _ => id) .entry rfl).2
  exact Bool.noConfusion (show false = true from fit)

/- Destroy a parent, try a claim after consumption, then update a real word. -/
open Probe.Review2358 Probe.MemberEntryCase in
example : (match execRow {} (.write x one (.write slot one endRow)) agg [] with
             | .stuck why => why == whyWriteUndefined | _ => false) = true ∧
    (match execRow {} (.consume x (fun _ => .claim x (fun _ => some one) (fun _ => endRow)) false)
      (born false).store [] with | .stuck _ => true | _ => false) = true ∧
    (match execRow {} (.claim word (fun _ => some (.owned (u8 4))) (fun _ => endRow)) sWord [] with
       | .ok t _ _ => t.get? word == some (.owned (u8 4)) | _ => false) = true := by
  decide +kernel

/-- info: 'Probe.MemberReading.writerSucceeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.MemberReading.writerSucceeds

end Probe.Review2358Again
