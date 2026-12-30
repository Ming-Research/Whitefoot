import Whitefoot.ReadProgram.Table
import Whitefoot.ReadProgram.AnswerSources

namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance originEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

theorem body_index (ok : (reader g std).Accepts p)
    {i k : Nat} {f : SourceFn} {recBody : RecordBody}
    (name : f.name = (project g p).mapping.name i)
    (record : recordBody (project g p).built f = some recBody)
    (idx : (project g p).calls.points.bodies.parts.findIdx?
      (·.1 == (project g p).mapping.name i) = some k) :
    k = i ∧ ∃ b, (project g p).calls.points.bodies.prog[i]? = some b := by
  let r := project g p
  have read := calls_read ok
  obtain ⟨keys, length⟩ := point_keys (functions_read read).2.1
  have unique : (r.calls.points.bodies.parts.map Prod.fst).Nodup := by
    unfold r
    have src := parallelSource (projected ok).1
    rw [keys,src.2.1,src.1]
    exact function_unique g p _
  cases get : (project g p).calls.points.bodies.parts[i]? with
  | none =>
    unfold recordBody at record
    obtain ⟨c,found,_⟩ := Option.bind_eq_some_iff.mp record
    have eq : c.name = f.name := by simpa using List.find?_some found
    have hn := (callable_source ok (List.mem_of_find?_eq_some found)).2.1
    rw [eq,name] at hn
    simp only [Parallel.mapping,get,Option.map_none,Option.getD_none] at hn
    exfalso
    unfold Parts.name at hn
    split at hn
    · unfold ReadRecords.unitName at hn
      split at hn
      · contradiction
      · exact ReadRecords.instanceName_apart _ (s := "") (by decide) hn.symm
    · exact ReadRecords.instanceName_apart _ (s := "") (by decide) hn.symm
  | some x =>
    simp only [Parallel.mapping,get,Option.map_some,Option.getD_some] at idx
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    exact ⟨Option.some.inj (idx.symm.trans (listed_index unique get)),
      ⟨_,List.getElem?_eq_getElem (length.symm ▸ lt)⟩⟩

def Parallel.symbolicAt (r : Parallel) (i j : Nat) :=
  (r.calls.points.sourcePoint i j).bind fun pt => stateAt r.symbolic ObligationProblem.derives (SPt.of pt)

theorem symbolic_at (ok : (reader g std).Accepts p) :
    (project g p).atNode = (project g p).symbolicAt := by
  funext i j
  have src := (callsAtGraph (calls_read ok)).1
  change (project g p).code.base.source = _ at src
  unfold Parallel.atNode
  rw [src]
  rfl

private theorem raw_yes {r : Parallel} {i j : Nat} {q : Query Ty}
    (ordinary : q.isApart = false) (yes : r.proves i j q = true) :
    (r.calls.nodeStates (r.mapping.name i) j).pr q = true := by
  unfold Parallel.proves at yes
  cases h : r.calls.functions.fn? (r.mapping.name i) with
  | none => simp [h] at yes
  | some f =>
    rw [h] at yes
    cases q <;> first | exact yes | cases ordinary

/-- A capture comes from the same indexed function and body part as
the ownership question. At a missing node no capture is possible. -/
def CaptureAt (r : Parallel) (i j : Nat)
    (cap : State r.input.chapterSetting → Query Ty → Option Obligation) : Prop :=
  (∀ st q, cap st q = none) ∨
  ∃ (f : SourceFn) (recBody : RecordBody) (part : _) (self : _), f.name = r.mapping.name i ∧ recordBody r.built f = some recBody ∧
    r.built.boundary? recBody.caller = some self ∧
    r.calls.points.bodies.parts.findIdx? (·.1 == r.mapping.name i) = some i ∧
    (r.calls.points.bodies.parts.lookup (r.mapping.name i)).join = some part ∧
    ∀ st q, cap st q = captureObligation r.input part j st
      ((r.calls.points.inputs r.built r.outer r.input recBody part self i).facts j) q

/-- Choose the capture translation once per node, before asking any questions. -/
theorem captured_origin (ok : (reader g std).Accepts p) :
    let r := project g p
    ∃ capture, ArrivalValues.AnswerOrigin r.calls.points.bodies.prog r.proves
      ObligationProblem.derives r.heads r.atNode capture ∧
      ∀ i j, CaptureAt r i j (capture i j) := by
  let r := project g p
  dsimp only
  rw [symbolic_at ok]
  have select (i j : Nat) :
      ∃ cap : State r.input.chapterSetting → Query Ty → Option Obligation,
        CaptureAt r i j cap ∧ ∀ q, q.isApart = false → r.proves i j q = true →
        prOfStates ObligationProblem.derives r.heads r.calls.points.bodies.prog r.symbolicAt i j q = true ∨
        ∃ b st o, r.calls.points.bodies.prog[i]? = some b ∧ r.symbolicAt i j = some st ∧
          cap st q = some o ∧ ObligationProblem.derives st o = true := by
    rcases nodeOrigin (calls_read ok) (r.mapping.name i) j with miss |
      ⟨_,f,recBody,part,self,k,name,record,bd,idx,partAt,_,raw⟩
    · refine ⟨fun _ _ => none,.inl (fun _ _ => rfl),fun q ord yes => ?_⟩
      exact absurd (raw_yes ord yes) (by rw [miss.2 q]; decide)
    obtain ⟨rfl,b,get⟩ := body_index ok name record idx
    let facts := (r.calls.points.inputs r.built r.outer r.input recBody part self k).facts j
    let cap := fun st => captureObligation r.input part j st facts
    refine ⟨cap,.inr ⟨f,recBody,part,self,name,record,bd,idx,partAt,fun _ _ => rfl⟩,fun q ord yes => ?_⟩
    have pos := raw_yes ord yes
    rw [raw q] at pos
    have either : (prOfStates ObligationProblem.derives r.heads r.calls.points.bodies.prog
        r.symbolicAt k j q || (r.symbolicAt k j).any fun st =>
          (cap st q).any (ObligationProblem.derives st)) = true := (Bool.and_eq_true_iff.mp pos).2
    rcases Bool.or_eq_true_iff.mp either with base | used
    · exact .inl base
    · cases state : r.symbolicAt k j with
      | none => simp [state] at used
      | some st =>
        rw [state] at used
        change (cap st q).any _ = true at used
        cases tr : cap st q with
        | none => simp [tr] at used
        | some o =>
          rw [tr] at used
          exact .inr ⟨b,st,o,get,rfl,tr,used⟩
  exact ⟨fun i j => Classical.choose (select i j),fun i j => (Classical.choose_spec (select i j)).2,
    fun i j => (Classical.choose_spec (select i j)).1⟩

theorem answer_origin (ok : (reader g std).Accepts p) :
    let r := project g p
    ∃ capture, ArrivalValues.AnswerOrigin r.calls.points.bodies.prog r.proves
      ObligationProblem.derives r.heads r.atNode capture := by
  obtain ⟨cap,origin,_⟩ := captured_origin ok
  exact ⟨cap,origin⟩

theorem missing_answer (ok : (reader g std).Accepts p) {pt : SourcePt} {i j : Nat}
    (node : (project g p).code.nodeOf (project g p).calls.points.bodies pt = some (i,j))
    (missing : (reader g std).stateAt p (SPt.of pt) = none)
    {q : Query Ty} (ordinary : q.isApart = false) : (project g p).proves i j q = false := by
  obtain ⟨_,origin⟩ := answer_origin ok
  cases yes : (project g p).proves i j q with
  | false => rfl
  | true =>
    have present := origin.present ordinary yes
    rw [same g std p pt i j node,missing] at present
    contradiction

end Kernel.ReadProgram
