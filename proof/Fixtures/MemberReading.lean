import Whitefoot.DescribeProof.Expressions.OperationShape
import Whitefoot.SafetyProof.FirstHomes
import Whitefoot.SafetyProof.FirstOperands
import Whitefoot.SafetyProof.LaunchTurn
import Whitefoot.SiteLaunches
import Fixtures.SafetyControls
import Fixtures.Review2358Evaluation

namespace Probe.MemberReading
open Kernel Kernel.SafetyControls

/-- The reader reports disjoint empty footprints even though the second
statement reads the binding the first statement initializes. -/
def wrong : Reader := { misreader with
  sites := fun _ => [{fn := "main", first := [0], count := 2}]
  views := fun _ _ => .run [{accesses := []}, {accesses := []}] }

theorem accepted : wrong.Accepts program := by
  have a := zeroDivision_accepted
  exact ⟨a.binds, a.records, a.modules, a.ownership, a.calls, a.complete, a.headers,
    a.requirements, a.states, a.contexts, a.certificates⟩

def env : Env := {overlap := fun _ _ => true}

def fails : Bool :=
  let c := wrong.code program
  let m := Machine.start c
  match stepBy c env m [] with
  | none => false
  | some b =>
    match b.strand? [1] with
    | none => false
    | some child =>
      match child.frames with
      | [f] =>
        let view := wrong.views program (Code.entry c)
        (match Code.rowAt c f.point f.act with
         | .read p _ =>
           (b.store.get? (child.reached p)).isNone &&
             ({kind := .read, place := child.reached p} : Access).admitted child.reach.holding
         | _ => false) &&
          view.permits (wrong.judges program) &&
          (match (wrong.judges program).obligations (view.member 1) with
           | .proved => true | _ => false) &&
          (match execRow child.reach (Code.rowAt c f.point f.act) b.store [] with
           | .stuck why => why == "a read of a place that does not exist, holds no value or does not admit it" | _ => false)
      | _ => false

theorem failsAtBirth : fails = true := by decide +kernel


/-- Running the writer first supplies the missing operand. It still
does not justify division by that operand. -/
def afterWriter : Bool :=
  let c := wrong.code program
  match stepBy c env (Machine.start c) [] with
  | none => false
  | some b =>
    match stepBy c env.solo b [0], b.strand? [1] with
    | some n, some child =>
      match child.frames with
      | [f] =>
        match Code.rowAt c f.point f.act with
        | .read p next =>
          match n.store.get? (child.reached p) with
          | some h =>
            match next h with
            | .outside why =>
              match execRow child.reach (Code.rowAt c f.point f.act) n.store [] with
              | .stuck cause => cause == why
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _, _ => false

theorem domainAfterWriter : afterWriter = true := by decide +kernel

theorem base : wrong.TrustedBase (fun _ => True) program env {} where
  entry := (trusted zeroDivision_checked empty_startFormed).entry
  host := {
    histories := fun _ _ => True.intro
    outcomes := by
      intro m s st f store evs fn args waits dest writes next sig ty written _ _ declared
      cases declared
    inputs := by
      intro m s st f store evs dest next ty _ _ typed
      cases typed
    status := by
      intro n h ends
      cases ends }
  supplied := by
    refine ⟨fun pt given => absurd rfl given, fun fn f found => ?_⟩
    have none_ : (none : Option (Fn String Unit)) = some f := found
    cases none_
  definitions := by
    intro m₀ m s₀ s st₀ st f₀ f fn sig ty written _ entry
    cases entry
  choice := by
    intro _ _ _ _ _ _ _ _ _
    exact (by decide +kernel : ((wrong.views program default).permits (wrong.judges program)) = true)

open Kernel.MemberEntry

theorem wrongSites :
    (wrong.code program).sites ≠ (siteCodeOf (wrong.code program).base).sites := by
  decide +kernel

theorem noReading {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel given program = .ok r) (complete : r.unread = []) :
    wrong.code program ≠ r.code := by
  intro same
  apply wrongSites
  rw [same, ← ReadProgram.derivedCode read complete]

/-- An initial instruction without a successful advance admits
only the empty prefix. -/
theorem onlyEntry {r : StrandReach} {initial row : Row SourcePt} {s t : Store} {events}
    (stopped : ∀ a added next u, ¬ RowAdvance r initial s a added next u)
    (path : RowPrefix r initial s row t events) : row = initial ∧ t = s := by
  induction path with
  | entry => exact ⟨rfl,rfl⟩
  | step _ move ih => rw [ih.1,ih.2] at move; exact (stopped _ _ _ _ move).elim

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {row : Row SourcePt}

theorem sameEntry (c : FirstCut w src start received env m b y k row)
    (stopped : ∀ a added next u, ¬ RowAdvance c.child.reach c.initial b.store a added next u)
    {other} (d : FirstCut w src start received env m b y k other) : other = c.initial := by
  have eq := Option.some.inj (d.lookup.symm.trans c.lookup)
  have frames := d.frames
  rw [eq, c.frames] at frames
  have path := d.path
  rw [eq, (List.cons.inj frames).1.symm] at path
  exact (onlyEntry stopped path).1

theorem missing (val : CutValuation w src start received env m b y k) (c : FirstCut w src start received env m b y k row)
    {p next} (initial : c.initial = .read p next) (empty : b.store.get? (c.child.reached p) = none)
    (allowed : ({kind := .read, place := c.child.reached p} : Access).admitted c.child.reach.holding = true) :
    ExpressionReading w src start received env m b y k val ∧
    MissAuthority w src start received env m b y k ∧
    WriteShapes w src start received env m b y k ∧
    ClaimHandles w src start received env m b y k ∧
    ¬ PrefixEvaluation w src start received env m b y k := by
  have stopped : ∀ a added next u, ¬ RowAdvance c.child.reach c.initial b.store a added next u := by
    rw [initial]
    intro a added next u move
    cases move with
    | read ha _ hg =>
      subst a
      cases empty.symm.trans hg
  have only : ∀ {r}, FirstCut w src start received env m b y k r → r = .read p next :=
    fun d => (sameEntry c stopped d).trans initial
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro why d
    cases only d
  · intro r d a value attempt _ miss
    rw [only d] at attempt
    cases attempt
    obtain ⟨child,found,_,holding,_,_,route⟩ := childAccess d.launch
    rw [d.post, c.lookup] at found
    cases Option.some.inj found
    have addr := route p
    change (newCopies d.cs (y,0)).find? (fun (cell, _) => cell.covers p) = none at miss
    rw [miss] at addr
    rw [addr, holding] at allowed
    change ({kind := .read, place := d.st.reached p} : Access).admitted d.st.reach.holding = true at allowed
    change StarterRight d.st {kind := .read, place := p}
    unfold StarterRight
    cases eq : (d.st.reached p).root <;>
      simp_all only [Access.admitted, List.contains_iff_mem, beq_self_eq_true, ↓reduceIte]
  · intro _ _ _ d
    cases only d
  · intro _ _ _ d
    cases only d
  · intro ok
    obtain ⟨t,evs,ctl,run⟩ := (Review2358.atCutIff c).mp ok
    change execRow _ c.initial _ _ = _ at run
    rw [initial, execRow] at run
    split at run <;> try contradiction
    all_goals simp_all [Strand.reached]

/-- All the physical obligations hold even at a literal domain
failure. The independent judgment must exclude it separately. -/
theorem outside (c : FirstCut w src start received env m b y k row)
    {why} (initial : c.initial = .outside why) :
    ReadOrigins w src start received env m b y k ∧
    MissAuthority w src start received env m b y k ∧
    WriteShapes w src start received env m b y k ∧
    ClaimHandles w src start received env m b y k ∧
    ¬ PrefixEvaluation w src start received env m b y k := by
  have stopped : ∀ a added next u, ¬ RowAdvance c.child.reach c.initial b.store a added next u := by
    rw [initial]
    intro _ _ _ _ move
    cases move
  have only : ∀ {r}, FirstCut w src start received env m b y k r → r = .outside why :=
    fun d => (sameEntry c stopped d).trans initial
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r d p act
    rw [only d] at act
    rcases act with ⟨_,eq⟩ | ⟨_,_,eq⟩ <;> cases eq
  · intro r d a value attempt
    rw [only d] at attempt
    cases attempt
  · intro _ _ _ d
    cases only d
  · intro _ _ _ d
    cases only d
  · intro ok
    obtain ⟨t,evs,ctl,run⟩ := (Review2358.atCutIff c).mp ok
    change execRow _ c.initial _ _ = _ at run
    rw [initial, execRow] at run
    cases run

/-- The model obligation for a syntactically total member is empty,
including when the machine would be stuck at a missing read. -/
theorem totalModels (val : CutValuation w src start received env m b y k)
    (total : ∀ r, ∀ d : FirstCut w src start received env m b y k r,
      ∀ s fn member, Indexed (R.code src) d.g.point s k.index fn member →
        (context (R.code src) s fn member).owesNothing = true) :
    OperandModels w src start received env m b y k val := by
  intro r d s fn member idx _ _ owed
  cases owed.symm.trans (total r d s fn member idx.index)

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.SafetyControls Kernel.MemberEntry

abbrev started := wrong.started program {} EntryStart.formed_empty
abbrev key : MemberKey := ⟨[],0,1,true⟩
def post := (stepBy started env (Machine.start started) []).getD (Machine.start started)

theorem took : stepBy started env (Machine.start started) [] = some post := by
  have h : (stepBy started env (Machine.start started) []).isSome = true := by decide +kernel
  unfold post
  cases e : stepBy started env (Machine.start started) [] with
  | none => rw [e] at h; cases h
  | some => rfl

theorem birth : MemberStart started env post [1] key post := by
  refine ⟨Machine.start started, [], .refl _, took, .refl _, ?_, ?_, rfl⟩
  · exact List.not_mem_nil
  · decide +kernel

theorem answer : (wrong.judges program).obligations
    ((viewsAt started (wrong.views program) post key.origin key.site).member key.index) = .proved := by
  rfl

/-- Every possible history ending at the tested birth needs no
pre-read, loop header, or ownership trail. -/
theorem prepared (w : Witness wrong) {y k} :
    LaunchPreparation w program {} EntryStart.formed_empty env post post y k := by
  apply prepareLaunch
  intro ms p j run last same st g es cs q L batch layers need
  obtain ⟨_,_,_,ready⟩ := L.running
  have all : post.strands.all (fun t => t.frames.all fun f => f.point.refs.isEmpty) = true := by
    decide +kernel
  have parent := List.all_eq_true.mp all _ (List.mem_of_find?_eq_some batch.batch.parent)
  have frames : st.frames.all (fun f => f.point.refs.isEmpty) = true := parent
  have refs := List.isEmpty_iff.mp (List.all_eq_true.mp frames g
    (by rw [ready.frames]; exact List.mem_cons_self))
  rcases need with ne | ⟨site, found, loop⟩
  · exact (ne refs).elim
  have mem := List.mem_of_find?_eq_some found
  have eq : site = ({fn := "main",first := [0],count := 2} : SourceSite) :=
    List.mem_singleton.mp mem
  subst site
  exact (loop rfl).elim

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.SafetyControls Kernel.MemberEntry

def clean (x : String) : Bool :=
  (copyPrefix :: temporaryStarts).all (fun w => !(x.startsWith w)) && !(namesOpened x)

theorem openToken {x : String} (h : clean x = true) : OpenName x := by
  obtain ⟨apart, bound⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun w mem pref => ?_, by simpa using bound⟩
  have off := List.all_eq_true.mp apart w mem
  simp [String.startsWith_string_iff.mpr pref] at off

theorem readerNames : ReaderNames (wrong.code program).base.params (wrong.code program).base.source where
  source := by
    have ok : (wrong.source program).fns.all (fun f => f.params.all clean &&
        f.body.all (fun s => s.tokens.all (fun t => clean t.text))) = true := by decide +kernel
    intro f mem
    obtain ⟨ps,stmts⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok f mem)
    exact ⟨fun x hx => openToken (List.all_eq_true.mp ps x hx),
      fun s hs t ht => openToken (List.all_eq_true.mp (List.all_eq_true.mp stmts s hs) t ht)⟩
  target := by intro _ _ _ h; cases h
  remaining := by intro _ _ _ _ _ h; cases h
  release := by
    intro pt act gone names e mem
    change e ∈ releasesOf firstCaseLive pt act gone at mem
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    change (!x.startsWith copyPrefix) = true
    rw [names x hx]; rfl

theorem past : PrefixInduction.Before started env (fun v => ¬ Race v.trace ∧ Prior v) post := by
  intro u v src reach step rest
  have lt := Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach step)
    (StrandSteps.taken_le (reach.tail step) rest)
  cases reach with
  | step _ n _ who first path =>
    have eq : n = post := by
      cases who with
      | terminate => cases first
      | host id => cases id <;> cases first
      | strand id =>
        cases id with
        | cons => cases first
        | nil =>
          change stepBy started env (Machine.start started) [] = some n at first
          unfold post
          rw [first]
          rfl
    subst n
    exact (Nat.not_le_of_lt lt (StrandSteps.taken_le ((Reaches.refl _).tail first) path)).elim
  | refl =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro r h got; cases got
    · intro h mem; cases mem
    · intro o ob found; cases found

theorem installed (w : Witness wrong) :
    ∃ row, Nonempty (FirstCut w program {} EntryStart.formed_empty env post post [1] key row) :=
  Review2358.installed (prepared w) accepted base readerNames past birth answer

def absent (st : Strand SourcePt) (f : Frame SourcePt) : Bool :=
  match Code.rowAt started f.point f.act with
  | .read p _ =>
    (post.store.get? (st.reached p)).isNone &&
      ({kind := .read, place := st.reached p} : Access).admitted st.reach.holding
  | _ => false

theorem separated (w : Witness wrong)
    (val : CutValuation w program {} EntryStart.formed_empty env post post [1] key) :
    ExpressionReading w program {} EntryStart.formed_empty env post post [1] key val ∧
    MissAuthority w program {} EntryStart.formed_empty env post post [1] key ∧
    WriteShapes w program {} EntryStart.formed_empty env post post [1] key ∧
    ClaimHandles w program {} EntryStart.formed_empty env post post [1] key ∧
    ¬ PrefixEvaluation w program {} EntryStart.formed_empty env post post [1] key := by
  obtain ⟨r,⟨c⟩⟩ := installed w
  have check : (post.strand? [1]).any (fun t => t.frames.head?.any (absent t)) = true := by
    decide +kernel
  rw [c.lookup, Option.any_some, c.frames] at check
  change absent c.child c.f = true at check
  unfold absent at check
  change (match c.initial with
    | .read p _ => (post.store.get? (c.child.reached p)).isNone &&
        ({kind := .read, place := c.child.reached p} : Access).admitted c.child.reach.holding
    | _ => false) = true at check
  cases e : c.initial <;> rw [e] at check <;> try cases check
  case read =>
    obtain ⟨empty,allowed⟩ := Bool.and_eq_true_iff.mp check
    exact missing val c e (Option.isNone_iff_eq_none.mp empty) allowed

#print axioms separated
end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.SafetyControls Kernel.MemberEntry

/-- This witness is data only. Its presence does not assert that
the supplied tables describe the records. -/
noncomputable def witness : Witness wrong where
  nodeOf := {node := fun _ => none}
  views := ⟨fun _ => "", fun _ n => n⟩
  inMember _ := none
  memberEnd _ := none
  keyOrigins := ⟨fun _ => [], fun _ _ _ _ _ => none⟩
  ownVal _ _ _ := 0
  callVal _ _ _ := 0
  targets _ _ _ := none
  variantOf _ _ := none
  okTag := 0
  errTag := 1
  types := ⟨fun _ => none, "Bool", fun _ _ _ => none, fun _ => none, fun _ _ => none⟩
  atLaunch := siteReading started env

theorem noEvaluation :
    ¬ PrefixEvaluation witness program {} EntryStart.formed_empty env post post [1] key :=
  (separated witness (fun _ _ _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩)).2.2.2.2

abbrev fabricated : SourceSite := {fn := "main", first := [0], count := 2}

theorem rejected :
    ((wrong.source program).fn? "main").any (fun fn =>
      (context (wrong.code program) fabricated fn (.statement [0] [1])).proved) = false := by
  decide +kernel

#print axioms noEvaluation
end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.SafetyControls Kernel.MemberEntry

theorem noJudgment {w : Witness wrong} {row}
    (c : FirstCut w program {} EntryStart.formed_empty env post post [1] key row)
    {s fn member} (h : c.Judged s fn member) : False := by
  have site : s = fabricated := List.mem_singleton.mp (List.mem_of_find?_eq_some h.index.here)
  subst s
  have atMember : some (SoloMember.statement [0] [1]) = some member := h.index.path
  cases Option.some.inj atMember
  have found : (wrong.source program).fn? "main" = some fn := h.index.fn
  have no := rejected
  rw [found, Option.any_some, h.proved] at no
  cases no

theorem modelsWithoutSuccess (val : CutValuation witness program {} EntryStart.formed_empty env post post [1] key) :
    OperandModels witness program {} EntryStart.formed_empty env post post [1] key val ∧
    ¬ PrefixEvaluation witness program {} EntryStart.formed_empty env post post [1] key := by
  refine ⟨?_,noEvaluation⟩
  intro _ c _ _ _ judged
  exact (noJudgment c judged).elim

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.SafetyControls Kernel.MemberEntry

/-- For the other statement the syntax reduces to one whole write.
Only the root and authority matter, even when the binding is vacant. -/
def singleWrite (t : Strand SourcePt) (f : Frame SourcePt) : Bool :=
  match Code.rowAt started f.point f.act with
  | .write p _ (.finish _) =>
    let q := t.reached p
    q.path.isEmpty && post.store.rootExists q.root &&
      ({kind := .write, place := q} : Access).admitted t.writes
  | _ => false

theorem oneCut {reach : StrandReach} {s t : Store} {events} {p v ctl} {row : Row SourcePt}
    (path : RowPrefix reach (.write p v (.finish ctl)) s row t events) :
    (row = .write p v (.finish ctl) ∧ t = s) ∨ row = .finish ctl := by
  induction path with
  | entry => exact .inl ⟨rfl,rfl⟩
  | step _ move ih =>
    rcases ih with ⟨eq,rfl⟩ | eq <;> rw [eq] at move <;> cases move
    exact .inr rfl

theorem writer (w : Witness wrong) :
    PrefixEvaluation w program {} EntryStart.formed_empty env post post [0] ⟨[],0,0,true⟩ := by
  intro row c more
  have check : (post.strand? [0]).any (fun t => t.frames.head?.any (singleWrite t)) = true := by
    decide +kernel
  rw [c.lookup, Option.any_some, c.frames] at check
  change singleWrite c.child c.f = true at check
  unfold singleWrite at check
  have path := c.path
  cases eq : Code.rowAt started c.f.point c.f.act <;> rw [eq] at check <;> try cases check
  case write p v next =>
    cases next <;> try cases check
    case finish ctl =>
      change RowPrefix c.child.reach (Code.rowAt started c.f.point c.f.act) _ _ _ _ at path
      rw [eq] at path
      obtain ⟨atWrite,store⟩ := (oneCut path).resolve_right (more ctl)
      change CutOperands _ _ _ _ _ row
      generalize c.t = t at store ⊢
      rw [store]
      obtain ⟨bounds,allowed⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨whole,live⟩ := Bool.and_eq_true_iff.mp bounds
      have empty := List.isEmpty_iff.mp whole
      suffices ∀ r, r = .write p v (.finish ctl) →
          CutOperands wrong program c.child c.f post.store r from this row atWrite
      rintro _ rfl
      refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,rfl⟩,allowed⟩,?_⟩
      · simp [Store.placeExists, empty, live]
      · cases v <;> simp [FitsWrite, Store.takesAt, Store.selectsEntry, empty]

theorem writerInstalled :
    ∃ row, Nonempty (FirstCut witness program {} EntryStart.formed_empty env post post [0] ⟨[],0,0,true⟩ row) := by
  have member : MemberStart started env post [0] ⟨[],0,0,true⟩ post :=
    ⟨Machine.start started, [], .refl _, took, .refl _, List.not_mem_nil, by decide +kernel, rfl⟩
  exact Review2358.installed (prepared witness) accepted base readerNames past member rfl

theorem writerSucceeds :
    ∃ row, ∃ c : FirstCut witness program {} EntryStart.formed_empty env post post [0] ⟨[],0,0,true⟩ row,
      ∃ t evs ctl, execRow c.child.reach c.initial post.store [] = .ok t evs ctl := by
  obtain ⟨row,⟨c⟩⟩ := writerInstalled
  exact ⟨row,c,(Review2358.atCutIff c).mp (writer witness)⟩

#print axioms writerSucceeds
end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}

/-- A local whole write needs no displaced value or history of reads. -/
example (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) {a : ActId} {x : String} {v next}
    (c : FirstCut w src start received env m b y k (.write (Place.binding a x) v next))
    (localAct : a = c.f.act) :
    CutOperands R src c.child c.f c.t (.write (Place.binding a x) v next) :=
  c.bindingWrite accepted rows formed ⟨x, .inl (congrArg (fun u => Place.binding u x) localAct)⟩

/-- A relocated binding uses the same member table as the selected frame.
The prefix may include earlier writes. -/
example (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) {a : ActId} {x : String} {v next}
    (c : FirstCut w src start received env m b y k (.write (Place.binding a x) v next))
    {member : MemberAt} (caller : c.f.point.caller = some (.member member))
    (home : a = member.home c.f.act x) :
    CutOperands R src c.child c.f c.t (.write (Place.binding a x) v next) :=
  c.bindingWrite accepted rows formed ⟨x, .inr ⟨member, caller, congrArg (fun u => Place.binding u x) home⟩⟩

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry

/-- A read or a marked or unmarked take can use the last assignment,
including a component reached through another name. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}
    {row} (c : FirstCut w src start received env m b y k row)
    {p x v next s pre a added t h} {d : Path}
    (useAt : (∃ cont, row = .read p cont) ∨ (∃ cont mark, row = .consume p cont mark))
    (before : RowPrefix c.child.reach c.initial b.store (.write x v next) s pre)
    (edit : RowAdvance c.child.reach (.write x v next) s a added next t)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses c.events).length)
    (dest : c.child.reached p = a.place.below d)
    (part : StorePut.descend (some v) d = some h)
    (apart : ∀ u ∈ (RowEvent.accesses c.events).drop ((RowEvent.accesses pre).length + 1),
      u.writes = true → u.place.overlaps (c.child.reached p) = false) :
    c.t.get? (c.child.reached p) = some h ∧ CutOperands R src c.child c.f c.t row :=
  c.useAfterWrite useAt before edit lt dest part apart

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- A starter carrying a range or saved references must have taken a
turn. No positive step count or prior mode is given. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run) :
    st.steps ≠ 0 ∧ ∃ n : Fin j, ∃ parent frame fs,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧
      (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) := by
  obtain ⟨n,parent,frame,fs,old,stack,turn,count,stable,_⟩ := starterTurn inputs run L need
  exact ⟨by rw [count]; exact Nat.succ_ne_zero _, n,parent,frame,fs,old,stack,turn,stable⟩

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- Include the finish cut, where the loop body can be empty. -/
theorem finishContext {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {e : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {given : ReadProgram.Given} {r : ReadProgram.Parallel} {ctl : Control SourcePt}
    (cut : FirstCut w src start received e m b y k (.finish ctl))
    (read : ReadProgram.readParallel given src = .ok r) (complete : r.unread = [])
    (same : R.code src = r.code)
    (permission : (R.views src cut.g.point).permits (R.judges src) = true →
      (r.views cut.g.point).permits r.judges = true) :
    ∃ s fn member, MemberEntry.Indexed r.code cut.g.point s k.index fn member ∧
      (context r.code s fn member).proved = true := by
  obtain ⟨s,fn,member,idx,ok⟩ := cut.birthContext read complete same permission
  exact ⟨s,fn,member,idx,ok⟩

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- Apply the two source proofs at one launch. Only the host finish
still needs a control supplier. The evaluation premises are explicit. -/
theorem committedOrigins (w : Witness R)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (history : BeforeLaunch w src start received env m b y k)
    {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel given src = .ok r) (complete : r.unread = [])
    (same : R.code src = r.code)
    (permission : ∀ row, ∀ c : FirstCut w src start received env m b y k row,
      (R.views src c.g.point).permits (R.judges src) = true →
      (r.views c.g.point).permits r.judges = true)
    {val : CutValuation w src start received env m b y k} (expressions : ExpressionReading w src start received env m b y k val)
    (models : OperandModels w src start received env m b y k val)
    (sources : ReadOrigins w src start received env m b y k)
    (authority : MissAuthority w src start received env m b y k)
    (writes : WriteShapes w src start received env m b y k)
    (claims : ClaimHandles w src start received env m b y k)
    (rows : RowPremises w src env start received)
    (host : HostAtFinish w src start received env m b y k)
    (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (stay : MembersStayInRegion (R.code src))
    (calls : CallsDeclareWaits (R.code src).base.params (R.code src).base.source = true)
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (formed : SitesFormed (R.code src))
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved) :
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        SourceBatch (R.started src start received) (ms j) b st g es cs q ∧
        BirthValues w src start received run L ∧
        ∃ child f n, b.strand? y = some child ∧ child.frames = [f] ∧ f.act = (y,0) ∧
          es[k.index]?.map Prod.fst = some f.point ∧ stepBy (R.started src start received) env.solo b y = some n ∧
          ∃ t evs ctl raw effects,
            Executed (R.started src start received) env b n child f t evs ctl raw effects ∧
            stepStrand (R.started src start received) env.solo b y = .next raw effects ∧
            ∀ i e a, b.trace.size ≤ i → n.trace[i]? = some e → e.kind = .access a →
              e.strand = y ∧ e.origin = y ∧
              (accessesOf (stepEvents b n))[ordinal b n i]? = some a ∧
              (RowCause child.reach (Code.rowAt (R.started src start received) f.point f.act)
                b.store evs (ordinal b n i) a ∨
                ((RowEvent.accesses evs).length ≤ ordinal b n i ∧
                  ControlCause env.solo (b.afterRow child.id t evs) raw (tick child) f ctl
                    (ordinal b n i - (RowEvent.accesses evs).length) a)) := by
  obtain ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,values,child,f,n,lookup,frames,
      act,point,first⟩ :=
    sourceFirstFromCuts w decls agree history read complete same permission expressions models
      sources authority writes claims (enclosingHomes w accepted rows formed) host accepted base
      names past birth texts stay calls tells formed members proved
  obtain ⟨t,evs,ctl,raw,effects,exec,next⟩ := first.executed
  exact ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,values,child,f,n,lookup,frames,
    act,point,first.committed,t,evs,ctl,raw,effects,exec,next,
    fun _ _ _ fresh seen kind => first.originAt exec fresh seen kind⟩

#print axioms committedOrigins
end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.DescribeProof Kernel.DescribeProof.RootTypes

theorem selectedHost {code : SiteCode} {pt : SourcePt} {w : MemberAt}
    {act : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent}
    {f : SourceFn} {pi : PosInfo} {fn args dest ps q}
    (plain : code.siteAt pt = none) (member : pt.caller = some (.member w))
    (inside : code.hasMember w = true) (phase : pt.phase = 0)
    (found : code.base.source.fn? pt.fn = some f) (atPos : posInfo f pt.pos = some pi)
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (outside : pi.stmt.prod ≠ "value_match")
    (path : RowPrefix reach (code.rowAt pt act) s (.finish (.host fn args false dest ps q)) t events) :
    ∃ offset target writes, HostSite code.base.params code.base.source pt offset target ∧
      code.base.params.target pt.fn offset = some target ∧
      target.kind = .host fn writes false ∧ target.waits = false := by
  obtain ⟨offset,target,writes,site,kind,waits⟩ :=
    memberHostSite plain member inside phase found atPos one outside path
  exact ⟨offset,target,writes,site,site.lookup,kind,waits⟩

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.CallProof Kernel.DescribeProof.RootTypes

/-- The host operand supplier gets the resolved syntax and both
declarations. No phase, target name or destination lookup is supplied. -/
theorem hostFromCut {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {env : Env} {m b : Machine SourcePt}
    {y : StrandId} {k : MemberKey} {fn args dest ps q}
    (c : FirstCut w src start received env m b y k (.finish (.host fn args false dest ps q)))
    (formed : SitesFormed (R.code src))
    (shape : ∀ f pi, (R.source src).fn? c.f.point.fn = some f →
      posInfo f c.f.point.pos = some pi →
      (pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1) ∧
        pi.stmt.prod ≠ "value_match")
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (provide : ∀ i target writes, HostSite (R.params src) (R.source src) c.f.point i target →
      target.kind = .host fn writes false → target.waits = false →
      ∀ sig ty written d, R.declaration src target.name = some (sig,ty,written) →
        (R.stateParams src).declared target.name = some d →
        DeclarationAgrees R src target sig ty written d →
        ∃ params targets, HostPassed (R.setting src) sig args ps params targets ∧
          HostSlots (R.setting src) c.child (c.child.reached dest) ty targets c.t) :
    CutOperands R src c.child c.f c.t (.finish (.host fn args false dest ps q)) := by
  obtain ⟨i,target,writes,site,kind,waits⟩ := c.hostSite formed shape
  exact c.edge.hostOperands c.lookup c.frames c.path decls agree site.lookup kind
    (provide i target writes site kind waits)

#print axioms hostFromCut
end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.StateProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart}
  {received : start.Formed} {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
  {row : Row SourcePt} {ctx : MemberCtx}

theorem plainAtCut (c : FirstCut w src start received env m b y k row)
    {val : CutValuation w src start received env m b y k} (d : OperationInput ctx)
    (args : c.argumentsAt val d) (ok : ctx.proved = true)
    (laws : StateLaws (siteStateSetting ctx.src)) (wf : d.here.WellFormed = true)
    {a : ArrivalAt (siteStateSetting ctx.src)}
    (cover : CoversUnder _ d.here a (val _ c d.point)) (fold : StoresFold a)
    (plain : ∀ f ∈ (d.here.bindOperands d.args).1.facts, rowFamily f = none) :
    d.raw.op.domainAt d.raw.targs d.ws ≠ some false :=
  d.localDomain (v := val _ c d.point)
    (fun _ => ⟨laws, SoloMember.Instances.ofPlain plain, wf, a, cover, fold⟩) args.1 ok

theorem selectedAtCut (c : FirstCut w src start received env m b y k row)
    {val : CutValuation w src start received env m b y k} (d : OperationInput ctx)
    (args : c.argumentsAt val d) (ok : ctx.proved = true)
    (laws : StateLaws (siteStateSetting ctx.src)) (wf : d.here.WellFormed = true)
    {a : ArrivalAt (siteStateSetting ctx.src)}
    (cover : CoversUnder _ d.here a (val _ c d.point)) (fold : StoresFold a)
    (selected : let s := (d.here.bindOperands d.args).1
      ∀ o t, rowProblem s o = some t → t ≠ s → ∀ fr v, ModelsUnder (siteStateSetting ctx.src) s fr v →
        FactsHold (siteStateSetting ctx.src) t v fr.entry fr.now fr.history) :
    d.raw.op.domainAt d.raw.targs d.ws ≠ some false :=
  d.localDomain (v := val _ c d.point)
    (fun _ => ⟨laws, selected, wf, a, cover, fold⟩) args.1 ok

end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- A counted launch follows its own guard and a run its own reference
reads. The client gives no earlier turn, frame, phase or transfer. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) {site : SourceSite}
    (atSite : code.code.siteAt g.point = some site) :
    (site.form = .run → Preparation code env ms j st g) ∧
    (site.form ≠ .run → ∃ n : Fin j, ∃ parent frame fs events,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      frame.point.fn = site.fn ∧ frame.point.pos = site.first ∧ frame.point.phase = 2 ∧
      execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
        .ok (ms n.val).store events (.goto g.point)) := by
  refine ⟨SavedTurn.runPreparation inputs run L atSite, fun loop => ?_⟩
  obtain ⟨n, parent, frame, fs, events, look, stack, _, _, _, _, name, pos, phase, _, ran⟩ :=
    SavedTurn.guardBefore inputs run L atSite loop
  exact ⟨n, parent, frame, fs, events, look, stack, name, pos, phase, ran⟩

/-- `BeforeLaunch` for every launch at this edge, with no recorded read,
header or separation of the loop's binder among the inputs. -/
theorem historyFromRun {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} (w : Witness R)
    {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (rest : ∀ ms p j st g es cs q, ms p = m → ms (j+1) = b →
      ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
      StarterRows w src (R.started src start received) env ms j st ∧
      (∀ x v prior rest, g.point.refs = prior ++ (x,v)::rest → x ∉ rest.map Prod.fst →
        ∀ c a place, Uses w src (es[k.index]'L.index).1 c a place x → ∀ ts, v.targets = some ts →
        ∃ root i, (ms j).store.rootExists root = true ∧
          ∀ h, a.holders.find? (·.name == x) = some h →
          ∀ n r, ReadAt (R.started src start received) env ms j st g x v n r → ∃ bound,
            Copies (R.started src start received) env ms root x v ts i bound n r ∧
            Trail w src (R.started src start received) env ms j root ts v i bound h (ms j).trace a)) :
    BeforeLaunch w src start received env m b y k := by
  intro ms p j run last post st g es cs q L _ _ _
  obtain ⟨typed, trail⟩ := rest ms p j st g es cs q last post L
  exact starterHistory w (CalleeRows.inputs rows accepted.contexts formed) run L reads names rows.typed typed trail

#print axioms historyFromRun
end Probe.MemberReading

namespace Probe.MemberReading
open Kernel Kernel.MemberEntry Kernel.StateProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart}
  {received : start.Formed} {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
  {row : Row SourcePt}

/-- The bounds of a page at any cut whose operand has a value. The row after
the cut is arbitrary, so the page may still fail to form in the machine. -/
theorem pageAtCut (c : FirstCut w src start received env m b y k row)
    {val : CutValuation w src start received env m b y k}
    (reading : RangeReading w src start received env m b y k val)
    {s : SourceSite} {fn : SourceFn} {member : SoloMember} (judged : c.Judged s fn member)
    {form : RangeForm} {node : Tree} {x : Owned}
    (listed : (c.f.point.pos, node) ∈ (context (R.code src) s fn member).nodes)
    (forms : c.formsRange (context (R.code src) s fn member) form node [x]) :
    ∃ d : RangeInput (context (R.code src) s fn member), ∃ i,
      (d.selector = .page i ∨ d.selector = .segment i) ∧ judgeRange rowDerives d.here d.root d.path d.selector = [] ∧
      OperandHolds (siteStateSetting (context (R.code src) s fn member).src) d.here (val _ c d.point) i (.owned x) := by
  obtain ⟨d, at_, _, values⟩ := reading _ c s fn member judged form node [x] listed forms
  have size := d.len
  have clean := d.judged judged.proved
  obtain ⟨held, _, _, selects, _⟩ := at_
  rw [values] at size held
  cases form with
  | descriptor dsc q =>
    obtain ⟨i, eq⟩ := selects
    have sel : d.selector = .page i ∨ d.selector = .segment i := by
      rw [eq] at size ⊢
      generalize dsc.selector = chosen at size ⊢
      cases chosen with
      | segment => exact .inr rfl
      | all => cases size
      | page => exact .inl rfl
    refine ⟨d, i, sel, clean, held i x ?_⟩
    rcases sel with sel | sel <;> rw [sel] <;> exact List.mem_cons_self
  | run sub base =>
    obtain ⟨_, _, _, _, eq⟩ := selects
    rw [eq] at size
    cases size

/-- A run whose endpoints are in the wrong order stops in the machine, with
both its operands evaluated, and has no clean judgment without a length. -/
example : RangeForm.row (Q := SourcePt) (.run none (.owned .unit))
    [.owned (.int 64 false 2), .owned (.int 64 false 1)] (fun _ => .finish (.ret [])) =
      .outside "a run whose lower endpoint is past its upper one" := rfl

/-- The whole of a segmented storage reads its descriptor with no operand. -/
example (d : DescriptorBorrow) (q : KeyedPlace) (k : Held → Row SourcePt) :
    RangeForm.row (.descriptor d q) [] k = withDescriptor d q (.owned (.int 64 false 0)) k := rfl

#print axioms pageAtCut
end Probe.MemberReading
