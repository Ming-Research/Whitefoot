import Whitefoot.OwnProofs.MemberReading
import Whitefoot.SecondCaseOwnership
import Fixtures.SecondCaseQuiet

/-!
# Realization of the second transcription

The patched rows implement the checked bodies with node-specific answers.
The loop can read a new offset at each access. No surviving holder names
that offset, and no waiting caller captures one. `QuietRun` gives the machine facts.
The running rows come separately from the outgoing stage.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture

private theorem static_ok : staticPremises secondCaseCells secondCasePr secondCaseProg = true := by
  decide +kernel

private theorem no_rebound : noReboundHolders secondCaseCells secondCasePr secondCaseProg = true := by
  decide +kernel

private theorem lawful : LawfulCells secondCaseCells :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ => ⟨fun _ h => h, fun _ _ _ _ h => h⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun _ h => False.elim (Bool.false_ne_true h), fun _ _ => ⟨rfl, rfl⟩, by decide,
    fun _ h => ⟨rfl, rfl⟩, fun _ => rfl⟩

private def plainTargets : Bool :=
  (List.range secondCaseProg.length).all fun fn =>
    match secondCaseProg[fn]? with
    | none => false
    | some b => (ins fn b).all fun entry =>
      match entry with
      | some a => a.holders.all fun g => (g.targets.all fun l => l.syms.isEmpty) && g.dependencies.isEmpty
      | none => true

private theorem plain : plainTargets = true := by decide +kernel

private theorem no_symbols {fn j : Nat} {b : Body String} {a : AState String}
    (hb : secondCaseProg[fn]? = some b) (ha : (ins fn b)[j]? = some (some a))
    {g : Holder String} (hg : g ∈ a.holders) : (∀ l ∈ g.targets, l.syms = []) ∧ g.dependencies = [] := by
  have h := plain
  unfold plainTargets at h
  have h1 := List.all_eq_true.mp h fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at h1
  have h2 := List.all_eq_true.mp h1 (some a) (List.mem_of_getElem? ha)
  have h3 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h2 g hg)
  exact ⟨fun l hl => List.isEmpty_iff.mp (List.all_eq_true.mp h3.1 l hl), List.isEmpty_iff.mp h3.2⟩

private theorem carry (fn j : Nat) (b : Body String) (a : AState String)
    (hb : secondCaseProg[fn]? = some b)
    (ha : (analyzeBody secondCaseCells (secondCasePr fn) b).pass.ins[j]? = some (some a))
    (v v' : Valuation) (store : Store) (rt : Root → Option String) (act : ActId) :
    CapturesCarried secondCaseCells (reboundAt b j) a v v' store act ∧
    HeaderLayouts secondCaseCells b (reboundAt b j) a v' store rt act := by
  constructor
  · intro g hg hinv
    refine ⟨fun hr _ => absurd hr (not_rebound_of_noReboundHolders no_rebound hb ha hg hinv), ?_⟩
    obtain ⟨targets, selectors⟩ := no_symbols hb (by rw [ins_eq fn b hb]; exact ha) hg
    intro _
    constructor
    · intro l hl i hi
      rw [targets l hl] at hi
      cases hi
    · intro d hd
      rw [selectors] at hd
      cases hd
  · intro g hg hinv hr
    exact absurd hr (not_rebound_of_noReboundHolders no_rebound hb ha hg hinv)

private theorem waiting {m : M} {t : StrandId} {st : Strand Pt} {f g : F} {rest : List F}
    (quiet : Quiet m) (ht : m.strand? t = some st) (hf : st.frames = f :: rest) (hg : g ∈ rest) :
    valuation m g = Sym.own := by
  have h := quiet.waiting st (mem_of_strand? ht) g (by rw [hf]; exact hg)
  unfold valuation
  rw [h]
  rfl

section
variable {env : Env} (passed : QuietRun env)
include passed

private theorem kept :
    CapturesKept secondCaseLowered env secondCaseCells secondCasePr secondCaseProg { node := some } valuation := by
  intro m m' src t t' st st' g g' reach _ ne hs ht _ ht' _
  rw [speakers_plain (fs := st.frames) (fun _ _ => rfl), speakers_plain (fs := st'.frames) (fun _ _ => rfl)]
  refine ⟨fun _ _ fn j b a _ hb ha => carry fn j b a hb ha _ _ _ _ _,
    fun _ _ _ _ _ _ fn j b a _ hb ha => carry fn j b a hb ha _ _ _ _ _, ?_⟩
  intro g0 rest g1 rest' hf hg hf' hg'
  cases src with
  | terminate => exact absurd rfl ne
  | host s =>
    -- No strand of these machines waits on the host.
    have live := ended_of_produce hs
    have none := produceStep_none (env := env) (readsEnv_free (passed.open_ m reach live).2.free s) live
    simp only [stepAt] at hs
    split at hs
    · rw [none] at hs
      cases hs
    · cases hs
  | strand s =>
    obtain ⟨x, quiet, same⟩ := passed.every m' (reach.tail (s := .strand s) hs)
    have ends : valuation m' g' = Sym.own := by
      rcases same with rfl | done
      · exact waiting quiet ht' hf' hg'
      · have captured := quiet.waiting st' (done.strands ▸ mem_of_strand? ht') g' (by rw [hf']; exact hg')
        have same : captures m' g' = captures x g' := by
          unfold captures readSyms
          rw [done.store]
        unfold valuation
        rw [same, captured]
        rfl
    rw [ends, waiting (passed.open_ m reach (ended_of_stepBy hs)).2 ht hf hg]

omit passed in
private theorem row_ok (rows : RunningRows env) {m : M} {s : StrandId} {st : Strand Pt} {f : F}
    (run : RunningFrame secondCaseLowered env m s st f) :
    frameRealizedB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some }
      (valuation m f) ins m st f = true ∧ noCreation (rowResult m st f) = true ∧
    frameFactsB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } ins m st f = true ∧
    rowHandlesHeld secondCaseLowered m st f = true := by
  have h := rows m s st f run
  simp only [rowB, Bool.and_eq_true] at h
  exact h

omit passed in
private theorem no_create (rows : RunningRows env) :
    CreationsWalkTheirType secondCaseLowered env secondCaseCells secondCaseProg { node := some } := by
  intro m s st f store evs k w v d n ⟨run, _⟩ h
  have hc := (row_ok rows run).2.1
  unfold rowResult at hc
  rw [h] at hc
  cases hc

omit passed in
private theorem no_statements {m : M} (q : Quiet m) {st : Strand Pt} (mem : st ∈ m.strands) :
    guardStateFit secondCaseCells secondCaseProg { node := some } m st = true ∧
      deliveredStateFit secondCaseCells secondCaseProg ({ node := some } : NodeMap Pt String).stateNode m st = true ∧
      beginCapture secondCaseLowered m st = none := by
  have absent := q.statement st mem
  have quiet := q.delivery st mem
  unfold noStatement at absent
  obtain ⟨noBegin, noWait⟩ := Bool.and_eq_true_iff.mp absent
  refine ⟨?_, ?_, Option.isNone_iff_eq_none.mp noBegin⟩
  · cases hp : st.pending <;> cases hm : st.mode <;> first | rfl | simp [guardStateFit, hp, hm] at noWait ⊢
  · unfold noDelivery at quiet
    unfold deliveredStateFit
    split
    · rename_i pending _
      simp [pending] at quiet
    · rfl

/-- No strand has an atomic statement, so every object one holds lives. -/
theorem statements_live : StatementObjectsLive (P := Pt) secondCaseLowered env := by
  intro m reach
  obtain ⟨x, q, rfl | done⟩ := passed.every m reach
  · exact (statementObjectsLiveB_iff _).mp q.live
  · have live := (statementObjectsLiveB_iff x).mp q.live
    intro st mem o held
    have same : m.obj? o = x.obj? o := by
      unfold Machine.obj?
      rw [done.objects]
    rw [done.strands] at mem
    rw [same]
    exact live st mem o held

/-- What a run passes of the shared states: no strand has a statement, and
each row was checked. -/
theorem facts (rows : RunningRows env) {m : M} (reach : Reaches secondCaseLowered env start m) :
    MachineFacts secondCaseLowered env secondCaseCells secondCasePr secondCaseProg { node := some } m := by
  have quiet := fun live => (passed.open_ m reach live).2
  refine ⟨statements_live passed m reach, fun s st f fn j run point => ?_,
    ⟨⟨fun live st mem => (no_statements (quiet live) mem).1, fun s st f fn j run point => ?_,
      fun live st mem => (no_statements (quiet live) mem).2.1⟩,
      fun live st mem f after o capture => ?_⟩,
    FrozenContentsFit.of_no_handles fun _ => rfl, fun live => handlesLiveB_iff.mp (quiet live).handles,
    fun _ _ _ run => (row_ok rows run).2.2.2, fun _ _ _ _ _ _ _ _ names => (Bool.false_ne_true names).elim, fun s st f fn j run point => ?_⟩
  · exact (frameFactsB_spec ins_eq point (row_ok rows run).2.2.1).1
  · exact (frameFactsB_spec ins_eq point (row_ok rows run).2.2.1).2.1
  · rw [(no_statements (quiet live) mem).2.2] at capture
    cases capture
  · exact (frameFactsB_spec ins_eq point (row_ok rows run).2.2.1).2.2

/-- No step takes a value of the environment. -/
private theorem host_fits :
    HostValuesFit secondCaseLowered env secondCaseCells secondCasePr secondCaseProg { node := some } valuation := by
  intro m s st f store evs ctl fn j b node' ⟨run, _⟩ live res _ _ _
  have quiet := readsEnv_free (passed.open_ m run.1 run.2.1).2.free s
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have no : ctl.readsEnv = false := by
    simpa [readsEnv, hend, hst, live, hmode, hpend, rowReadsEnv, hframes, res] using quiet
  cases ctl <;> first | rfl | simp [Control.readsEnv] at no

omit passed in
private theorem no_apart {fn j : Nat} {p q : RPlace String}
    (h : secondCasePr fn j (.apart p q) = true) : False := by
  have hd := secondCase_fromState fn j _ h
  unfold prOfStates at hd
  split at hd <;> simp [Query.toObligation, Query.translate, Query.toValues] at hd

theorem realizationOfRows (rows : RunningRows env) :
    RealizesProgram secondCaseLowered env secondCaseCells secondCasePr secondCaseProg { node := some } valuation := by
  have h := static_ok
  unfold staticPremises at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨rfl, fun _ => rfl⟩,
    .empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel),
    fun _ _ => ⟨fun _ _ _ _ _ run frames => frameRealizedB_spec ins_eq frames (row_ok rows run).1,
      fun _ _ _ _ _ _ _ _ _ yes => (no_apart yes).elim⟩,
    ⟨fun m _ => no_create rows m, fun m _ => host_fits passed m⟩, fun m m' src _ => kept passed m m' src,
    lawful⟩

end
end SecondCaseRuns.LoweredWalk
