module

public import Whitefoot.DescribeProof.CalleeEnds.Transport
public import Whitefoot.DescribeProof.EntryArrivals

/-!
# The arguments in the two return frames (part L8, #2189)

The frame the caller retains can use different roots from those of the
entries witnessing argument passing. Both hold the contents of the same
operands. At the callee's end, the entry store still gives those contents.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FramesAlike ClauseReads StateProof

theorem arguments_mem {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params actual : List (RootEntry σ.toRelSetting)} {passed : List (String × Held)}
    (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (other : ReturnArgs σ st info v actual) (mem : ∀ e ∈ actual, (e.name, e.held) ∈ passed) :
    ∀ e ∈ params, (e.name, e.held) ∈ passed := by
  intro e he
  have listed : (e.name, e.ty) ∈ actual.map (fun d => (d.name, d.ty)) := by
    rw [other.1, ← args.1]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨d, hd, eq⟩ := List.mem_map.1 listed
  have name := (Prod.mk.inj eq).1
  obtain ⟨x, hx⟩ := (EntryFrame.given formed args).2 e he
  obtain ⟨y, hy⟩ := (EntryFrame.given formed other).2 d hd
  have same := hy.passed
  rw [name, hx.passed] at same
  cases same
  have held := Option.some.inj (hx.content.symm.trans hy.content)
  rw [held, ← name]
  exact mem d hd

variable {R : Reader} {src : SourceProgram} {info : CallInfo (R.setting src)}
  {params : List (RootEntry (R.setting src).toRelSetting)} {sig : EntrySig (R.setting src)}
  {v : SValuation} {act : ActId} {a a1 a2 : ArrivalAt (R.setting src)}
  {m : Machine SourcePt} {fnName : String} {finish store : Store} {view : (R.setting src).History} {passed : List (String × Held)}

theorem entry_agrees {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {prior : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop} {entry : SourcePt}
    (given : ArgumentsPassed R src st before info prior inputs store entry passed a1 values)
    (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (formed : info.argumentsFormed (st.applyAll before) = true)
    (args : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (signed : R.SignatureOf src entry info.callee sig) (bound : EntryRows.Bound m store act passed) :
    ∀ e ∈ params, HeldAgree m.store a1.store e.held := by
  intro e he p hp
  obtain ⟨y, one⟩ := (EntryFrame.given formed args).2 e he
  rcases one.kind with ⟨_, w, owned⟩ | ⟨refers, refs, _⟩
  · rw [owned] at hp
    cases hp
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers
  obtain ⟨_, typed, kept⟩ := given.references v hv cover e.name y e.held e.ty rty refs one.content one.type referent
  obtain ⟨q, captured⟩ := typed sig signed
  obtain ⟨_, here⟩ := EntryFrame.captured_present captured p hp
  exact ((kept p hp).trans (bound.kept here)).symm

theorem exit_frame {f : SourceFn} (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (entry : (R.stateParams src).entry f = some sig) (entered : EntryFrame.Entered sig info)
    (contract : info.contract = sig.contract)
    {caller st : State (R.setting src)} {w : SValuation} (args : ReturnArgs (R.setting src) caller info w params)
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ passed) (bound : EntryRows.Bound m store act passed)
    {n : Machine SourcePt} {later : List (Machine SourcePt)} {s : StrandId} {h : Frame SourcePt}
    (own : h.readAct = act) (endReads : R.EndReadsIn src act fnName a (R.reading src n later s h) finish view)
    (first : a.entry = m.store) {start : SPt} (into : SymCode.into (R.symbolic src) start = .entry sig)
    (fn : start.fn = fnName) {r : String} {result : RootEntry (R.setting src).toRelSetting}
    (named : result.name = info.contract.result) (content : contentIn (evalAll (R.setting src) v st) (st.canon r) =
      some result.held) (ty : st.tyOf (st.canon r) = some result.ty)
    (typed : typedHeld (R.setting src) result.held result.ty = true) :
    ExitReturnFrame (R.setting src) sig st r a v params result := by
  refine ⟨args.1.trans entered.params.symm, fun e he => ?_, fun e he => (args.2.2 e he).1,
    named.trans (congrArg Contract.result contract), content, ty, typed⟩
  obtain ⟨flag, listed⟩ := entered.listed args he
  have param : e.name ∈ sig.params.map (·.1) := List.mem_map.2 ⟨_, listed, rfl⟩
  obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
  cases Option.some.inj (entry.symm.trans entry')
  have plain := (reads.parameters f hf e.name (names ▸ param)).1
  refine ⟨Place.binding act e.name, ?_, ?_⟩
  · rw [(endReads.2 start sig into fn e.name param).1]
    unfold Reader.reading arrivalRead
    simp only [own, EntryRows.parameter_place plain]
  · rw [first, bound.stored]
    exact bindArgs_lookup store act passed bound.distinct (mem e he)

theorem body_agrees {caller : State (R.setting src)} (formed : info.formedIn caller = true)
    (entered : EntryFrame.Entered sig info) (args : ReturnArgs (R.setting src) caller info v params)
    {n : Machine SourcePt} {later : List (Machine SourcePt)} {s : StrandId} {h : Frame SourcePt}
    (endReads : R.EndReadsIn src act fnName a (R.reading src n later s h) finish view)
    {start : SPt} (into : SymCode.into (R.symbolic src) start = .entry sig) (fn : start.fn = fnName)
    {st : State (R.setting src)} {w : SValuation} {r : String} {result : RootEntry (R.setting src).toRelSetting}
    (frame : ExitReturnFrame (R.setting src) sig st r a w params result)
    (atEntry : ParametersAtEntry act params)
    (old : ∀ e ∈ params, HeldAgree a.entry a1.store e.held)
    (history : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true →
      a2.history = view)
    (now : ∀ e ∈ params, info.readsThrough e.name → HeldAgree a2.store finish e.held) :
    ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true → info.readsThrough e.name →
      (R.setting src).refValid a.history e.root = (R.setting src).refValid a2.history e.root ∧
      HeldAgree a.entry a1.store e.held ∧ HeldAgree a.store a2.store e.held := by
  intro e he refers through
  have plain := (parameter_held formed args he).2 refers
  obtain ⟨_, listed⟩ := entered.listed args he
  obtain ⟨p, placed, held⟩ := frame.2.1 e he
  obtain ⟨same, valid⟩ := (endReads.2 start sig into fn e.name (List.mem_map.2 ⟨_, listed, rfl⟩)).2
    p e.held placed held plain
  refine ⟨?_, old e he, fun q hq => (same q hq).trans (now e he through q hq).symm⟩
  rw [history e he refers, atEntry e he plain]
  exact valid

theorem joined_no_reference {σ : StateSetting} {info : CallInfo σ} {st : State σ}
    {params : List (RootEntry σ.toRelSetting)} {v : SValuation}
    (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params) (none_ : info.refs = []) :
    ∀ e ∈ params, (σ.referent e.ty).isSome ≠ true := by
  intro e he refers
  obtain ⟨_, one⟩ := (EntryFrame.given formed args).2 e he
  rcases one.kind with ⟨plain, _⟩ | ⟨_, refs, _⟩
  · rw [plain] at refers
    cases refers
  · rw [none_] at refs
    cases refs

end Kernel.DescribeProof.CalleeEnds
