module

public import Whitefoot.DescribeProof.Returns.Interval
public import Whitefoot.DescribeProof.Returns.Listed
public import Whitefoot.DescribeProof.Returns.Selection

/-!
# Writes listed for the source function that actually ran

Use the boundary recovered from the returning frame. The source entry
determines both the agreement of the two rows and the captures checked
when the arguments were passed.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof CallProof

theorem SourceInterval.listed {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {p j last : Nat} {s : StrandId} {under : Strand SourcePt}
    {k : Frame SourcePt} {initial : ActId} {store : Store} {passed : List (String × Held)}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    {entry : SourcePt} {fn : SourceFn} {sig : EntrySig (R.setting src)}
    (I : SourceInterval w src env start received ms p j last s under k initial info.callee store passed)
    (h : DescribePremises w permits src env start received)
    (mem : fn ∈ (R.source src).fns) (point : entry = entryOf fn) (callee : info.callee = fn.name)
    (entrySig : (R.stateParams src).entry fn = some sig)
    (declared : CallEdges.Given (R.stateParams src) before info)
    (gives : ArgumentsPassed R src st before info a inputs store entry passed a1 args)
    (well : (st.applyAll before).WellFormed = true) (formed : info.formedIn (st.applyAll before) = true)
    {v : SValuation} (hv : args v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (values : ReturnArgs (R.setting src) (st.applyAll before) info v (parameters initial info passed))
    (one : let S := st.applyAll before
      ∀ w ∈ callWrites (R.setting src) info S.canon, ∃ t qs, StateProof.CallWrites.chosenTargets S v w = [t] ∧
        rowPlaces (R.setting src) S v a1.store w.1 t w.2 = some qs)
    (reads : letI := R.bodyTypes src
      EntryReadings (R.started src start received) env (R.functions src) (w.realization src) (ms (j + 1)) initial
        sig (parameters initial info passed)) :
    letI := R.bodyTypes src
    ListedAt (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
      (ms (j + 1)) initial d ∧ ParentsThere (ms (j + 1)).store d) ∧
      KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x) (st.applyAll before) info a1 v := by
  letI := R.bodyTypes src
  obtain ⟨i, f, b, cb, id, node, ⟨y, first, _, entryRun, act, entryNode⟩, layout, bindings⟩ := I.declaration
  obtain ⟨_, _, _, begins⟩ := I.begins
  have ofFn : boundaryOf (R.functions src) fn.name = some f.boundary := by
    simp only [← callee, boundaryOf, node.fn, Option.map_some]
  obtain ⟨tyOf, reading⟩ := h.callsRead
  obtain ⟨sig', found, agree, _⟩ := stateCallsAgree h.reads reading mem ofFn
  rw [Option.some.inj (found.symm.trans entrySig), ← callee] at agree
  obtain ⟨_, found, name, _⟩ := h.reads.entry fn mem
  rw [Option.some.inj (found.symm.trans entrySig)] at name
  have entered := EntryRows.entered_signature h.accepts h.reads mem entrySig declared callee
  have body : (R.setting src).rowOp info.callee = none := by rw [callee, h.reads.rows.source fn mem]
  have signature : R.SignatureOf src entry info.callee sig := .inl ⟨fn, mem, point, callee.symm, entrySig⟩
  subst initial
  have copies := copies_bound bindings I.stored (fun x v arg q hq => (I.roots x v arg q hq).2)
  exact listed_at I.facts begins (Nat.lt_succ_self j) (Nat.succ_le_of_lt (Nat.lt_trans I.after I.bound))
    entryRun entryNode
    (KeptRoot s under.holding k.act) body well formed values one
    (name.trans callee.symm) entered.formed entered.same agree layout bindings copies
    (at_entry (info := info) (passed := passed) first.act).2
    (passed_capture gives signature hv cov) reads

end Kernel.DescribeProof.Returns
