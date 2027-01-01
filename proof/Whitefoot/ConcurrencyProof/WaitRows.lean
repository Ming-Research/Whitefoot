module

public import Whitefoot.ConcurrencyProof.WaitEntries

/-! # Waiting controls of the source's own rows

A waiting call or an atomic entry has a reason in the current statement.
A whole-function join or a tail transfer needs a returning statement.
Binding joins are identified separately by the phase invariant. -/

@[expose] public section


namespace Kernel.WaitCalls

open DescribeProof DescribeProof.EntryCalls OwedJoins

variable {prm : RowParams} {src : Source} {f : SourceFn} {p : SourcePt} {s : Tree}

def Explained (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s : Tree) :
    Control SourcePt → Prop
  | .call entry .. => entry.caller = none ∧
      ((src.fn? entry.fn).any (·.waits) = true → Reason prm src f p.pos)
  | .start .. | .atomicBegin .. | .endExecution .. => Reason prm src f p.pos
  | .host _ _ waits .. => waits = true → Reason prm src f p.pos
  | .join .. | .tail .. => ReturnsAt s
  | .close .. | .input .. | .overlap .. => False
  | _ => True

private theorem carried_return {scope : List (String × String)} {t : Tree}
    (carries : SourceStarts.Carries scope s.stmt t) (can : CanReturn t) : ReturnsAt s := by
  rcases can with kind | ⟨kind, rhs⟩
  · exact .inl (carries.prod.symm.trans kind)
  · obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp rhs
    have prod : r.prod = "propagate_let_rhs" := by simpa using List.find?_some found
    have let_ := carries.prod.symm.trans kind
    have here := carries.right let_ (List.mem_of_find?_eq_some found)
    rw [prod] at here
    exact .inr ⟨let_, here⟩

private theorem explained_stmt {t : Tree} {scope : List (String × String)} {ph : Nat}
    (calls : CallsDeclareWaits prm src = true) (texts : ReaderTexts prm src)
    (hf : f ∈ src.fns) (at' : stmtAt f.body p.pos = some s) (fits : Fits f.body p.pos p.phase)
    (carries : SourceStarts.Carries scope s.stmt t) (phase : ph = 14 → p.phase = 14)
    (ctl : Control SourcePt) (h : Called prm src f f.name ph t ctl) : Explained prm src f p s ctl := by
  have own : ∀ {e}, RowCall t e → Occurs s e := fun {_} call {_} kids => rowCall_own carries call kids
  cases ctl with
  | call entry _ _ _ =>
    obtain ⟨e, call | guard, enters⟩ := h
    rotate_left
    · exact ⟨(entry_plain texts enters).1, fun _ => ⟨s, at', .inl (carries.prod.symm.trans guard.2.1)⟩⟩
    have why := entry_reason texts at' (own call) enters
    exact ⟨why.1, fun w => why.2.2 (.inr w)⟩
  | start entry _ _ _ _ =>
    obtain ⟨e, start, enters⟩ := h
    exact (entry_reason texts at' (own start.call) enters).2.2 (.inl rfl)
  | host _ _ waits _ _ _ =>
    obtain ⟨e, call | guard, host⟩ := h
    rotate_left
    · exact fun _ => ⟨s, at', .inl (carries.prod.symm.trans guard.2.1)⟩
    intro w
    subst waits
    exact host_reason calls hf at' (own call) host
  | endExecution _ _ _ _ =>
    obtain ⟨e, call | guard, host⟩ := h
    rotate_left
    · exact ⟨s, at', .inl (carries.prod.symm.trans guard.2.1)⟩
    exact host_reason calls hf at' (own call) host
  | atomicBegin _ _ _ => exact ⟨s, at', .inl (carries.prod.symm.trans h)⟩
  | join _ =>
    rcases h with joined | can
    · exact (fits.whole (phase joined)).2 s at'
    · exact carried_return carries can
  | tail _ _ _ =>
    obtain ⟨_, kind, _⟩ := h
    exact carried_return carries (.inl kind)
  | close _ _ _ | input _ _ | overlap _ _ _ => exact h.elim
  | _ => exact True.intro

theorem explained_source {act : ActId} (calls : CallsDeclareWaits prm src = true)
    (texts : ReaderTexts prm src) (caller : p.caller = none) (fn : src.fn? p.fn = some f)
    (at' : stmtAt f.body p.pos = some s) (fits : Fits f.body p.pos p.phase) :
    RowFinishes (Explained prm src f p s) (sourceRowOf prm src posInfo p act) := by
  have named : p.fn = f.name := (show f.name = p.fn by simpa using List.find?_some fn).symm
  have hf : f ∈ src.fns := List.mem_of_find?_eq_some fn
  obtain ⟨pi, info, st⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s.stmt := by
    unfold posInfo
    rw [at']
    exact ⟨_, rfl, rfl⟩
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn, info]
  cases stage : listStage? prm src p.fn pi.stmt p.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    rw [st] at stage
    obtain ⟨_, rfl, _⟩ := stage_facts stage
    have own : ∀ {e}, listedExpr pi.scope (s.stmt.kids.filter (·.prod == "expr")) i second = some e →
        Occurs s e := fun {_} listed {_} kids => listed_own listed kids
    refine listRow_called.mono fun ctl h => ?_
    rw [named] at h
    cases ctl with
    | call entry _ _ _ =>
      obtain ⟨e, listed, enters, _⟩ := h
      have why := entry_reason texts at' (own listed) enters
      exact ⟨why.1, fun w => why.2.2 (.inr w)⟩
    | host _ _ waits _ _ _ =>
      obtain ⟨e, listed, host, _⟩ := h
      intro w
      subst waits
      exact host_reason calls hf at' (own listed) host
    | endExecution _ _ _ _ =>
      obtain ⟨e, listed, host⟩ := h
      exact host_reason calls hf at' (own listed) host
    | start _ _ _ _ _ | tail _ _ _ | join _ | atomicBegin _ _ _ | close _ _ _ | input _ _ | overlap _ _ _ => exact h.elim
    | _ => exact True.intro
  | none =>
    dsimp only
    have statement : ∀ {pt : SourcePt} {i : PosInfo}, pt.fn = p.fn →
        SourceStarts.Carries pi.scope s.stmt i.stmt → (pt.phase = 14 → p.phase = 14) →
        RowFinishes (Explained prm src f p s) (stmtRow (fun q _ => q) prm src posInfo pt act f i) := by
      intro pt i same carries phase
      refine stmtRow_called.mono fun ctl h => ?_
      rw [same, named] at h
      exact explained_stmt calls texts hf at' fits carries phase ctl h
    cases moved : partMove? pi.scope pi.stmt with
    | none => exact statement rfl (.inl st) id
    | some m =>
      dsimp only
      split
      · exact holdRow_scope fun _ => True.intro
      · rw [st] at moved
        refine statement rfl (.inr ⟨m, moved, rfl⟩) ?_
        change (if p.phase = afterPartMove then 0 else p.phase) = 14 → p.phase = 14
        split <;> omega

end Kernel.WaitCalls
