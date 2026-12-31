module

public import Whitefoot.ConcurrencyProof.WaitRows
public import Whitefoot.ConcurrencyProof.SourceJoins

/-! # Rows at points with no waiting reason

In an ordinary function the declaration rules out whole-function starts.
In a member's own activation there may be starts before the site, but no
return from the enclosing function. Either fact excludes a whole join. -/

@[expose] public section


namespace Kernel.WaitCalls

open SourceJoins OwedJoins

variable {c : SiteCode} {p : SourcePt} {act : ActId} {f : SourceFn} {ty : SourceTyping}
  {prm : RowParams} {src : Source} {pos : SPos} {s : Tree}

theorem start_reason (at' : stmtAt f.body pos = some s)
    (start : spawnBinding? s ≠ none ∨ spawnStatement? s ≠ none) : Reason prm src f pos := by
  obtain ⟨ck, own, marked⟩ := starts_own start
  exact ⟨s, at', .inr ⟨_, own, rfl, by simp [callWaits, Tree.kids, marked]⟩⟩

theorem whole_declared (calls : CallsDeclareWaits prm src = true)
    (accepts : sourceRejections prm src ty = []) (hf : f ∈ src.fns)
    (whole : startsWhole f.body = true) : f.waits = true := by
  obtain ⟨q, _, h⟩ := List.any_eq_true.mp whole
  cases at' : stmtAt f.body q with
  | none => simp [at'] at h
  | some t =>
    have start : spawnStatement? t ≠ none := by
      intro no
      simp [at', no] at h
    exact (start_reason at' (.inr start)).declared calls accepts hf

def Unmarked (src : Source) (e : SourcePt) : Prop :=
  e.caller = none ∧ (src.fn? e.fn).any (·.waits) ≠ true

def Silent (src : Source) : Control SourcePt → Prop
  | .call e .. | .tail e .. => Unmarked src e
  | .host _ _ waits .. => waits ≠ true
  | .start .. | .join .. | .joinOne .. | .endExecution .. | .atomicBegin ..
  | .close .. | .input .. | .overlap .. => False
  | _ => True

theorem silent_plain (calls : CallsDeclareWaits c.base.params c.base.source = true)
    (texts : ReaderTexts c.base.params c.base.source) (steady : Steady c.base.source p)
    (quiet : ∀ f, c.base.source.fn? p.fn = some f → ¬ Reason c.base.params c.base.source f p.pos)
    (ends : ∀ f, c.base.source.fn? p.fn = some f → ∀ t, stmtAt f.body p.pos = some t →
      ReturnsAt t → f.waits ≠ true ∧ startsWhole f.body ≠ true) :
    RowFinishes (Silent c.base.source) (c.plainRow p act) := by
  refine c.plainRow_finishes p act ?_ (fun _ => True.intro) (fun _ _ _ _ => True.intro)
  cases fn : c.base.source.fn? p.fn with
  | none =>
    simp only [sourceRowOf, sourceRowWith, steady.1, fn]
    exact .outside _
  | some f =>
    cases at' : stmtAt f.body p.pos with
    | none =>
      simp only [sourceRowOf, sourceRowWith, steady.1, fn, posInfo, at', Option.map_none]
      exact .outside _
    | some t =>
      have fits := steady.2.2 f fn
      have why := explained_source (act := act) calls texts steady.1 fn at' fits
      have origins := sourceRowWith_fromSource (fun q _ => q) c.base.params c.base.source posInfo p act
      have joins := sourceRowWith_joins (fun q _ => q) c.base.params c.base.source posInfo p act
      refine (finishes_and why (finishes_and origins joins)).mono fun ctl h => ?_
      obtain ⟨reason, origin, join⟩ := h
      have no := quiet f fn
      cases ctl with
      | call e _ _ _ =>
        obtain ⟨caller, declared⟩ := reason
        exact ⟨caller, fun w => no (declared w)⟩
      | tail e _ _ =>
        obtain ⟨g, found, eq, _⟩ := origin
        rw [fn] at found
        cases found
        obtain ⟨name, _, caller, _⟩ := OwedRows.entry_shape (g := f) (e := (entryWith f).1) (ps := (entryWith f).2) rfl
        change e = (entryWith f).1 at eq
        subst e
        refine ⟨caller, ?_⟩
        rw [name, OwedRows.fn_self fn]
        exact (ends f fn t at' reason).1
      | host _ _ _ _ _ _ => exact fun w => no (reason w)
      | start _ _ _ _ _ | atomicBegin _ _ _ | endExecution _ _ _ _ => exact no reason
      | join _ =>
        obtain ⟨g, found, whole⟩ := join
        rw [fn] at found
        cases found
        exact (ends f fn t at' reason).2 whole
      | joinOne _ _ =>
        obtain ⟨_, _, _, _, phase, _⟩ := join
        obtain ⟨u, _, there, start⟩ := fits.joins (.inl phase)
        exact no (start_reason there (.inl (by rw [start]; simp)))
      | close _ _ _ | input _ _ | overlap _ _ _ => exact reason
      | _ => exact True.intro

end Kernel.WaitCalls
