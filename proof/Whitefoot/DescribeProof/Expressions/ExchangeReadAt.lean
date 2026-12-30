import Whitefoot.DescribeProof.Expressions.ExchangeJoins
import Whitefoot.DescribeProof.Expressions.LaterReads
import Whitefoot.DescribeProof.Expressions.LedPlaces
import Whitefoot.DescribeProof.Expressions.ReadsFound
import Whitefoot.DescribeProof.HeldReferences.WriteTyped
import Whitefoot.DescribeProof.LedResults
import Whitefoot.ReferentVersions

/-!
# Reading an exchange operand at its own cut [OP-11]

Both walks have finished. Only the next read needs a path comparison.
The rest of the transfer remains in the source evidence, even at a
continuation after a call.
-/

namespace Kernel.DescribeProof

open StateProof HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {held : SValuation → Prop} {v : SValuation} {p : Place} {name : String}

private theorem exchange_formal_read (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (roots : SourceRootsTyped) (known : ReferentsKnown)
    (pr : DescribePremises w permits src env start received)
    (params : FrameParametersValid R src m prior s f)
    (versions : ReferentVersionsHeld R src env start m prior)
    {r : String} {path : SPath} {d : FormalReads}
    (row : InRow R src m prior s f acc [.read name r path] st a held)
    (given : held v) (cv : CoversUnder (R.setting src) st a v) (types : TypedAt st v a)
    (formal : st.formal? r = some d) (place : placeUnder (R.setting src) st v r path = some p) :
    formalValid st a r = true ∧ a.capture d = contentIn (evalAll (R.setting src) v st) d.capture ∧
      formalPlace (R.setting src) st v a r path = some p ∧
      ∀ h ty, a.capture d = some h → (st.rootVer r).bind st.tyOf = some ty →
        ReferentThere (R.setting src) a.store ty h := by
  have valid := params.atCut row given cv
  have live := valid.read (name := name) (r := r) (path := path) List.mem_cons_self
  obtain ⟨fn, hf, eq, holder, pos, source⟩ :=
    valid.uses _ List.mem_cons_self r path rfl (by rw [formal]; rfl)
  have direct : ∃ x, KnownReferents.Points fn x r := ⟨holder, pos, source⟩
  have same : (SPt.of f.point).fn = fn.name := eq
  have well := (row.1.formed pr.accepts pr.reads pr.laws).1
  obtain ⟨ver, root⟩ := Writes.placeAtPath_root (st := st) (u := v) (root := r) (path := path.canonical st.canon) place
  obtain ⟨ty, typed⟩ := tyOf_of_has (has_of_isVer
    ((Extend.wellFormed_iff.1 well).rootsVer (r, ver) (mem_of_lookup _ root)))
  have bases := params.referentsHeld row versions given cv
  have projected := params.elementsHeld row versions given cv
  obtain ⟨initial, b, done, rest, inputs, transfer, rfl, origin, taken⟩ := row.1
  have full := transfer
  rw [List.append_assoc] at full
  obtain ⟨captured, there⟩ := LedAlike.capture_on_transfer pr.accepts pr.reads pr.laws
    roots known hf full same cv types formal root typed live direct
  refine ⟨live, captured, ?_, ?_⟩
  · by_cases empty : path = []
    · subst path
      exact FormsProof.referent_led pr.laws well cv formal captured place
    have folds := LedAlike.folds_at_edge covered formed pr origin (acts_keepConstants taken given).1
    have entry := LedAlike.entries_at_edge (FormalsApart.runsKnown covered formed pr.static)
      pr.accepts hf same origin
    have paths := LedAlike.PathInputs.of_transfer pr.accepts pr.reads pr.laws hf same transfer taken given cv
    have led := LedAlike.prefix_on_transfer pr.accepts pr.reads pr.laws pr.sound pr.parts
      roots known hf transfer same taken folds given cv types bases projected entry
      (future := []) (tail := []) (act := .read name r path) (r := r) (path := path) (more := []) rfl
      (by simp [Act.place?]) empty formal direct
      (by simp) (fun front back split indexed =>
        paths.values _ List.mem_cons_self r front back (by simp [Act.place?, split]) indexed d formal)
    exact led.1.symm.trans place
  · intro h other cap atRoot
    rw [root, Option.bind_some, typed] at atRoot
    cases atRoot
    exact there h cap

/-- A direct read uses its version. An indirect read uses the selection
and the type of the valid binding or the temporary at this prefix. -/
theorem exchange_read_at (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (roots : SourceRootsTyped) (known : ReferentsKnown)
    (pr : DescribePremises w permits src env start received)
    (params : FrameParametersValid R src m prior s f)
    (versions : ReferentVersionsHeld R src env start m prior)
    (ex : Execution (R.started src start received) env (m :: prior))
    {q : PlaceAt} {act : Act (R.setting src)} {rest : List (Act (R.setting src))}
    (reading : q.reading name = some act)
    (row : InRow R src m prior s f acc (act :: rest) st a held)
    (given : held v) (cv : CoversUnder (R.setting src) st a v)
    {A : Place → (R.setting src).Ty → Prop} (al : Alive (R.setting src) st v a A)
    (types : TypedAt st v a) {u : Owned} (atPlace : q.Is st a v p)
    (got : a.store.get? p = some (.owned u)) : FormsProof.ReadsAt st a v q p u := by
  refine FormsProof.reads_at pr.laws cv atPlace got ?_ ?_
  · intro r d root formal
    have single : InRow R src m prior s f acc [act] st a held :=
      ⟨OnEdge.next (acts := [act]) (later := rest) row.1, row.2⟩
    simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst act
    exact exchange_formal_read covered formed roots known pr params versions single given cv types
      formal (atPlace.1 r root).1
  · intro noRoot ref h t ty through content typed refers
    obtain ⟨well, all⟩ := row.1.formed pr.accepts pr.reads pr.laws
    rw [State.actsFormed, Bool.and_eq_true] at all
    have places := FormsProof.reading_known reading all.1 noRoot ref through
    obtain ⟨_, valid, resolves⟩ := atPlace.2 ref through
    refine ⟨used_there pr.laws well cv al types valid resolves places content typed refers, ?_⟩
    intro holders live
    have tracked := tracked_ref pr.laws well cv al live holders
    obtain ⟨target, only, settled⟩ := tracked_name
      (Growing.canon_of_has well (has_of_tyOf typed)) tracked content typed refers places
    exact ⟨⟨target, only, settled.at_⟩, exchange_target_kept
      (FormalsApart.runsKnown covered formed pr.static) pr.accepts ex row.1 given cv ref⟩

end Kernel.DescribeProof
