import Whitefoot.DescribeProof.Expressions.WaitingPrefix
import Whitefoot.DescribeProof.Forms.Hidden

/-!
# Every handle a waiting strand finds again (#2225)

A waiting strand's repeated lookup is compared with its row at the begin,
and each symbolic prefix with the waiting machine. The prefix changes the
store at the statement's binding and state. The lookup reads neither: the
first is written after it, and nothing selects the second's fallback name.
-/

namespace Kernel.DescribeProof

open WaitingCuts StrandLocal

/-- The name the symbolic code gives an opened state is reserved. -/
theorem opened_reserved (x : String) (pos : SPos) : ¬ OpenName (referentName (binderName x pos)) := by
  intro open_
  have chars : (referentName (binderName x pos)).toList = (binderName x pos).toList ++ ['^'] := by
    rw [referentName, String.toList_append, show "^".toList = ['^'] by decide]
  have marked : '@' ∈ (referentName (binderName x pos)).toList := by
    rw [chars, RootTypes.binder_chars]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have last : (referentName (binderName x pos)).toList.getLast? = some '^' := by
    rw [chars, List.getLast?_concat]
  have named : namesOpened (referentName (binderName x pos)) = true := by
    unfold namesOpened
    rw [last, List.contains_iff_mem.mpr marked]
    decide
  rw [open_.bound] at named
  cases named

/-- The reads of a waiting handle at each symbolic prefix. Coverage gives the
valuation at the cut, and no expression theorem is used. -/
theorem handlesRead_of_waiting (covered : StepStaysCovered) : EveryDescribed HandlesRead := by
  intro R w permits src env start received h free m prior so live s f strand callers o header seen next found idle mode
    frames fn fn_ tree rd fuel q written reads x p member walked name acts at_ _ later st a held row
  obtain ⟨caller, phase, stmt, state, stands, kind, here⟩ := waiting_origin h covered free so found mode frames fn_
  have hf := List.mem_of_find?_eq_some fn_
  obtain ⟨rfl, rfl, scope⟩ := target_scope h.reads hf stands kind reads member walked fun mem =>
    direct_at h.accepts h.reads caller fn_ stands phase kind here mem
  rcases scope with names | ⟨y, bare⟩
  · rw [names]
    refine waiting_lookup_at h free so.execution live found idle mode frames phase fn_ stands kind member
      fun single place near apart open_ v got => ?_
    have names : namesAt stmt.stmt f.point.pos =
        [referentName (binderName x (f.point.pos ++ [0])), binderName x (f.point.pos ++ [0])] := by
      simp [namesAt, atomicBindings, single]
    refine cut_reads h covered free so caller fn_ stands phase kind row ?_ place near ?_ v got
    · rw [names]
      refine List.nodup_cons.mpr ⟨fun mem => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
      exact RootTypes.binder_no_referent _ _ _ (List.mem_singleton.mp mem).symm
    · rw [names]
      intro y mem root
      rcases List.mem_cons.mp mem with rfl | mem
      · exact FormsProof.open_root (opened_reserved _ _) open_ root
      · rw [List.mem_singleton.mp mem] at root
        exact apart root
  · rw [show stmt.stmt.tokens.length * 4 + 8 = stmt.stmt.tokens.length * 4 + 6 + 1 + 1 from rfl, withPlace]
    simp only [bare]
    split
    · rw [withSteps, HandleReads]
      trivial
    · rw [HandleReads]
      trivial

/-- `handles_of_reads` with the reads given by its own coverage. -/
theorem handles_of_waiting (places : PlacesStep) (forms : ReferencesForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic) :
    EveryDescribed HandlesTake :=
  handles_of_reads places forms covered formed typed ways selects refs led keys others
    (handlesRead_of_waiting covered)

end Kernel.DescribeProof
