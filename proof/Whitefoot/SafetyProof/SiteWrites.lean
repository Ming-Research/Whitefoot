module

public import Whitefoot.SiteMeasures
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows

/-! # Parameter rows at writes of a member [EFF-1]

The parameter entries used by the comparison remain the captures of the
activation. A direct write has a binding name, never a referent name. Only
a write through a reference needs evidence of the old and new values. -/

@[expose] public section

namespace Kernel.SiteSteps

open StateProof ReferentVersions

variable {src : Source} {α : Type} {body : Body α} {id : ActId}
  {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {v : SValuation}
  {known : List (String × FormalReads)} {acts : List (Act (siteStateSetting src))}

private theorem row_after (laws : StateLaws (siteStateSetting src))
    {act : Act (siteStateSetting src)} {w : SValuation}
    (start : RowStart known body id s a) (formed : (taken s act).formedIn s = true)
    (one : ActsTaken _ s [taken s act] a b prior out)
    (m : Measured (siteAct s act) b out w) (knows : (siteAct s act).known = known) :
    RowStart known body id (siteAct s act) b := by
  obtain ⟨fs, eq⟩ := (siteAct_adds s act).shape
  rw [eq] at knows
  have next : RowStart known body id (s.perform (taken s act)) b :=
    start.acts laws (by simp [State.actsFormed, formed]) knows one ⟨w, m.input⟩
  refine ⟨m.wf, by rw [eq]; exact knows, ?_, ?_, ?_, next.apart⟩
  · rw [eq]
    exact next.entries
  · exact next.saved
  · rw [eq]
    exact next.separate.within ⟨rfl, fun _ root => .inl root⟩ rfl

/-- Along any prefix, the row checked at entry still describes the same
parameters. The static table supplies the list of known parameters. -/
theorem performs_row (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    (run : Performs s acts a b prior out) (shape : ∀ act ∈ acts, EdgeShape act)
    (h : Measured s a prior v) (typed : RowsTyped s v) (start : RowStart known body id s a)
    (knows : ∀ pre post, acts = pre ++ post → (siteActs s pre).known = known) :
    RowStart known body id (siteActs s acts) b := by
  induction run generalizing v with
  | nil => exact start
  | cons s act acts a b c prior out formed free one runs rest ih =>
    have single : ActsTaken _ s [taken s act] a b prior (FromAct s (taken s act) a b prior) :=
      .cons _ _ _ _ _ _ _ _ one (.nil _ _ _)
    obtain ⟨_, m, types, _⟩ := site_step laws cells h typed (shape act List.mem_cons_self) formed free
      single (fun _ h => h) runs
    exact ih (fun x mem => shape x (List.mem_cons_of_mem _ mem)) m types
      (row_after laws start formed single m (knows [act] acts rfl))
      (fun pre post eq => knows (act :: pre) post (congrArg (List.cons act) eq))
  | known s act acts a b c prior x value out formed free val one runs rest ih =>
    have single : ActsTaken _ s [taken s act] a b prior (FromKnown s (taken s act) a b prior x value) :=
      .known _ _ _ _ _ _ _ x value _ val one (.nil _ _ _)
    obtain ⟨_, m, types, _⟩ := site_step laws cells h typed (shape act List.mem_cons_self) formed free
      single (fun _ h => h.1) runs
    exact ih (fun x mem => shape x (List.mem_cons_of_mem _ mem)) m types
      (row_after laws start formed single m (knows [act] acts rfl))
      (fun pre post eq => knows (act :: pre) post (congrArg (List.cons act) eq))

private theorem one_split {T : Type} {x y : T} {pre post : List T}
    (eq : [x] = pre ++ y :: post) : pre = [] ∧ y = x ∧ post = [] := by
  cases pre <;> simp_all

/-- A write directly into a binding cannot change a parameter's referent. -/
theorem support_direct (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    {root ver : String} {path : SPath} {wk : WriteKind}
    (h : Measured s a prior v) (typed : RowsTyped s v) (start : RowStart known body id s a)
    (formed : EdgeFormed s [.write root path wk ver])
    (shape : EdgeShape (σ := siteStateSetting src) (.write root path wk ver))
    (own : ∀ y, root ≠ referentName y) (real : wk ≠ .effect)
    (selected : RowsSelected _ s body.row) :
    StepsSupport body.row id s [.write root path wk ver] a prior := by
  apply support_of_edits laws cells h typed start.separate start.apart
    (fun act mem => by rw [List.mem_singleton.mp mem]; exact shape)
  intro pre act post eq _ d mid run
  obtain ⟨rfl, rfl, rfl⟩ := one_split eq
  cases run
  intro before action after split_ _ c d inputs prefixRun x batch given fresh cover v step output afterCover
  obtain ⟨rfl, rfl, rfl⟩ := one_split split_
  cases prefixRun
  have ready := formed.formed [] _ [] rfl
  simp only [Act.formedIn, Bool.and_eq_true] at ready
  refine ⟨(start.rows laws selected cover ready.2).1, real, ?_⟩
  change s.formal? root = none
  rw [DescribeProof.KnownReferents.formal_known start.wf]
  cases found : s.known.lookup root with
  | none => rfl
  | some d => exact (own d.parameter (start.separate.named root d found)).elim

#print axioms performs_row
#print axioms support_direct

end Kernel.SiteSteps
