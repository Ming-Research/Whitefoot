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
    start.acts laws (acts := [taken s act]) (by simp [State.actsFormed, formed]) knows one ⟨w, m.input⟩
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

/-- A write through a reference needs the value at its actual destination.
All other edits follow from the names and rows of the source edge. -/
theorem support_writes (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    (h : Measured s a prior v) (typed : RowsTyped s v) (start : RowStart known body id s a)
    (formed : EdgeFormed s acts) (shape : ∀ act ∈ acts, EdgeShape act)
    (names : ∀ act ∈ acts, NamesWrite act)
    (rows : ∀ pre act post, acts = pre ++ act :: post →
      (siteActs s pre).known = known ∧ RowsSelected _ (siteActs s pre) body.row)
    (through : ∀ pre ref path wk ver post, acts = pre ++ .through ref path wk ver :: post →
      ∀ d mid, Performs s pre a d prior mid →
        FillsAt (siteActs s pre) [.through ref path wk ver] d mid) :
    StepsSupport body.row id s acts a prior := by
  intro pre act post eq d mid run
  have here := performs_row laws cells run (fun x mem => shape x (by rw [eq]; exact List.mem_append_left _ mem))
    h typed start (by
      intro before after split_
      rw [split_, List.append_assoc] at eq
      cases after with
      | nil => exact (rows before act post eq).1
      | cons y ys => exact (rows before y (ys ++ act :: post) eq).1)
  refine ⟨here.separate, α, body, d.entry, rfl, here.apart, ?_⟩
  intro before action after split_ writes c e inputs prefixRun x batch given fresh cover u step output afterCover
  obtain ⟨rfl, rfl, rfl⟩ := one_split split_
  cases prefixRun
  have ready := formed.formed pre act post eq
  have selected := (rows pre act post eq).2
  have name := names act (by rw [eq]; simp)
  cases act with
  | write root path wk ver =>
    simp only [Act.formedIn, Bool.and_eq_true] at ready
    refine ⟨(here.rows laws selected cover ready.2).1, name.2, ?_⟩
    change (siteActs s pre).formal? root = none
    rw [DescribeProof.KnownReferents.formal_known here.wf]
    cases found : (siteActs s pre).known.lookup root with
    | none => rfl
    | some f => exact (name.1 f.parameter (here.separate.named root f found)).elim
  | through ref path wk ver =>
    simp only [Act.formedIn, Bool.and_eq_true] at ready
    exact ⟨(here.rows laws selected cover ready.1.2).1,
      through pre ref path wk ver post eq d mid run [] _ [] rfl rfl d e mid (.nil _ _ _) x batch given fresh cover step⟩
  | row n r args ty =>
    unfold taken at writes
    dsimp only at writes
    split at writes
    · split at writes
      · split at writes <;> cases writes
      · cases writes
    · cases writes
  | _ => cases writes

/-- A write directly into a binding cannot change a parameter's referent. -/
theorem support_direct (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    {root ver : String} {path : SPath} {wk : WriteKind}
    (h : Measured s a prior v) (typed : RowsTyped s v) (start : RowStart known body id s a)
    (formed : EdgeFormed s [.write root path wk ver])
    (shape : EdgeShape (σ := siteStateSetting src) (.write root path wk ver))
    (own : ∀ y, root ≠ referentName y) (real : wk ≠ .effect)
    (selected : RowsSelected _ s body.row) :
    StepsSupport body.row id s [.write root path wk ver] a prior := by
  apply support_writes laws cells h typed start formed
    (fun act mem => by rw [List.mem_singleton.mp mem]; exact shape)
    (fun act mem => by rw [List.mem_singleton.mp mem]; exact ⟨own, real⟩)
  · intro pre act post eq
    obtain ⟨rfl, rfl, rfl⟩ := one_split eq
    exact ⟨start.knows, selected⟩
  · intro pre ref path wk ver post eq
    cases (one_split eq).2.1

#print axioms support_writes
#print axioms performs_row
#print axioms support_direct

end Kernel.SiteSteps
