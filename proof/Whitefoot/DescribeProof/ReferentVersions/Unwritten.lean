module

public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.DescribeProof.MeasureCallInputs
public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges

/-!
# Entry contents of a parameter the row does not write (#2272)

A version of a parameter that the function's row writes nothing of has what the
parameter's referent held at the entry, whatever happens to the parameter later:
the version is compared with the entry store alone. An act that writes under a
parameter has a write entry of the row, a loop's header lists no such parameter,
and a call gives its roots no version. A call of an operation table row can
give the root a node of its own, whose contents are the old ones.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.CallWrites StateProof.Extend

variable {σ : StateSetting} {st T : State σ} {a b : ArrivalAt σ} {v u w : SValuation}
  {row : List RowEntry} {alive : String → Prop} {entry : Store}

/-- The row has no write entry for the parameter. -/
def Unwritten (row : List RowEntry) (d : FormalReads) : Prop :=
  ∀ e ∈ row, e.cat = .writes → e.path.param ≠ d.parameter

/-- A version of a parameter the row does not write has the contents the captured
place had in the store `entry`. -/
def EntryContent (σ : StateSetting) (row : List RowEntry) (entry : Store) :
    String → FormalReads → σ.Ty → Held → Option Owned → Prop :=
  fun _ d _ h x => Unwritten row d → x = captureContents entry h

theorem AtFormals.both {P Q : String → FormalReads → σ.Ty → Held → Option Owned → Prop}
    (one : AtFormals st v P) (two : AtFormals st v Q) :
    AtFormals st v (fun r d ty h x => P r d ty h x ∧ Q r d ty h x) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, type, cap, holds⟩ := one r d formal
  obtain ⟨ver', ty', h', root', type', cap', also_⟩ := two r d formal
  have sameVer := Option.some.inj (root'.symm.trans root)
  have sameTy := Option.some.inj (type'.symm.trans type)
  have sameHeld := Option.some.inj (cap'.symm.trans cap)
  subst sameVer sameTy sameHeld
  exact ⟨_, _, _, root, type, cap, holds, also_⟩

theorem AtFormals.imp {P Q : String → FormalReads → σ.Ty → Held → Option Owned → Prop}
    (all : AtFormals st v P) (to : ∀ r d ty h x, P r d ty h x → Q r d ty h x) : AtFormals st v Q := by
  intro r d formal
  obtain ⟨ver, ty, h, root, type, cap, holds⟩ := all r d formal
  exact ⟨ver, ty, h, root, type, cap, to _ _ _ _ _ holds⟩

/-- Only the parameters the row does not write need their old versions. Whether a
parameter has a version at all is known otherwise. -/
theorem AtFormals.unwritten {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop}
    (shape : AtFormals T w P) (before : AtFormals st v (EntryContent σ row entry))
    (well : st.WellFormed = true) (after : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (same : ∀ r d, T.formal? r = some d → Unwritten row d → st.formal? r = some d ∧ T.rootVer r = st.rootVer r)
    (keeps : KeepsInputs st v w) : AtFormals T w (EntryContent σ row entry) := by
  intro r d current
  obtain ⟨ver, ty, h, root, type, cap, _⟩ := shape r d current
  refine ⟨ver, ty, h, root, type, cap, fun clear => ?_⟩
  obtain ⟨formal, eq⟩ := same r d current clear
  obtain ⟨old, _, c, was, _, held, holds⟩ := before r d formal
  have sameVer := Option.some.inj (was.symm.trans (eq.symm.trans root))
  subst sameVer
  have hasCap := has_of_isVal (wf_known well (r, d) (known_of_formal formal)).2
  have sameHeld := Option.some.inj (cap.symm.trans ((FormsProof.content_carried well after sub keeps hasCap).trans held))
  subst sameHeld
  have hasVer := has_of_isVer (wf_rootVer well (r, old) (mem_of_lookup _ was))
  rw [Writes.contentValue_eq, FormsProof.content_carried well after sub keeps hasVer, ← Writes.contentValue_eq]
  exact holds clear

theorem entry_contents (laws : StateLaws σ) {sig : EntrySig σ} (arrives : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v) :
    AtFormals st v (EntryContent σ row a.entry) := by
  apply atFormals_entry laws arrives like cover
  intro r d ty p h _ _ _
  rw [arrives.2.1]

/-! ## Acts -/

section Acts

variable {α : Type} {body : Body α} {saved : Store} {id : ActId}

/-- What an edit writes under a parameter is under a write entry of the row. -/
theorem Edit.unwritten {wk : WriteKind} {root : String} {p : Place} {c : Option Held}
    (edit : Edit st T a b u wk root p c) (laws : StateLaws σ) (well : st.WellFormed = true)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v) (rows : CutRows st a saved body id)
    (keeps : KeepsInputs st v u) (before : AtFormals st v (EntryContent σ body.row entry)) :
    AtFormals T u (EntryContent σ body.row entry) := by
  have memo := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) keeps
  have initial : AtFormals st u (EntryContent σ body.row entry) := by
    unfold AtFormals
    rw [memo]
    exact before
  obtain ⟨old, t, base, path, W⟩ := edit.wrote
  refine AtFormals.wrote initial well W edit.others ?_ (fun _ _ _ _ _ _ _ _ x => x)
  intro d ty h prev next formal _ cap _ _ _ clear
  rw [memo] at cap
  have held := captured laws cover formal W.rootVer (parameter_root rooted formal W.rootVer) cap
  obtain ⟨e, mem, cat, param, _⟩ := rows.attributed formal held W.rootVer W.oldTy edit.attributed
  exact absurd param (clear e mem cat)

theorem unwritten_change (laws : StateLaws σ) (well : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) (change : act.quiet = false) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (EntryContent σ body.row entry)) (taken : ActTaken σ st v a b act)
    (output : ActOutput st act v u) (after : CoversUnder σ (st.perform act) b u)
    (context : act.writes = true → EditContext st a saved body id act v) :
    AtFormals (st.perform act) u (EntryContent σ body.row entry) := by
  cases act with
  | constant => exact before.binding laws well formed rfl output
  | leave => exact before.binding laws well formed rfl output
  | declare => exact before.binding laws well formed rfl output
  | atomic => exact before.binding laws well formed rfl output
  | write root path wk ver =>
    have ctx := context rfl
    obtain ⟨known, _⟩ := ctx.filled
    obtain ⟨_, _, _, edit⟩ := edit_direct laws well cover formed known taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact edit.unwritten laws well formed.2 cover ctx.rows output.1 before
  | through ref path wk ver =>
    have ctx := context rfl
    obtain ⟨known, _⟩ := ctx.filled
    obtain ⟨_, _, _, _, _, edit⟩ := edit_through well cover formed known taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact edit.unwritten laws well formed.1.2 cover ctx.rows output.1 before
  | _ => cases change

theorem unwritten_acts (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (start : ∀ u, prior u → CoversUnder σ st a u → AtFormals st u (EntryContent σ body.row entry))
    (edits : EditsAt st acts a prior saved body id) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      AtFormals (st.applyAll acts) w (EntryContent σ body.row entry) := by
  refine along_acts laws (fun _ => EntryContent σ body.row entry) taken well formed start ?_
  rintro pre act post eq change c d inputs earlier _ ⟨x, batch, given, rfl, fresh⟩ cover before v one output after
  rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have wf := FormsProof.acts_wellFormed laws well formed.1
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed post) = true from formed.2)).1
  exact unwritten_change laws wf ready change cover before one output after fun edit =>
    edits pre act post eq edit c d inputs earlier x batch given fresh cover v one output after

end Acts

/-! ## A loop's header -/

/-- The header keeps the version of a parameter it lists no place of, so what is
known at the arrival that entered the loop is still so. -/
theorem header_unwritten {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop} {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (derives : State σ → Obligation → Bool) (laws : StateLaws σ)
    (well : entering.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (shape : AtFormals (header σ derives entering h).readMeasures w P)
    (before : AtFormals entering v (EntryContent σ row entry)) (keeps : KeepsInputs entering v w)
    (listed : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ¬ Unwritten row d) :
    AtFormals (header σ derives entering h).readMeasures w (EntryContent σ row entry) := by
  have made := FormsProof.header_made laws derives well formed
  refine shape.unwritten before well made.wf made.enters ?_ keeps
  intro r d current clear
  have formal : entering.formal? r = some d :=
    (JoinCovered.formal_same well made.wf made.known r).symm.trans current
  refine ⟨formal, ?_⟩
  have unsummarized := formal_unsummarized formed formal
  obtain ⟨ver, _, _, root, _⟩ := shape r d current
  have summed := (made.roots r d formal ver).1 (mem_of_lookup _ root)
  rcases Iterations.root_cases well (Iterations.headerParts_of laws formed) summed unsummarized with
    ⟨_, unlisted⟩ | ⟨written, _⟩
  · exact no_write_lookup laws derives well formed formal unsummarized unlisted
  · exact absurd clear (listed r d formal written)

/-- The entering state of a header of a formed code, and that the header is
formed there. -/
theorem header_entered {code : SrcCode σ} {derives : State σ → Obligation → Bool} (laws : StateLaws σ)
    (formed : CodeFormed σ code derives)
    (wf : ∀ p st, stateAt code derives p = some st → st.WellFormed = true) {q e : SPt} {eacts : List (Act σ)}
    {est T : State σ} {h : HeaderInfo} (state : stateAt code derives q = some T)
    (into : SymCode.into code q = .header e eacts h) (enter : stateAt code derives e = some est) :
    (est.applyAll eacts).WellFormed = true ∧
      h.formedIn (est.applyAll eacts) (nextStates code derives q) = true := by
  have here := formed.2 q (DescribeProof.Formed.states_fed code derives q T state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have atHeader : Into.formedIn derives (stateAt code derives) (nextStates code derives q)
      (SymCode.into code q) = true := here.2
  rw [into] at atHeader
  simp only [Into.formedIn, enter, Option.map_some, Option.getD_some, Bool.and_eq_true] at atHeader
  exact ⟨(FormsProof.acts_wellFormed laws (wf e est enter) atHeader.1.1.1), atHeader.1.1.2⟩

/-! ## A call -/

section Call

variable {info : CallInfo σ} {r : String}

/-- A write through a reference gives its targets' roots versions, and no other. -/
theorem through_away {S : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource} (away : ∀ t ∈ targets, t.root ≠ r) :
    (S.writeThrough ref targets place wk ver region).rootVer r = S.rootVer r := by
  rw [writeThrough_eq]
  refine foldl_inv (fun T : State σ => T.rootVer r = S.rootVer r) _ ?_ _ rfl
  intro s x mem prev
  obtain ⟨t, i⟩ := x
  have ne : r ≠ t.root := fun same => away t (DescribeProof.KnownReferents.zipped_mem mem) same.symm
  unfold throughStep
  dsimp only
  split
  · split
    · exact (setRoot_rootVer_ne _ _ ne).trans ((addNode_rootVer _ _ _ _ _).trans
        ((addNode_rootVer _ _ _ _ _).trans prev))
    · exact prev
  · exact prev

/-- A root that is no target of what the call writes keeps its version. -/
theorem written_away (laws : StateLaws σ) (well : WF st) (formed : CallFormed info st)
    (away : ∀ e ∈ callWrites σ info st.canon, ∀ t ∈ st.targetsOf st.nodes.length e.1, t.root ≠ r) :
    (callWritten σ st info).rootVer r = st.rootVer r := by
  rw [callWritten_eq]
  suffices each : ∀ (l : List (String × RowRegion)) (k : Nat) (S : State σ),
      (∀ e ∈ l, e ∈ callWrites σ info st.canon) → CallReads.Wrote info.site k 0 st S → ThroughInv st S →
      S.rootVer r = st.rootVer r → ((l.zipIdx k).foldl (writeStep info st) S).rootVer r = st.rootVer r from
    each _ 0 st (fun _ mem => mem) (CallReads.Wrote.refl well.wellFormed) (ThroughInv.start well) rfl
  intro l
  induction l with
  | nil => exact fun _ _ _ _ _ same => same
  | cons e l ih =>
    intro k S sub W I same
    rw [List.zipIdx_cons, List.foldl_cons]
    have mem := sub e List.mem_cons_self
    refine ih (k + 1) _ (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      (CallReads.writeThrough_wrote W formed.formed.nodes _ _ _ _ rfl _) (step_inv laws well formed I mem k) ?_
    refine Eq.trans ?_ same
    unfold writeStep
    dsimp only
    rw [entry_targets well W I (entry_reads well formed mem).1]
    exact through_away (away e mem)

/-- A call keeps the contents of a parameter none of its writes is under. -/
theorem call_unwritten {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (values : ValuesUnder row alive st a prior)
    (before : ∀ v, prior v → CoversUnder σ st a v → AtFormals st v (EntryContent σ row entry))
    (actual : ∀ v, prior v → CoversUnder σ st a v →
      CallReturned σ st info v a b params result ∧ ReturnArgs σ st info v params ∧ ReturnCuts row alive st info v a b)
    (away : ∀ e ∈ callWrites σ info st.canon, ∀ t ∈ st.targetsOf st.nodes.length e.1, ∀ d,
      st.formal? t.root = some d → ¬ Unwritten row d) :
    ∀ w, FromCall st info a b result.held prior w → CoversUnder σ (callContinuation σ st info) b w →
      AtFormals (callContinuation σ st info) w (EntryContent σ row entry) := by
  rintro w ⟨⟨v, input, cover, keeps⟩, _, inputs⟩ raw
  obtain ⟨returned, args, cuts⟩ := actual v input cover
  obtain ⟨u, _, _, _, supply, folded, _⟩ :=
    callWritesReached σ st info a b v params result laws wf formed cover returned
  have old := values v input cover
  have written := call_written_bases laws wf formed cover returned old cuts supply folded
  have well := wellFormed_iff.mp wf
  have whole := callFormed_of formed
  have mid := callWritten_inv laws well whole
  have memo : evalAll σ u st = evalAll σ v st := by
    rw [supply]
    exact evalAll_supply v st _ newInputs_fresh
  have contents : AtFormals (callWritten σ st info) u (EntryContent σ row entry) := by
    refine written.unwritten (before v input cover) wf mid.wf.wellFormed mid.rooted.adds.nodes ?_ ?_
    · intro r d current clear
      have formal := (JoinCovered.formal_same wf mid.wf.wellFormed mid.rooted.known r).symm.trans current
      exact ⟨formal, written_away laws well whole fun e he t ht same =>
        away e he t ht d (by rw [same]; exact formal) clear⟩
    · intro n _
      rw [memo]
  have stored := stored_formals (row := row) (P := ValueAt σ row alive a.store)
    (Q := fun r d ty h x => ValueAt σ row alive b.store r d ty h x ∧ EntryContent σ row entry r d ty h x)
    laws wf formed cover args returned old (fun _ _ _ _ _ x => x.agrees) cuts.window (written.both contents)
    (fun _ _ _ _ _ x => x.1.agrees) supply folded
  have keep := call_keeps laws wf formed (raw.2.1.trans (returned.1.2.1.trans cover.2.1.symm))
    (raw.1.trans (returned.1.2.2.1.trans cover.1.symm)) keeps inputs
  rw [supply] at stored
  have inv := callValued_inv laws well whole
  obtain ⟨quiet, final⟩ := callContinuation_quiet laws well formed
  exact (stored.imp fun _ _ _ _ _ x => x.2).kept inv.wf.wellFormed final.wellFormed quiet.adds.nodes quiet.roots
    quiet.known keep

end Call

end Kernel.ReferentVersions
