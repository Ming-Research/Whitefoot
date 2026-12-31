module

public import Whitefoot.DescribeProof.Returns.ObservationEdits
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows

/-!
# Agreement through argument evaluation

Use the row of the activation at each intermediate state of a listed
transfer. A binding can change the store outside the existing captures.
For a write, the source supplies its kind even when the old slot is vacant.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Writes DescribeProof DescribeProof.FormalsApart

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {row : List RowEntry} {α : Type} {body : Body α} {id : ActId} {known : List (String × FormalReads)}

def Observing (cuts : CutFamily) (row : List RowEntry) (a : ArrivalAt σ) (r : String) (d : FormalReads)
    (_ : σ.Ty) : Held → Option Owned → Prop :=
  CutsAgree cuts row a.store r d

abbrev Observations (row : List RowEntry) (a : ArrivalAt σ) := Observing (standardCuts row) row a

variable {cuts : CutFamily}

theorem observations_entry (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v) :
    AtFormals st v (Observing cuts row a) := by
  apply atFormals_entry laws entry like cover
  intro r d ty p h _ _ _ e _ _
  exact ⟨agrees_entry _ _ _, by rintro base ks rfl y _ _; rfl⟩

/-- Opening another handle to an existing object preserves the entire root. -/
theorem atomic_observations_kept {root : String} {p : Place}
    (placement : AtomicPlacement st a b root p)
    (kept : ∀ z : Place, z.root ≠ p.root → b.store.get? z = a.store.get? z) :
    ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q →
      ∀ z, q.covers z = true → b.store.get? z = a.store.get? z := by
  intro r mem q placed z below
  by_cases eq : z.root = p.root
  · rcases placement.2.2 with apart | same
    · have off := List.all_eq_true.mp (show st.roots.all _ = true from apart) r mem
      have first := (Bool.and_eq_true_iff.mp off).1
      rw [placed] at first
      have ne : (q.root != p.root) = true := first
      exact absurd ((covers_iff.mp below).1.symm.trans eq) (bne_iff_ne.mp ne)
    · exact StateProof.get?_of_same_root z (by rw [eq]; exact same)
  · exact kept z eq

theorem observations_off (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (Observing cuts row a))
    (kept : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p →
      ∀ z, p.covers z = true → b.store.get? z = a.store.get? z) :
    AtFormals st v (Observing cuts row b) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, entry, cap, value⟩ := before r d formal
  refine ⟨ver, ty, h, root, entry, cap, ?_⟩
  have mem := mem_of_lookup _ root
  obtain ⟨p, placed, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agree
  have same := Option.some.inj (parts.capture.symm.trans cap)
  subst c
  have contents := captureContents_same (kept _ mem p placed) parts.held
  intro tracked e member param
  obtain ⟨atCut, shapes⟩ := value tracked e member param
  constructor
  · intro q z cut
    rw [← agrees_entry b.store e h q z cut, contents, agrees_entry a.store e h q z cut]
    exact atCut q z cut
  · rintro base ks rfl y pre ne
    change ownedAt b.store base = ownedAt a.store base at contents
    rw [contents]
    exact shapes base ks rfl y pre ne

private theorem observations_change (laws : StateLaws σ) (S : RowStart known body id st a)
    (selected : RowsSelected σ st body.row) {act : Act σ} (named : NamesWrite act)
    (formed : act.formedIn st = true) (change : act.quiet = false)
    (cover : CoversUnder σ st a v) (before : AtFormals st v (Observing cuts body.row a))
    (taken : ActTaken σ st v a b act) (output : ActOutput st act v u)
    (after : CoversUnder σ (st.perform act) b u) (step : CutStep cuts body id st a b) :
    AtFormals (st.perform act) u (Observing cuts body.row b) := by
  have well := S.wf.wellFormed
  cases act with
  | write root path wk ver =>
    obtain ⟨_, _, _, edit⟩ := edit_direct laws well cover formed named.2 taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact edit.observations laws well formed.2 cover output.1 S.separate
      (S.rows laws selected cover formed.2).1 step before
  | through ref path wk ver =>
    obtain ⟨_, _, _, _, _, edit⟩ := edit_through well cover formed named taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact edit.observations laws well formed.1.2 cover output.1 S.separate
      (S.rows laws selected cover formed.1.2).1 step before
  | constant | leave =>
    have same := congrArg (fun t : ArrivalAt σ => t.store) taken.1
    change b.store = a.store at same
    unfold Observing
    rw [same]
    exact before.binding laws well formed rfl output
  | declare =>
    obtain ⟨p, _, put, _, _, _, _, fresh, _⟩ := taken
    have old := observations_off laws cover before (b := b) fun r mem q placed _ below =>
      get?_put_apart put (apart_of_covers (fresh r mem q placed) below)
    exact old.binding laws well formed rfl output
  | atomic =>
    obtain ⟨p, placement, _, _, _, _, kept, _⟩ := taken
    refine AtFormals.binding (observations_off laws cover before (b := b) ?_) laws well formed rfl output
    exact atomic_observations_kept placement kept
  | _ => cases change

/-- The suffix need not have run. The valuation is the one supplied at
the end of this prefix, including any batch chosen during evaluation. -/
theorem observing_prefix {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {p : SPt}
    {body : Body R.BodyTy} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts rest : List (Act (R.setting src))} {prior out : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (row : FnRow R w src g body) (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (steps : ∀ pre act post, acts = pre ++ act :: post → act.quiet = false →
      ∀ c d inputs, ActsTaken (R.setting src) st pre a c prior inputs →
      ∀ x (batch : List (String × Option Held)), inputs x → (∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) →
      CoversUnder (R.setting src) (st.applyAll pre) c (x.supply batch) →
      ∀ y, ActTaken (R.setting src) (st.applyAll pre) (x.supply batch) c d act →
      ActOutput (st.applyAll pre) act (x.supply batch) y →
      CoversUnder (R.setting src) ((st.applyAll pre).perform act) d y → CutStep cuts body id (st.applyAll pre) c d)
    (initial : ∀ v, prior v → CoversUnder (R.setting src) st a v → AtFormals st v (Observing cuts body.row a)) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v →
      AtFormals (st.applyAll acts) v (Observing cuts body.row b) := by
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  refine along_acts h.laws (Observing cuts body.row) taken S.wf.wellFormed formed.1 initial ?_
  rintro pre act post eq change c d inputs earlier _ ⟨x, batch, given, rfl, fresh⟩ cover before v one output after
  have step := steps pre act post eq change c d inputs earlier x batch given fresh cover v one output after
  rw [eq, List.append_assoc] at listed
  rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed post) = true from formed.1.2)).1
  have names := listed_names h.accepts h.reads h.laws hg name listed act (by simp)
  have here := S.acts h.laws formed.1.1 (known_along h hg listed name).2 earlier ⟨x, given⟩
  exact observations_change h.laws here (row.selected h hg listed name) names ready change cover before one output after step

theorem observations_prefix {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {p : SPt}
    {body : Body R.BodyTy} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts rest : List (Act (R.setting src))} {prior out : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (row : FnRow R w src g body) (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (initial : ∀ v, prior v → CoversUnder (R.setting src) st a v → AtFormals st v (Observations body.row a)) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v →
      AtFormals (st.applyAll acts) v (Observations body.row b) := by
  refine observing_prefix h row S hg name listed taken ?_ initial
  intro pre act post eq change c d inputs earlier x batch given fresh cover y one output after
  apply standard_step
  rw [(unplaced_kept earlier ⟨x, given⟩).2.1]
  exact S.apart

end Kernel.ReferentVersions
