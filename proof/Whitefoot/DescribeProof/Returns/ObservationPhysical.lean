module

public import Whitefoot.DescribeProof.Returns.ObservationProtection

/-!
# Physical contents during a prefix of argument evaluation

The shape comparison is available before determining the address type
of the window. Only the comparison of the auxiliary subtree needs that
type. Both refer to the same saved capture throughout the activation.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Writes DescribeProof DescribeProof.FormalsApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}
  {id : ActId} {a b : ArrivalAt (R.setting src)} {st : State (R.setting src)}
  {u v : SValuation} {p : SPt}

def Physical (R : Reader) (src : SourceProgram) (g : SourceFn) (body : Body R.BodyTy)
    (id : ActId) (a : ArrivalAt (R.setting src)) : Prop :=
  ∀ r d, (knownOf R src g).lookup r = some d → ∀ base ks,
    a.entry.root? (.binding id (entryName d.parameter)) = some (.ref base ks) →
    ∀ c, base.covers c = true → ParentSafe a.entry id body c →
      ParentsAt (knownOf R src g) a.entry a.store id c ∧
      ∀ j, SupportSite (R.cells src) a.entry id body base c j →
        ownedAt a.store (c.below [j]) = ownedAt a.entry (c.below [j])

theorem Physical.kept (before : Physical R src g body id a) (entry : b.entry = a.entry)
    (same : ∀ r d, (knownOf R src g).lookup r = some d → ∀ base ks,
      a.entry.root? (.binding id (entryName d.parameter)) = some (.ref base ks) →
      ownedAt b.store base = ownedAt a.store base) : Physical R src g body id b := by
  unfold Physical
  rw [entry]
  intro r d known base ks saved c below safe
  obtain ⟨parents, values⟩ := before r d known base ks saved c below safe
  constructor
  · intro x desc lookup y keys root q cover ancestor
    rw [← parents x desc lookup y keys root q cover ancestor]
    obtain ⟨tail, rfl⟩ := covers_split cover
    rw [ownedAt_suffix, ownedAt_suffix, same x desc lookup y keys root]
  · intro j site
    rw [← values j site]
    obtain ⟨tail, eq⟩ := covers_split (ov_covers_trans below (ov_covers_below c [j]))
    rw [eq, ownedAt_suffix, ownedAt_suffix, same r d known base ks saved]

/-- The places a capture holds are below the one it is captured at. -/
theorem captured_below {σ : StateSetting} {ty : σ.Ty} {mode : Option RangeMode} {s : Store} {q x : Place} {c : Held}
    (typed : captureTyped σ ty mode s q c = true) (given : x ∈ heldPlaces c) : q.covers x = true := by
  cases c with
  | owned => cases given
  | ref z ks =>
    cases List.mem_singleton.1 given
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    rw [typed.1.2]
    exact ov_covers_refl _
  | range z es ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨_, _, all⟩ := (Option.any_eq_true _ _).1 typed.2
    rw [typed.1.1.1.2]
    exact (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all x given)).1

/-- Each place a parameter was given keeps its content where the store keeps the contents
below the places of the state's roots. -/
theorem saved_kept (laws : StateLaws (R.setting src))
    (S : RowStart (knownOf R src g) body id st a) (cover : CoversUnder (R.setting src) st a v)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (versions : ∀ {r d}, st.formal? r = some d → (st.rootVer r).isSome = true)
    (kept : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p →
      ∀ z, p.covers z = true → b.store.get? z = a.store.get? z)
    {r : String} {d : FormalReads} (known : (knownOf R src g).lookup r = some d)
    {c : Held} (saved : a.entry.root? (.binding id (entryName d.parameter)) = some c)
    {x : Place} (given : x ∈ heldPlaces c) : ownedAt b.store x = ownedAt a.store x := by
  have formal : st.formal? r = some d := by rw [Iterations.formal?_known S.wf.wellFormed r, S.knows, known]
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (versions formal)
  have mem := mem_of_lookup _ root
  obtain ⟨q, placed, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨held, _, parts⟩ := Iterations.formalParts_of laws agree
  have cap := captured laws cover formal root (params r d formal) parts.capture
  have eq := Option.some.inj (cap.symm.trans ((S.saved r d known).symm.trans saved))
  subst held
  simp only [ownedAt, kept _ mem q placed x (captured_below parts.held given)]

theorem saved_base_kept (laws : StateLaws (R.setting src))
    (S : RowStart (knownOf R src g) body id st a) (cover : CoversUnder (R.setting src) st a v)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (versions : ∀ {r d}, st.formal? r = some d → (st.rootVer r).isSome = true)
    (kept : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p →
      ∀ z, p.covers z = true → b.store.get? z = a.store.get? z)
    {r : String} {d : FormalReads} (known : (knownOf R src g).lookup r = some d)
    {base : Place} {ks : List Place}
    (saved : a.entry.root? (.binding id (entryName d.parameter)) = some (.ref base ks)) :
    ownedAt b.store base = ownedAt a.store base :=
  saved_kept laws S cover params versions kept known saved List.mem_cons_self

theorem Physical.off (laws : StateLaws (R.setting src))
    (S : RowStart (knownOf R src g) body id st a) (cover : CoversUnder (R.setting src) st a v)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (versions : ∀ {r d}, st.formal? r = some d → (st.rootVer r).isSome = true)
    (before : Physical R src g body id a)
    (entry : b.entry = a.entry) (kept : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p →
      ∀ z, p.covers z = true → b.store.get? z = a.store.get? z) : Physical R src g body id b := by
  refine before.kept entry ?_
  intro r d known base ks saved
  exact saved_base_kept (b := b) laws S cover params versions kept known saved

theorem Physical.edit {pre post : List (Act (R.setting src))} {next : State (R.setting src)}
    {wk : WriteKind} {root : String} {dest : Place} {value : Option Held}
    (before : Physical R src g body id a)
    (edit : Edit (st.applyAll pre) next a b u wk root dest value)
    (h : DescribePremises w permits src env start received) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (S : RowStart (knownOf R src g) body id (st.applyAll pre) a)
    (types : EntryTypes (R.cells src) a.entry body id)
    (rooted : (st.applyAll pre).formalsRooted = true)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (entry : b.entry = a.entry) : Physical R src g body id b := by
  unfold Physical
  rw [entry]
  intro r d known base ks saved c below safe
  have formal : (st.applyAll pre).formal? r = some d := by
    rw [Iterations.formal?_known S.wf.wellFormed r, S.knows, known]
  obtain ⟨ver, version⟩ := Option.isSome_iff_exists.mp (transfer_versions h.accepts h.reads h.laws listed formal)
  have cap := (S.saved r d known).symm.trans saved
  obtain ⟨parents, values⟩ := before r d known base ks saved c below safe
  refine ⟨edit.parents h.laws S rooted cover formal version cap below safe
    (S.rows h.laws (row.selected h hg listed name) cover rooted).1 parents, ?_⟩
  intro j site
  have off := edit.support_off row h hg listed name S site types parents rooted cover formal version cap
  rw [← values j site, ownedAt_eq, ownedAt_eq, get?_put_apart edit.put off]

theorem physical_change {pre post : List (Act (R.setting src))} {act : Act (R.setting src)}
    (h : DescribePremises w permits src env start received) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src))
    (S : RowStart (knownOf R src g) body id (st.applyAll pre) a)
    (types : EntryTypes (R.cells src) a.entry body id) (before : Physical R src g body id a)
    (formed : act.formedIn (st.applyAll pre) = true) (change : act.quiet = false)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (taken : ActTaken (R.setting src) (st.applyAll pre) v a b act)
    (output : ActOutput (st.applyAll pre) act v u)
    (after : CoversUnder (R.setting src) ((st.applyAll pre).perform act) b u) :
    Physical R src g body id b := by
  have entry := (FormsProof.act_keeps taken).1
  have well := S.wf.wellFormed
  have named := listed_names h.accepts h.reads h.laws hg name listed act (by simp)
  have off := before.off h.laws S cover (transfer_params h.accepts h.reads h.laws listed)
    (fun formal => transfer_versions h.accepts h.reads h.laws listed formal) entry
  cases act with
  | write root path wk ver =>
    obtain ⟨_, _, _, edit⟩ := edit_direct h.laws well cover formed named.2 taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact before.edit edit h row hg name listed S types formed.2 cover entry
  | through ref path wk ver =>
    obtain ⟨_, _, _, _, _, edit⟩ := edit_through well cover formed named taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact before.edit edit h row hg name listed S types formed.1.2 cover entry
  | constant | leave =>
    have same := congrArg (fun t : ArrivalAt (R.setting src) => t.store) taken.1
    change b.store = a.store at same
    exact off fun _ _ _ _ _ _ => by rw [same]
  | declare =>
    obtain ⟨_, _, put, _, _, _, _, fresh, _⟩ := taken
    exact off fun r mem q placed _ below => get?_put_apart put (apart_of_covers (fresh r mem q placed) below)
  | atomic =>
    obtain ⟨z, placement, _, _, _, _, kept, _⟩ := taken
    exact off (atomic_observations_kept placement kept)
  | _ => cases change

/-- A property of the arrival that each act of a list keeps. An act is taken at values the
run admits, with those it brings itself. -/
theorem along_store {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ}
    {acts : List (Act σ)} {prior out : SValuation → Prop}
    (inv : ArrivalAt σ → Prop) (taken : ActsTaken σ st acts a b prior out)
    (initial : ∀ u, prior u → CoversUnder σ st a u → inv a)
    (step : ∀ pre act post, acts = pre ++ act :: post → act.quiet = false →
      ∀ c d inputs, ActsTaken σ st pre a c prior inputs → (∃ v, inputs v) → inv c →
      ∀ u v, CoversUnder σ (st.applyAll pre) c u → ActTaken σ (st.applyAll pre) u c d act →
        ActOutput (st.applyAll pre) act u v → CoversUnder σ ((st.applyAll pre).perform act) d v →
        (∃ x batch, inputs x ∧ (∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) ∧ u = x.supply batch) →
        inv d) :
    ∀ v, out v → CoversUnder σ (st.applyAll acts) b v → inv b := by
  induction taken with
  | nil => exact initial
  | @cons st act acts a b c prior out permit here _ ih =>
    refine ih ?_ ?_
    · rintro w ⟨u, batch, given, cov, fresh, one, output⟩ after
      have old := initial u given cov
      cases quiet : act.quiet with
      | true => rw [quiet_arrival quiet one]; exact old
      | false =>
        exact step [] act acts rfl quiet a b prior (.nil st a prior) ⟨u, given⟩ old
          (u.supply batch) w (coversUnder_supply batch fresh cov) one output after ⟨u, batch, given, fresh, rfl⟩
    · intro pre next post eq quiet d e inputs earlier
      exact step (act :: pre) next post (congrArg (List.cons act) eq) quiet d e inputs
        (.cons st act pre a b d prior inputs (permit := permit) here earlier)
  | @known st act acts a b c prior x h out permit value here _ ih =>
    refine ih ?_ ?_
    · rintro w ⟨⟨u, batch, given, cov, fresh, one, output⟩, _⟩ after
      have old := initial u given cov
      cases quiet : act.quiet with
      | true => rw [quiet_arrival quiet one]; exact old
      | false =>
        exact step [] act acts rfl quiet a b prior (.nil st a prior) ⟨u, given⟩ old
          (u.supply batch) w (coversUnder_supply batch fresh cov) one output after ⟨u, batch, given, fresh, rfl⟩
    · intro pre next post eq quiet d e inputs earlier
      exact step (act :: pre) next post (congrArg (List.cons act) eq) quiet d e inputs
        (.known st act pre a b d prior x h inputs (permit := permit) value here earlier)

/-- Argument evaluation without through-writes preserves each ordinary
saved subtree. Direct writes reach only the caller's own bindings. -/
theorem RowStart.argument_contents {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts : List (Act (R.setting src))} {prior out : SValuation → Prop} {v : SValuation}
    (h : DescribePremises w permits src env start received)
    (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (noThrough : ∀ ref path wk ver, Act.through ref path wk ver ∉ acts)
    (given : out v) (cover : CoversUnder (R.setting src) (st.applyAll acts) b v)
    {r : String} {d : FormalReads} {z : Place} {keys : List Place}
    (formal : (st.applyAll acts).formal? r = some d) (cap : b.capture d = some (.ref z keys))
    (path : Path) : ownedAt b.store (z.below path) = ownedAt a.store (z.below path) := by
  have full : (p, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rwa [List.append_nil]
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  have last := S.acts h.laws formed (known_along h hg full name).2 taken ⟨v, given⟩
  have known := last.formal formal
  have saved := (last.saved r d known).trans cap
  rw [(unplaced_kept taken ⟨v, given⟩).2.1] at saved
  rw [Place.below, ownedAt_suffix, ownedAt_suffix]
  suffices same : ownedAt b.store z = ownedAt a.store z by rw [same]
  refine along_store (fun c => ownedAt c.store z = ownedAt a.store z) taken
    (fun _ _ _ => rfl) ?_ v given cover
  intro pre act post eq change c next inputs earlier has old x y cov one output after _
  rw [eq] at listed formed noThrough
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have here := S.acts h.laws formed.1 (known_along h hg listed name).2 earlier has
  rw [← (unplaced_kept earlier has).2.1] at saved
  refine Eq.trans ?_ old
  have off : (∀ root ∈ (st.applyAll pre).roots, ∀ q, c.place root.1 = some q →
      ∀ dest, q.covers dest = true → next.store.get? dest = c.store.get? dest) →
      ownedAt next.store z = ownedAt c.store z := fun kept =>
    saved_base_kept (b := next) h.laws here cov (transfer_params h.accepts h.reads h.laws listed)
      (fun f => transfer_versions h.accepts h.reads h.laws listed f) kept known saved
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed post) = true from formed.2)).1
  have named := listed_names h.accepts h.reads h.laws hg name listed act (by simp)
  cases act with
  | constant | leave =>
    have same := congrArg (fun t : ArrivalAt (R.setting src) => t.store) one.1
    change next.store = c.store at same
    apply off
    intro _ _ _ _ _ _
    rw [same]
  | declare =>
    obtain ⟨_, _, put, _, _, _, _, fresh, _⟩ := one
    exact off fun root mem q placed _ below =>
      get?_put_apart put (apart_of_covers (fresh root mem q placed) below)
  | atomic =>
    obtain ⟨_, placement, _, _, _, _, kept, _⟩ := one
    exact off (atomic_observations_kept placement kept)
  | through ref path wk ver => exact (noThrough ref path wk ver (by simp)).elim
  | write root path wk ver =>
    have plain := write_beside h.accepts h.reads h.laws hg name listed named.1
    obtain ⟨_, _, _, edit⟩ := edit_direct h.laws here.wf.wellFormed cov ready named.2 one output.1 after
    have current : (st.applyAll pre).formal? r = some d := by
      rw [Iterations.formal?_known here.wf.wellFormed r, here.knows, known]
    obtain ⟨_, version⟩ := Option.isSome_iff_exists.mp
      (transfer_versions h.accepts h.reads h.laws listed current)
    have capture := (here.saved r d known).symm.trans saved
    simp only [Act.formedIn, Bool.and_eq_true] at ready
    have apart := edit.off_capture h.laws here ready.2 cov current version capture plain
    rw [ownedAt_eq, ownedAt_eq, get?_put_apart edit.put apart]
  | _ => cases change

theorem physical_prefix {acts rest : List (Act (R.setting src))} {prior out : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (row : FnRow R w src g body) (S : RowStart (knownOf R src g) body id st a)
    (types : EntryTypes (R.cells src) a.entry body id)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (initial : ∀ v, prior v → CoversUnder (R.setting src) st a v → Physical R src g body id a) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → Physical R src g body id b := by
  refine along_store (Physical R src g body id) taken initial ?_
  intro pre act post eq change c d inputs earlier given old x y cover one output after _
  rw [eq, List.append_assoc, List.cons_append] at listed
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed (post ++ rest)) = true from formed.2)).1
  have here := S.acts h.laws formed.1 (known_along h hg listed name).2 earlier given
  rw [← (unplaced_kept earlier given).2.1] at types
  exact physical_change h row hg name listed here types old ready change cover one output after

open FormsProof DescribeProof.RootsMade

theorem Physical.untouched (before : Physical R src g body id a)
    (h : DescribePremises w permits src env start received) (state : R.stateAt src p = some st)
    (S : RowStart (knownOf R src g) body id st a) (cover : CoversUnder (R.setting src) st a v)
    (obs : AtFormals st v (Observations body.row a))
    (entry : b.entry = a.entry) (kept : Untouched (R.setting src) st v a b) :
    Physical R src g body id b := by
  refine before.kept entry ?_
  intro r d known base ks saved
  have formal : st.formal? r = some d := by rw [Iterations.formal?_known S.wf.wellFormed r, S.knows, known]
  obtain ⟨ver, _, held, root, _, cap, _⟩ := obs r d formal
  have capturedAt := captured h.laws cover formal root (parameter_roots h.accepts h.reads h.laws state r d formal) cap
  have eq := Option.some.inj (capturedAt.symm.trans ((S.saved r d known).symm.trans saved))
  subst held
  have same : captureContents a.store (.ref base ks) = captureContents b.store (.ref base ks) := by
    refine captureContents_agree _ fun z mem => sameHeld_eq (List.all_eq_true.mp kept.1 z ?_)
    unfold coverPlaces
    exact List.mem_flatMap.mpr ⟨(r, ver), mem_of_lookup _ root, by simp [formal, cap, mem]⟩
  exact same.symm

end Kernel.ReferentVersions
