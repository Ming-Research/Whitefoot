module

public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
public import Whitefoot.DescribeProof.ReferentVersions.WrittenSpots
public import Whitefoot.DescribeProof.Returns.ObservationPhysical

/-!
# The written parameters' places at each arrival (#2263)

What the parameters a row writes refer to is typed where the activation begins
(`spots_entry`): the entry types each argument, and the steps that lead to a written one
start at a root of its own store. It stays typed along the acts of the activation
(`spots_prefix`) and where another strand's step leaves what the state reads as it was
(`SpotsTyped.untouched`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Writes FormsProof DescribeProof DescribeProof.FormalsApart
open DescribeProof.RootsMade
open DescribeProof.HeldReferences (Aligned ledFrom_split)
open DescribeProof.ReferencesSelect (leads_congr)

section Stores

variable {σ : StateSetting} {s t : Store} {A : Place → σ.Ty → Prop}

theorem aligned_kept (aligned : Aligned σ s A) (same : ∀ x tx, A x tx → ownedAt t x = ownedAt s x) :
    Aligned σ t A := by
  intro u tu x tx hu hx over
  obtain ⟨q, eq, way⟩ := aligned u tu x tx hu hx over
  refine ⟨q, eq, leads_congr way fun d _ _ => ?_⟩
  show (ownedAt t ⟨u.root, u.path ++ d⟩).bind Owned.tag? = (ownedAt s ⟨u.root, u.path ++ d⟩).bind Owned.tag?
  rw [ownedAt_suffix, ownedAt_suffix, same u tu hu]

/-- Steps lead from one to another of the places they lead to from the roots of a store. -/
theorem led_aligned (laws : StateLaws σ) {T : Root → Option σ.Ty} (led : ∀ x tx, A x tx → PlaceLed σ T s x tx) :
    Aligned σ s A := by
  intro u tu x tx hu hx over
  obtain ⟨t1, r1, l1⟩ := led u tu hu
  obtain ⟨t2, r2, l2⟩ := led x tx hx
  have root : x.root = u.root := (covers_iff.1 over).1
  rw [root] at r2 l2
  obtain rfl := Option.some.inj (r1.symm.trans r2)
  have h1 : LedFrom σ s ⟨u.root, []⟩ t1 u tu := ⟨u.path, rfl, l1⟩
  have h2 : LedFrom σ s ⟨u.root, []⟩ t1 x tx := ⟨x.path, by rw [← root]; rfl, l2⟩
  exact ledFrom_split laws h1 h2 over

/-- What a capture holds has values of its types. -/
theorem captured_typed {ty tx : σ.Ty} {mode : Option RangeMode} {q x : Place} {c : Held}
    (typed : captureTyped σ ty mode s q c = true) (mem : (x, tx) ∈ c.typedPlaces ty) :
    ∃ w, ownedAt s x = some w ∧ σ.typed w tx = true := by
  cases c with
  | owned => cases mem
  | ref z ks =>
    cases List.mem_singleton.1 mem
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨w, holds, ok⟩ := (Option.any_eq_true _ _).1 typed.2
    rw [typed.1.2] at holds
    exact ⟨w, holds, typed_of_typedHeld ok⟩
  | range z es ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨el, elem, all⟩ := (Option.any_eq_true _ _).1 typed.2
    obtain ⟨el', isEl, inside⟩ := List.mem_flatMap.1 mem
    obtain rfl := Option.some.inj (elem.symm.trans (Option.mem_toList.1 isEl))
    obtain ⟨z', at_, eq⟩ := List.mem_map.1 inside
    cases eq
    obtain ⟨w, holds, ok⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all x at_)).2
    exact ⟨w, holds, typed_of_typedHeld ok⟩

end Stores

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {a b : ArrivalAt (R.setting src)}
  {st : State (R.setting src)} {u v : SValuation} {p : SPt}

/-- The type of what a parameter of the function refers to. -/
def ReferentOf (R : Reader) (src : SourceProgram) (g : SourceFn) (r : String) (ty : (R.setting src).Ty) : Prop :=
  ∃ sig x xty, (R.stateParams src).entry g = some sig ∧ (x, xty, true) ∈ sig.params ∧
    (R.setting src).referent xty = some ty ∧ (knownOf R src g).lookup r = some (formalReads (R.setting src) sig x)

/-- It is the type a state of the function has for that. -/
theorem referent_of {pre post : List (Act (R.setting src))} (h : DescribePremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (name : p.fn = g.name) (S : RowStart (knownOf R src g) body id (st.applyAll pre) a) :
    ∀ r d old ty, (st.applyAll pre).formal? r = some d → (st.applyAll pre).rootVer r = some old →
      (st.applyAll pre).tyOf old = some ty → ReferentOf R src g r ty := by
  intro r d old ty formal root type
  obtain ⟨sig, x, xty, atSig, param, referent, eq, _⟩ := referent_fixed h.static hg listed name formal root type
  exact ⟨sig, x, xty, atSig, param, referent, eq ▸ S.formal formal⟩

/-- The places the row writes under, as the activation was given them. -/
abbrev Spots (R : Reader) (src : SourceProgram) (g : SourceFn) (body : Body R.BodyTy) (id : ActId) (entry : Store) :
    Place → (R.setting src).Ty → Prop :=
  WrittenSpot (R.setting src) body.row (knownOf R src g) entry id (ReferentOf R src g)

/-- They hold values of their types, and steps of types lead between any two of them. -/
def SpotsTyped (R : Reader) (src : SourceProgram) (g : SourceFn) (body : Body R.BodyTy) (id : ActId)
    (a : ArrivalAt (R.setting src)) : Prop :=
  Aligned (R.setting src) a.store (Spots R src g body id a.entry) ∧
    SpotsHeld (R.setting src) a.store (Spots R src g body id a.entry)

theorem SpotsTyped.kept (before : SpotsTyped R src g body id a) (entry : b.entry = a.entry)
    (same : ∀ r d, (knownOf R src g).lookup r = some d → ∀ c,
      a.entry.root? (.binding id (entryName d.parameter)) = some c → ∀ x ∈ heldPlaces c,
      ownedAt b.store x = ownedAt a.store x) : SpotsTyped R src g body id b := by
  unfold SpotsTyped
  rw [entry]
  have each : ∀ x tx, Spots R src g body id a.entry x tx → ownedAt b.store x = ownedAt a.store x := by
    rintro x tx ⟨r, d, _, c, known, _, saved, _, mem⟩
    exact same r d known c saved x (typed_held mem)
  exact ⟨aligned_kept before.1 each, before.2.kept each⟩

/-- An act that keeps the contents below the state's roots keeps them. -/
theorem SpotsTyped.off (before : SpotsTyped R src g body id a) (laws : StateLaws (R.setting src))
    (S : RowStart (knownOf R src g) body id st a) (cover : CoversUnder (R.setting src) st a v)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (versions : ∀ {r d}, st.formal? r = some d → (st.rootVer r).isSome = true) (entry : b.entry = a.entry)
    (kept : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → ∀ z, p.covers z = true → b.store.get? z = a.store.get? z) :
    SpotsTyped R src g body id b :=
  before.kept entry fun _ _ known _ saved _ given => saved_kept laws S cover params versions kept known saved given

/-! ## The acts of the activation -/

theorem spots_change {pre post : List (Act (R.setting src))} {act : Act (R.setting src)}
    (h : DescribePremises w permits src env start received) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src))
    (S : RowStart (knownOf R src g) body id (st.applyAll pre) a) (before : SpotsTyped R src g body id a)
    (formed : act.formedIn (st.applyAll pre) = true) (change : act.quiet = false)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (taken : ActTaken (R.setting src) (st.applyAll pre) v a b act)
    (output : ActOutput (st.applyAll pre) act v u)
    (after : CoversUnder (R.setting src) ((st.applyAll pre).perform act) b u)
    (filled : act.writes = true → WritesFilled (st.applyAll pre) v a act) : SpotsTyped R src g body id b := by
  have entry := (FormsProof.act_keeps taken).1
  have well := S.wf.wellFormed
  have selected := row.selected h hg listed name
  have versions : ∀ r d, (st.applyAll pre).formal? r = some d → ((st.applyAll pre).rootVer r).isSome = true :=
    fun _ _ formal => transfer_versions h.accepts h.reads h.laws listed formal
  have types := referent_of h hg listed name S
  have off := before.off h.laws S cover (transfer_params h.accepts h.reads h.laws listed)
    (fun formal => versions _ _ formal) entry
  cases act with
  | write root path wk ver =>
    obtain ⟨known, own⟩ := filled rfl
    obtain ⟨_, _, _, edit⟩ := edit_direct h.laws well cover formed known taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    unfold SpotsTyped
    rw [entry]
    exact edit.spots h.laws S formed.2 cover after output.1 selected versions types
      (fun formal => by rw [own] at formal; cases formal) before.1 before.2
  | through ref path wk ver =>
    obtain ⟨known, fills⟩ := filled rfl
    obtain ⟨_, _, _, _, goes, edit⟩ := edit_through well cover formed known taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    unfold SpotsTyped
    rw [entry]
    exact edit.spots h.laws S formed.1.2 cover after output.1 selected versions types
      (fun _ => fills _ _ _ goes (by
        rw [← FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) output.1]
        exact edit.gave)) before.1 before.2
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

/-- What the written parameters refer to stays typed along the acts the activation takes. -/
theorem spots_prefix {acts rest : List (Act (R.setting src))} {prior out : SValuation → Prop}
    (h : DescribePremises w permits src env start received) (row : FnRow R w src g body)
    (S : RowStart (knownOf R src g) body id st a) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out) (fills : FillsAt st acts a prior)
    (initial : SpotsTyped R src g body id a) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → SpotsTyped R src g body id b := by
  refine along_store (SpotsTyped R src g body id) taken (fun _ _ _ => initial) ?_
  intro pre act post eq change c d inputs earlier given old x y cover one output after supplied
  have filled : act.writes = true → WritesFilled (st.applyAll pre) x c act := by
    intro writes
    obtain ⟨x0, batch, here, fresh, same⟩ := supplied
    subst same
    exact fills pre act post eq writes c d inputs earlier x0 batch here fresh cover one
  rw [eq, List.append_assoc, List.cons_append] at listed
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed (post ++ rest)) = true from formed.2)).1
  have here := S.acts h.laws formed.1 (known_along h hg listed name).2 earlier given
  exact spots_change h row hg name listed here old ready change cover one output after filled

/-! ## Where the activation begins, and between its own steps -/

/-- What the row of a function's body writes, the setting's row of the function does. -/
theorem FnRow.row_writes (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {e : RowEntry} (mem : e ∈ body.row) (cat : e.cat = .writes) :
    ∃ region, (e.path.param, region) ∈ (R.setting src).rowWrites g.name := by
  letI := R.bodyTypes src
  obtain ⟨i, j, fn, b, n, o, node, _, view, same⟩ := row
  unfold OverlapAt.sameRow at same
  obtain ⟨c, hc, is⟩ := List.any_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 same).2 e mem)
  unfold OverlapAt.sameEntry at is
  rw [Bool.and_eq_true, Bool.and_eq_true] at is
  have kind : c.cat = .writes := by
    have eq := eq_of_beq is.1.1
    rw [cat] at eq
    simpa using eq.symm
  obtain ⟨region, listed, _⟩ := boundary_region H hg node view hc kind
  exact ⟨region, by rw [eq_of_beq is.1.2]; exact listed⟩

theorem spots_entry (h : DescribePremises w permits src env start received) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) (S : RowStart (knownOf R src g) body id st a) {sig : EntrySig (R.setting src)}
    (atSig : (R.stateParams src).entry g = some sig) (arrival : EntryArrival (R.setting src) sig a)
    (led : ArgumentsLed (R.setting src) sig a) : SpotsTyped R src g body id a := by
  obtain ⟨T, _, given⟩ := led.1
  have each : ∀ x tx, Spots R src g body id a.entry x tx →
      PlaceLed (R.setting src) T a.store x tx ∧ ∃ w, ownedAt a.store x = some w ∧ (R.setting src).typed w tx = true := by
    rintro x tx ⟨r, d, ty, c, known, ⟨sig', x0, xty, other, param, referent, found⟩, saved, ⟨e, he, cat, named, _⟩, mem⟩
    obtain rfl := Option.some.inj (atSig.symm.trans other)
    obtain rfl := Option.some.inj (known.symm.trans found)
    obtain ⟨q, held, place, there, _, _, refers⟩ := arrival.2.2.2.1 x0 xty true param
    obtain ⟨_, z, rty, _, referent', captured⟩ := refers rfl
    obtain rfl := Option.some.inj (referent.symm.trans referent')
    have cap : a.capture (formalReads (R.setting src) sig x0) = some held := by
      show (a.place x0).bind a.entry.get? = some held
      rw [place, Option.bind_some, arrival.2.1]
      exact there
    obtain rfl := Option.some.inj (saved.symm.trans ((S.saved r _ known).trans cap))
    rw [arrival.2.1] at captured
    refine ⟨?_, captured_typed captured mem⟩
    rcases given x0 xty q c ty param place there referent (x, tx) mem with way | ⟨none_, _⟩
    · exact way
    obtain ⟨region, listed⟩ := row.row_writes h.static hg he cat
    obtain ⟨sig2, atSig2, fnName, _⟩ := h.reads.entry g hg
    obtain rfl := Option.some.inj (atSig.symm.trans atSig2)
    rw [named, ← fnName] at listed
    exact absurd listed (none_ region)
  exact ⟨led_aligned h.laws fun x tx spot => (each x tx spot).1, fun x tx spot => (each x tx spot).2⟩

/-- A step of another strand keeps them, since the state reads the contents of each. -/
theorem SpotsTyped.untouched (before : SpotsTyped R src g body id a)
    (h : DescribePremises w permits src env start received) (state : R.stateAt src p = some st)
    (S : RowStart (knownOf R src g) body id st a) (cover : CoversUnder (R.setting src) st a v)
    (entry : b.entry = a.entry) (kept : Untouched (R.setting src) st v a b) : SpotsTyped R src g body id b := by
  refine before.kept entry ?_
  intro r d known c saved x given
  have formal : st.formal? r = some d := by rw [Iterations.formal?_known S.wf.wellFormed r, S.knows, known]
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (state_versions h.accepts h.reads h.laws state formal)
  have mem := mem_of_lookup _ root
  obtain ⟨q, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨held, _, parts⟩ := Iterations.formalParts_of h.laws agree
  have cap := captured h.laws cover formal root (parameter_roots h.accepts h.reads h.laws state r d formal) parts.capture
  obtain rfl := Option.some.inj (cap.symm.trans ((S.saved r d known).symm.trans saved))
  have same : a.store.get? x = b.store.get? x := by
    refine sameHeld_eq (List.all_eq_true.mp kept.1 x ?_)
    unfold coverPlaces
    exact List.mem_flatMap.mpr ⟨(r, ver), mem, by simp [formal, parts.capture, given]⟩
  simp only [ownedAt, same]

end Kernel.ReferentVersions
