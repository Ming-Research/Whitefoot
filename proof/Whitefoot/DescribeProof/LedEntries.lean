module

public import Whitefoot.DescribeProof.LedChecked
public import Whitefoot.DescribeProof.LedParameters
public import Whitefoot.StateProof.Join

/-!
# Integer operands from a function's entry (#2191)

An entry comparison can use a read allocated after the parameter was
reassigned. Carry the original version, not the set of read nodes.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.Extend StateProof.Iterations
open DescribeProof DescribeProof.KnownReferents FormsProof

variable {σ : StateSetting} {st T : State σ} {v w : SValuation} {params : List String}

/-- The offset operands and integer entry reads at a cut that has
evaluated the subscripts of the path. -/
structure OperandsAt (st : State σ) (v : SValuation) (d : FormalReads) (path : SPath) : Prop where
  offsets : ∀ i ∈ path.subscripts, st.readsVal i = true ∧ ValueTyped st v i
  entries : ∀ n ∈ st.nodes, ∀ x ∈ d.params, n.kind = .val (.read (entryVerName x) []) →
    (σ.range n.ty).isSome = true →
    ∃ h, contentIn (evalAll σ v st) n.name = some h ∧ typedHeld σ h n.ty = true

/-- Transport typing from the actual use. Only the names of the offsets
must already be readable at the check. No typing assumption on an
unrelated valuation of the earlier state is needed. -/
theorem OperandsAt.before {check st : State σ} {u v : SValuation} {d : FormalReads} {path : SPath}
    (now : OperandsAt st v d path) (after : st.WellFormed = true) (past : Earlier check u st v)
    (names : ∀ i ∈ path.subscripts, check.readsVal i = true ∧ st.canon i = check.canon i) :
    OperandsAt check u d path := by
  constructor
  · intro i mem
    obtain ⟨read, same⟩ := names i mem
    have has := has_of_isVal (show check.isVal (check.canon i) = true from read)
    refine ⟨read, ?_⟩
    intro h t content type
    rw [past.value has, ← same] at content
    rw [JoinCovered.within_tyOf after past.sub has, ← same] at type
    exact (now.offsets i mem).2 h t content type
  · intro n mem x param kind range
    rw [past.content n mem]
    exact now.entries n (past.sub n mem) x param kind range

/-- The original parameter values, even if their current versions differ. -/
def EntryValues (st : State σ) (v : SValuation) (params : List String) : Prop :=
  ∀ x ∈ params, ∃ h ty, contentIn (evalAll σ v st) (entryVerName x) = some h ∧
    st.tyOf (entryVerName x) = some ty ∧ typedHeld σ h ty = true

theorem EntryValues.initial {sig : EntrySig σ} {a b : ArrivalAt σ} (arrived : EntryArrival σ sig b)
    (entry : a.entry = b.entry) (place : a.place = b.place)
    (covered : CoversUnder σ st a v) (wf : WF st)
    (roots : ∀ x ∈ sig.params.map (·.1), (x, entryVerName x) ∈ st.roots ∧ st.formal? x = none) :
    EntryValues st v (sig.params.map (·.1)) := by
  intro x mem
  obtain ⟨root, ordinary⟩ := roots x mem
  obtain ⟨⟨y, t, ref⟩, param, rfl⟩ := List.mem_map.1 mem
  obtain ⟨p, h, placed, held, _⟩ := arrived.2.2.2.1 y t ref param
  obtain ⟨q, at_, agree⟩ := covered.2.2.2.1 (y, entryVerName y) root
  rw [place] at at_
  have eq : p = q := Option.some.inj (placed.symm.trans at_)
  subst q
  change RootAgreement st (evalAll σ v st) a.entry a.store y (entryVerName y) p at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  obtain ⟨ty, type⟩ := tyOf_of_has (has_of_isVer (wf.rootsVer _ root))
  have first : a.entry.get? p = some h := by rw [entry, arrived.2.1, held]
  obtain ⟨same, fits⟩ := agree.2.2 (has_of_isVer (wf.rootsVer _ root))
  exact ⟨h, ty, same.symm.trans first, type, fits h ty first type⟩

theorem EntryValues.roots (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (arrived : EntryArrival σ sig a) (covered : CoversUnder σ (entryRoots σ sig) a v) :
    EntryValues (entryRoots σ sig) v (sig.params.map (·.1)) := by
  apply EntryValues.initial arrived rfl rfl covered (wellFormed_iff.1 (entryRoots_wellFormed laws arrived.1))
  intro x mem
  obtain ⟨⟨y, t, ref⟩, param, rfl⟩ := List.mem_map.1 mem
  exact ⟨entryRoots_root_param arrived.1 param, formal?_of_name (entryRoots_names_param arrived.1 param)⟩

theorem EntryValues.along (values : EntryValues st v params) (after : T.WellFormed = true)
    (past : Earlier st v T w) : EntryValues T w params := by
  intro x mem
  obtain ⟨h, ty, held, type, fits⟩ := values x mem
  have has := has_of_content held
  exact ⟨h, ty, (past.value has).symm.trans held,
    (JoinCovered.within_tyOf after past.sub has).symm.trans type, fits⟩

theorem EntryValues.acts (laws : StateLaws σ) {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    {acts : List (Act σ)} (taken : ActsTaken σ st acts a b prior out)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (values : ∀ u, prior u → CoversUnder σ st a u → EntryValues st u params)
    (held : out w) (covered : CoversUnder σ (st.applyAll acts) b w) :
    EntryValues (st.applyAll acts) w params := by
  obtain ⟨u, input, covers, past⟩ := earlier laws taken well formed held covered
  exact (values u input covers).along (acts_wellFormed laws well formed) past

theorem EntryValues.kept (values : EntryValues st v params) (well : st.WellFormed = true)
    (after : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (kept : KeepsInputs st v w) :
    EntryValues T w params :=
  values.along after ⟨sub, fun n mem => (kept n mem).trans (content_sub w well after sub n mem).symm⟩

theorem EntryValues.called (laws : StateLaws σ) {info : CallInfo σ} {a b : ArrivalAt σ}
    {prior : SValuation → Prop} {result : Held} (well : st.WellFormed = true)
    (formed : info.formedIn st = true)
    (values : ∀ u, prior u → CoversUnder σ st a u → EntryValues st u params)
    (from_ : FromCall st info a b result prior w) :
    EntryValues (callContinuation σ st info) w params := by
  obtain ⟨u, input, covered, kept⟩ := from_.1
  obtain ⟨sub, after⟩ := (transfersExtend σ (fun _ _ => false) laws).2.2.2.2.1 st info well formed
  exact (values u input covered).kept well after sub.1.1 kept

/-- A whole read of an entry version has that version's type. Its
range filter therefore retains the parameter value. -/
theorem EntryValues.read (values : EntryValues st v params) (laws : StateLaws σ)
    (well : st.WellFormed = true) {x : String} (param : x ∈ params) {n : SNode σ}
    (mem : n ∈ st.nodes) (kind : n.kind = .val (.read (entryVerName x) [])) :
    ∃ h, contentIn (evalAll σ v st) n.name = some h ∧ typedHeld σ h n.ty = true := by
  obtain ⟨h, ty, held, type, fits⟩ := values x param
  have checked := (wellFormed_iff.1 well).kinds n mem
  simp only [kindOk, kind, type, Option.bind_some, pathTy, Option.any_some, Bool.and_eq_true] at checked
  have eq := laws.same_ty ty n.ty checked.2
  subst ty
  refine ⟨h, ?_, fits⟩
  rw [node_content well v mem, evalNode_val kind]
  have content : nodeContent σ v (evalAll σ v st) st.tyOf n = some h := by
    unfold nodeContent
    rw [kind]
    exact held
  rw [content]
  exact filter_some_of (inTypeRange_of_typedHeld fits)

/-- The descriptor lists this function's parameters, including those
that are used only in a computed contract position. -/
theorem descriptor_params {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound}
    (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true)
    {root : String} {d : FormalReads} (mem : (root, d) ∈ (sourceFixes (prm.storage src) sp f).known) :
    d.params = f.params := by
  obtain ⟨sig', entry', _, params, _⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  rw [(source_entry reads hf entry).known, (entryRoots_shape formed).known] at mem
  obtain ⟨p, _, eq⟩ := List.mem_map.1 mem
  have same : formalReads σ sig p.1 = d := congrArg Prod.snd eq
  rw [← same]
  exact params

theorem EntryValues.operands {R : Reader} {src : SourceProgram}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {p : SPt} {initial : State (R.setting src)} {done post : List (Act (R.setting src))}
    (transfer : (p, some initial, done ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (fn : p.fn = f.name) (values : EntryValues (initial.applyAll done) v f.params)
    {r : String} {d : FormalReads} (formal : (initial.applyAll done).formal? r = some d)
    {path : SPath} (offsets : ∀ i ∈ path.subscripts, (initial.applyAll done).readsVal i = true ∧
      ValueTyped (initial.applyAll done) v i) : OperandsAt (initial.applyAll done) v d path := by
  obtain ⟨wf, good⟩ := good_along (G := sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p initial _ done post transfer fn rfl
  rw [formal_known wf, good.known] at formal
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  have same := descriptor_params reads hf entry (RootTypes.entry_formed placed entry) (mem_of_lookup _ formal)
  refine ⟨offsets, ?_⟩
  intro n mem x param kind _
  rw [same] at param
  exact values.read laws wf.wellFormed param mem kind

end Kernel.LedAlike
