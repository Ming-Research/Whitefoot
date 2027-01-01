module

public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.DescribeProof.HeldReferences.Entry
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.StateProof.Header.Iterations

/-! # A nested run used as a projection parent (#2272)

Keep the prefix from the standing arrival when witnessing a temporary.
The projection and the slice each divide their own input at the state
where it was used.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs

variable {σ : StateSetting} {S : State σ} {entry a b c : ArrivalAt σ}
  {inputs out mid next : SValuation → Prop} {pre since : List (Act σ)}
  {name : String} {useAct : Act σ}

/-- A range parent needs strict elements only when the generated act
actually divides it. A projection before a slice produces one place. -/
def StrictInput (S : State σ) (a : ArrivalAt σ) (inputs : SValuation → Prop) (x : String) : Prop :=
  ∀ v, inputs v → CoversUnder σ S a v → PassedLive.ParentValid S a v x →
    ∀ g, contentIn (evalAll σ v S) (S.canon x) = some g → StrictRun g

/-- At function entry the residual path must contain a slot index.
An empty residual path can never supply one. -/
theorem StrictRun.argument {sig : EntrySig σ} {x : String} {tx ty : σ.Ty} {p : Place}
    {g : Held} (led : ArgumentsLed σ sig a) (param : (x, tx, true) ∈ sig.params)
    (place : a.place x = some p) (got : a.store.get? p = some g)
    (refers : σ.referent tx = some ty) : StrictRun g := by
  intro rb es ks eq e mem same
  subst g
  subst e
  have index := (led.2 x tx p rb es ks ty param place got refers _ mem).2
  have empty : slotUnder σ ty [] = none := by
    unfold slotUnder
    split <;> simp
  change (slotUnder σ ty (rb.path.drop rb.path.length)).isSome = true at index
  simp [empty] at index

open HeldReferences

/-- Track the version itself. No current holder or later use is
required when a binding passes through a control-flow boundary. -/
def StrictBindings (S : State σ) (v : SValuation) : Prop :=
  ∀ r ver, (r, ver) ∈ S.roots → S.placesKnown ver = true →
    ∀ g, contentIn (evalAll σ v S) ver = some g → StrictRun g

theorem StrictBindings.quiet {T : State σ} {v w : SValuation}
    (was : StrictBindings S v) (wf : WF S) (wt : WF T)
    (q : Quiet S T) (keeps : KeepsInputs S v w) : StrictBindings T w := by
  intro r ver mem known g content
  rw [q.roots] at mem
  have has := has_of_isVer (wf_rootVer wf.wellFormed _ mem)
  rw [known_in wf.wellFormed wt.wellFormed q.adds.nodes has] at known
  rw [content_kept wf.wellFormed wt.wellFormed q.adds.nodes keeps has] at content
  exact was r ver mem known g content

theorem StrictBindings.at_entry (laws : StateLaws σ) {sig : EntrySig σ} {v : SValuation}
    (arrival : EntryArrival σ sig a) (led : ArgumentsLed σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v) :
    StrictBindings (stateAtEntry σ sig).readMeasures v := by
  have more := entry_state laws arrival.1
  have before := entry_cover laws arrival.1 more cover
  refine StrictBindings.quiet (v := v) ?_ (wellFormed_iff.mp (entryRoots_wellFormed laws arrival.1))
    more.2 more.1 (fun _ _ => rfl)
  intro r ver mem known g content
  obtain ⟨t, param⟩ := entry_known arrival.1 mem known
  obtain ⟨p, h, place, got, _, _, reference⟩ := arrival.2.2.2.1 r t true param
  obtain ⟨_, _, ty, _, refers, _⟩ := reference rfl
  rw [(entryRoots_root_mem arrival.1 mem).1] at content
  cases Option.some.inj (content.symm.trans (entryRoots_root_content arrival v before param place got))
  exact StrictRun.argument led param place got refers

theorem StrictBindings.held (laws : StateLaws σ) {v : SValuation} (strict : StrictBindings S v)
    (wf : S.WellFormed = true) (plain : ReferentVersions.PlainBindings S)
    (held : S.holdersOf name ≠ []) (known : S.placesKnown name = true)
    {g : Held} (content : contentIn (evalAll σ v S) (S.canon name) = some g) : StrictRun g := by
  obtain ⟨⟨r, ver⟩, mem⟩ := List.exists_mem_of_ne_nil _ held
  obtain ⟨root, _, same, _⟩ := holder_link_of_plain laws wf plain mem
  refine strict r ver root ?_ g (holder_value wf plain mem content)
  rw [← same]
  unfold State.placesKnown
  rw [known_canon S _ (canon_of_has wf (Iterations.has_of_content content))]
  exact known

/-- The valid holder supplies both the placement and the stored
reference at this cut. No search by equality of referents is needed. -/
theorem StrictInput.of_holder (wf : S.WellFormed = true) (held : S.holdersOf name ≠ [])
    (stored : ∀ v, inputs v → CoversUnder σ S a v → ∀ r ∈ S.holdersOf name, ∀ p,
      a.place r.1 = some p → σ.refValid a.history p.root = true →
      ∀ g, a.store.get? p = some g → StrictRun g) : StrictInput S a inputs name := by
  intro v hv cv valid g content
  have same := canon_of_has wf (Iterations.has_of_content content)
  obtain ⟨r, mem, p, place, live, value⟩ :=
    heldReferenceValid_source (PassedLive.holder_valid_of valid same held) held
  exact stored v hv cv r mem p place live g ((sameHeld_eq value).trans content)

/-- The arguments of a call may consume owners. Any range still
present when its continuation starts was stored at the same place
when the frame started the row. -/
theorem StrictRun.edge_entry {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {c : ArrivalAt (R.setting src)} {ins : SValuation → Prop}
    (reads : R.Reads src) (origin : EdgeFrom R src m prior s f st c ins)
    (admitted : ∃ u, ins u) {p : Place} {g : Held} (got : c.store.get? p = some g)
    (initial : m.store.get? p = some g → StrictRun g) : StrictRun g := by
  cases origin with
  | point => exact initial got
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    have kept := eaten_references taken (WaysKept.call_operands reads into).operands ⟨v, held, covers⟩
    intro rb es ks eq
    subst g
    exact initial (kept p _ got rfl) rb es ks rfl

theorem RunForm.strict_output (laws : StateLaws σ) {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form)
    (wf : S.WellFormed = true) (formed : S.actsFormed form = true)
    (taken : ActsTaken σ S form a b inputs out)
    (prior : ∀ x, source.parent = some x → StrictInput S a inputs x)
    {w : SValuation} (holds : out w) (covers : CoversUnder σ (S.applyAll form) b w)
    {h : Held} (content : contentIn (evalAll σ w (S.applyAll form)) ((S.applyAll form).canon name) = some h) :
    StrictRun h := by
  cases forms with
  | known root path =>
    obtain ⟨_, v, batch, hv, cv, fresh, took, _, value⟩ :=
      IntervalInput.formRange laws wf (RootTypes.formed_cons formed).1 (from_one taken w holds) covers content
    refine StrictRun.interval laws took value ?_
    intro x parent g got
    rw [evalAll_supply v S batch fresh] at got
    refine prior x parent v hv cv (PassedLive.parent_valid ?_ fresh took) g got
    exact Option.mem_toList.mpr parent
  | part parent _ same _ =>
    obtain ⟨_, v, batch, hv, cv, fresh, took, _, value⟩ :=
      IntervalInput.slice laws wf (RootTypes.formed_cons formed).1 (from_one taken w holds) covers content
    refine StrictRun.slice laws took value ?_
    intro g got
    rw [evalAll_supply v S batch fresh] at got
    exact prior parent same v hv cv (PassedLive.parent_valid List.mem_cons_self fresh took) g got
  | below parent tr =>
    let part : Act σ := .refPart ("%" ++ name ++ " base") parent source.below tr
    let slice : Act σ := .slice name (name ++ " length") ("%" ++ name ++ " base")
      source.mode lo hi ty (.sub (.name hi) (.name lo))
    obtain ⟨_, _, _, tail⟩ := taken_split [part] (ys := [slice]) taken
    obtain ⟨ok, rest⟩ := RootTypes.formed_cons formed
    have well := (RootTypes.perform_wf laws (wellFormed_iff.mp wf) ok).wellFormed
    obtain ⟨_, _, _, _, _, _, took, _, value⟩ :=
      IntervalInput.slice laws well (RootTypes.formed_cons rest).1 (from_one tail w holds) covers content
    refine StrictRun.slice laws took value ?_
    intro g got rb es ks eq
    subst g
    exact False.elim (RunOrigins.part_not_range laws wf ok got)

/-- Follow the same value through the operands between the inner
formation and the outer projection. -/
theorem RunForm.strict_after (laws : StateLaws σ) {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form)
    (wf : S.WellFormed = true) (formed : S.actsFormed (form ++ since) = true)
    (taken : ActsTaken σ S (form ++ since) a b inputs out)
    (still : ∀ x ∈ since, steady x = true)
    (prior : ∀ x, source.parent = some x → StrictInput S a inputs x) :
    StrictInput (S.applyAll (form ++ since)) b out name := by
  intro w holds covers _ h content
  rw [State.applyAll_append] at covers content
  obtain ⟨first, rest⟩ := RootTypes.formed_append formed
  obtain ⟨_, _, made, tail⟩ := taken_split form taken
  obtain ⟨v, hv, cv, later⟩ := later_of_acts laws tail (acts_wellFormed laws wf first) rest still w holds covers
  have typed : ∃ t, RootTypes.valueTy (S.applyAll form) name = some t := by
    obtain ⟨init, last, eq, main⟩ := forms.last
    rw [eq] at first ⊢
    rw [State.applyAll_append]
    obtain ⟨before, final⟩ := RootTypes.formed_append first
    exact main_typed laws (acts_wellFormed laws wf before) main (RootTypes.formed_cons final).1
  obtain ⟨_, type⟩ := typed
  unfold RootTypes.valueTy at type
  rw [later.names name (RootTypes.known_of_ty (st := S.applyAll form) (x := name) type), later.content (has_of_tyOf type)] at content
  exact forms.strict_output laws wf first made prior hv cv content

/-- The parent is live at every covered input to the next act. -/
def LiveInput (S : State σ) (entry : ArrivalAt σ) (inputs : SValuation → Prop)
    (pre : List (Act σ)) (b : ArrivalAt σ) (out : SValuation → Prop) (name : String) : Prop :=
  ∀ v, out v → CoversUnder σ (S.applyAll pre) b v →
    LiveReference S entry inputs pre b out v name

private theorem live_production (laws : StateLaws σ) {act : Act σ}
    (first : ActsTaken σ S pre entry a inputs mid)
    (wf : (S.applyAll pre).WellFormed = true)
    (formed : (S.applyAll pre).actsFormed (act :: since) = true)
    (arg : Formed.argumentAct act = true) (makes : act.makesReference? = some name)
    (fresh : ∀ root path, act ≠ .read name root path)
    (taken : ActsTaken σ (S.applyAll pre) (act :: since) a b mid out)
    (safe : ∀ x ∈ since, x.mayEnd = false)
    (parents : ∀ x ∈ act.divides, (S.applyAll pre).holdersOf x ≠ [] ∨ LiveInput S entry inputs pre a mid x)
    (used : ActsTaken σ ((S.applyAll pre).applyAll (act :: since)) [useAct] b c out next)
    (divides : name ∈ useAct.divides) :
    LiveInput S entry inputs (pre ++ act :: since) b out name := by
  obtain ⟨one, rest⟩ := RootTypes.formed_cons formed
  obtain ⟨gives, new, how⟩ := PassedLive.makes_new one arg makes fun r p eq => (fresh r p eq).elim
  have has := how.resolve_left fun ⟨r, eq⟩ => fresh r [] eq
  have after := (RootTypes.perform_wf laws (wellFormed_iff.mp wf) one).wellFormed
  have later := keepsNames_acts laws since after rest
  have canon : (S.applyAll (pre ++ act :: since)).canon name = name := by
    rw [State.applyAll_append]
    exact (later.canon (.inl has)).trans (canon_of_has after has)
  obtain ⟨d, vals, made, tail⟩ := taken_split [act] (ys := since) taken
  intro v holds covers
  rw [State.applyAll_append] at covers
  obtain ⟨_, freshInputs, took⟩ := prepare_one used v holds covers
  have valid := PassedLive.parent_valid divides freshInputs took
  have here := canon
  rw [State.applyAll_append] at here
  obtain ⟨h, content⟩ := valid.content (congrArg ((S.applyAll pre).applyAll (act :: since)).canon here)
  refine .made pre since act a d b mid vals out v name h first made gives
    (by rw [canon]; exact new) (by rw [canon]; exact has) ?_ ?_ (PassedLive.taken_unended safe tail)
  · intro x mem u admitted before
    rcases parents x mem with holders | live
    · obtain ⟨_, supply, step⟩ := prepare_one made u admitted before
      exact .held _ _ _ _ _ (PassedLive.holder_valid_of (PassedLive.parent_valid mem supply step)
        (canon_of_has wf (PassedLive.parent_known one mem)) holders) holders
    · exact live u admitted before
  · rw [State.applyAll_append]
    exact content

/-- The inner run starts at its own base read. If a projection precedes
the slice, that intermediate reference is live by its production even
though no binding holds it. -/
theorem RunForm.live_input (laws : StateLaws σ) {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form)
    (first : ActsTaken σ S pre entry a inputs mid)
    (wf : (S.applyAll pre).WellFormed = true)
    (formed : (S.applyAll pre).actsFormed (form ++ since) = true)
    (taken : ActsTaken σ (S.applyAll pre) (form ++ since) a b mid out)
    (safe : ∀ x ∈ since, x.mayEnd = false)
    (held : ∀ x, source.parent = some x → (S.applyAll pre).holdersOf x ≠ [])
    (used : ActsTaken σ ((S.applyAll pre).applyAll (form ++ since)) [useAct] b c out next)
    (divides : name ∈ useAct.divides) :
    LiveInput S entry inputs (pre ++ (form ++ since)) b out name := by
  cases forms with
  | known root path =>
    refine live_production laws first wf (name := name) (since := since) formed rfl rfl
      (fun _ _ bad => by cases bad) taken safe ?_ used divides
    exact fun x mem => .inl (held x (Option.mem_toList.mp mem))
  | part parent _ same _ =>
    refine live_production laws first wf (name := name) (since := since) formed rfl rfl
      (fun _ _ bad => by cases bad) taken safe ?_ used divides
    intro x mem
    have eq : x = parent := List.mem_singleton.mp mem
    subst x
    exact .inl (held parent same)
  | below parent tr _ same _ _ =>
    let part : Act σ := .refPart ("%" ++ name ++ " base") parent source.below tr
    let slice : Act σ := .slice name (name ++ " length") ("%" ++ name ++ " base")
      source.mode lo hi ty (.sub (.name hi) (.name lo))
    obtain ⟨d, vals, projection, remaining⟩ := taken_split [part] (ys := slice :: since) taken
    obtain ⟨e, more, sliced, _⟩ := taken_split [slice] (ys := since) remaining
    obtain ⟨one, rest⟩ := RootTypes.formed_cons (a := part) (as := slice :: since) formed
    have live : LiveInput S entry inputs (pre ++ [part]) d vals ("%" ++ name ++ " base") := by
      refine live_production laws first wf (name := "%" ++ name ++ " base") (act := part) (since := [])
        (by simp [State.actsFormed, one]) rfl rfl (fun _ _ bad => by unfold part at bad; cases bad)
        projection (fun _ mem => by cases mem) ?_ sliced List.mem_cons_self
      intro x mem
      have eq : x = parent := List.mem_singleton.mp mem
      subst x
      exact .inl (held parent same)
    change LiveInput S entry inputs (pre ++ ([part] ++ (slice :: since))) b out name
    rw [← List.append_assoc]
    refine live_production laws (first.append projection) (act := slice) (since := since)
      (useAct := useAct) (c := c) (next := next)
      ?_ ?_ rfl rfl (fun _ _ bad => by unfold slice at bad; cases bad) ?_ safe ?_ ?_ divides
    · rw [State.applyAll_append]
      exact (RootTypes.perform_wf laws (wellFormed_iff.mp wf) one).wellFormed
    · rw [State.applyAll_append]
      exact rest
    · rw [State.applyAll_append]
      exact remaining
    · intro x mem
      have eq : x = "%" ++ name ++ " base" := List.mem_singleton.mp mem
      subst x
      exact .inr live
    · rw [State.applyAll_append]
      exact used

/-- An interval checks the parent's type against its own reference
type. The actual range operation also had to find its referent. -/
private theorem single_range_parent {act : Act σ} {v : SValuation} (laws : StateLaws σ)
    (formed : act.formedIn S = true) (taken : ActTaken σ S v a b act) :
    PassedLive.RangeParents S [act] := by
  intro first rest x len root path ty mode lo hi parent e eq _
  cases first with
  | cons =>
    have size := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at size
    omega
  | nil =>
    have is := (List.cons.inj eq).1
    subst act
    obtain ⟨_, _, atRange, _⟩ := id taken
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨_, same⟩, _⟩ := formed.2.2
    change ((S.tyOf (S.canon parent)).bind σ.referent).isSome = true
    rw [HeldReferences.sameTy_some laws same, Option.bind_some]
    unfold rangeAt at atRange
    dsimp only [Id.run, pure, bind] at atRange
    split at atRange
    · cases h : σ.referent ty with
      | some => rfl
      | none => rw [h] at atRange; cases atRange
    · cases atRange

theorem RunForm.divides_first {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi x : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form) (parent : source.parent = some x) :
    ∃ act rest, form = act :: rest ∧ x ∈ act.divides := by
  cases forms with
  | known => exact ⟨_, _, rfl, Option.mem_toList.mpr parent⟩
  | part y _ same _ | below y _ _ same _ _ =>
    cases Option.some.inj (same.symm.trans parent)
    exact ⟨_, _, rfl, List.mem_cons_self⟩

theorem RunForm.parent_known {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi x : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form) (parent : source.parent = some x)
    (formed : S.actsFormed form = true) : S.placesKnown x = true := by
  cases forms with
  | known =>
    have ok := (RootTypes.formed_cons formed).1
    simp only [Act.formedIn, parent, Bool.and_eq_true] at ok
    exact ok.2.2.1.1.2
  | part y _ same _ | below y _ _ same _ _ =>
    cases Option.some.inj (same.symm.trans parent)
    have ok := (RootTypes.formed_cons formed).1
    simp only [Act.formedIn, Bool.and_eq_true] at ok
    exact ok.1.2

/-- The base of the first range in a place has no earlier range
step. A parent therefore comes from a binding read. The formation
itself witnesses the referent type needed to exclude an unheld alias. -/
theorem RunActsOf.inner_held {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {source : RunSource} {lo hi : String} {ty : (R.setting src).Ty}
    {st : State (R.setting src)} {initial before after : ArrivalAt (R.setting src)}
    {ins vals final : SValuation → Prop}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty source form)
    {pr : String} {x : Tok} {above : List Tree} {step : Tree}
    (plain : ∀ k ∈ above, hasNode k.kids "range_tail" = false)
    (borrowed : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run)
    (edge : Kernel.OnEdge R src m prior s f ((bs ++ ls ++ us) ++ (form ++ later)) st initial ins)
    (first : ActsTaken (R.setting src) st (bs ++ ls ++ us) initial before ins vals)
    (made : ActsTaken (R.setting src) (st.applyAll (bs ++ ls ++ us)) form before after vals final)
    (input : ∃ v, vals v ∧ CoversUnder (R.setting src) (st.applyAll (bs ++ ls ++ us)) before v) :
    ∀ parent, source.parent = some parent → (st.applyAll (bs ++ ls ++ us)).holdersOf parent ≠ [] := by
  intro parent from_ empty
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨_, root, tail, scope, read⟩ :=
    first_range_read plain borrowed parts.base (parent_through parts.source from_)
  have own := (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
  have starts : FirstRead st (bs ++ ls ++ us) parent :=
    ⟨root, tail ++ ls ++ us, own, by rw [read]; rfl⟩
  have evals : Formed.ArgumentActs (bs ++ ls ++ us) := by
    have walks := Formed.argument_walks rd fuel
    intro act mem
    rcases List.mem_append.mp mem with left | upper
    · rcases List.mem_append.mp left with base | lower
      · exact walks.place _ _ _ parts.base act base
      · exact walks.atom _ _ _ parts.lower act lower
    · exact walks.atom _ _ _ parts.upper act upper
  obtain ⟨act, rest, rfl, divides⟩ := parts.forms.divides_first from_
  obtain ⟨_, _, one, _⟩ := taken_split [act] (ys := rest) made
  obtain ⟨v, holds, covers⟩ := input
  obtain ⟨_, _, took⟩ := prepare_one one v holds covers
  have formed := (onEdge_after edge first).formed prem.accepts prem.reads prem.laws
  have ok := (RootTypes.formed_cons (a := act) (as := rest ++ later) formed.2).1
  have ranges := single_range_parent prem.laws ok took
  have typed := PassedLive.parent_type (first := []) (rest := []) (act := act)
    prem.laws ranges ok took divides empty
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp typed
  obtain ⟨_, type, refers⟩ := Option.bind_eq_some_iff.mp found
  exact given.divided_held (act := act) (rest := rest ++ later) edge first evals starts divides
    holds covers type refers empty

end Kernel.DescribeProof
