module

public import Whitefoot.RowActsStatements.HostReferences
public import Whitefoot.OwnProofs.HostSites
public import Whitefoot.DescribeProof.PassedStore
public import Whitefoot.DescribeProof.PassedHost
public import Whitefoot.DescribeProof.PassedCapture
public import Whitefoot.DescribeProof.HeldReferences.ArgumentsHeld
public import Whitefoot.DescribeProof.HeldReferences.InPlaceTakes
public import Whitefoot.DescribeProof.WaysKept.Returns
public import Whitefoot.DescribeProof.HostParts
public import Whitefoot.DescribeProof.HostOrder
public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.EntryArguments

/-! # Type paths for host writes at the argument arrival -/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open StateProof StateProof.CallWrites

/-- Transfer the typed captures to the arrival before the result
destination was emptied. The control's write list omits read-only operands. -/
theorem captures_at_host {C P T : Type} [Code C P] [DecidableEq T]
    {σ : StateSetting} {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}
    (d : RowDone C P T) {dest : Place} {writes : List Place} (call : HostPlaces.HostCall d dest writes)
    {s : Store} (same : BodyStoresAgree s d.store [dest])
    (matches_ : HostReferencesIn params call.hs) (captured : EntryArguments.Captures sig d.store params) :
    EntryArguments.Captures sig s params := by
  intro x ty mem t ref
  obtain ⟨e, y, q, found, tp, cap, sel⟩ := captured x ty mem t ref
  have actual := matches_ e (List.mem_of_find?_eq_some found) (by
    cases eq : e.held with
    | owned => rw [eq] at sel; cases sel
    | ref | range => rfl)
  refine ⟨e, y, q, found, tp, EntryFrame.captured_agree ?_ cap, sel⟩
  intro z hz
  exact (same.single_read z ((host_spares_and_off d call actual).2 z hz)).symm

/-- Index the actual operand list by the declaration, including
read-only references and ranges that selected no slots. -/
theorem host_captures {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : StaticPremises w permits src env start received)
    {sig : EntrySig (R.setting src)} {args : List Owned} {writes : List Place}
    {params : List (RootEntry (R.setting src).toRelSetting)} {targets : List (Place × (R.setting src).Ty)}
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {v : SValuation} {store : Store}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) st info v params)
    (located : ∀ (i : Nat) x ty (u : Held) rty, sig.params[i]? = some (x, ty, true) → (params.map (·.held))[i]? = some u →
      u.targets.isSome = true → u.base.isSome = (sig.ranges.lookup x).isSome →
      (R.setting src).referent ty = some rty → ∃ rt t, R.ownType src rty = some t ∧
        ReferenceAt (R.cells src) store rt t u ∧ (u.base.isNone || ((R.cells src).rangeElem? t).isSome) = true ∧
        ∀ b, u.base = some b → ((R.setting src).entryElement rty).isSome = b.keyed) :
    EntryArguments.Captures sig store params := by
  intro x ty mem rty refers
  rw [← passed.1] at mem
  obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
  obtain rfl : e.name = x := congrArg Prod.fst eq
  obtain rfl : e.ty = ty := congrArg (fun a => a.2.1) eq
  obtain ⟨i, at_⟩ := List.getElem?_of_mem he
  have param : sig.params[i]? = some (e.name, e.ty, true) := by
    rw [← passed.1, List.getElem?_map, at_, Option.map_some]
    exact congrArg some eq
  obtain ⟨rt, t, own, ref, kind, keyed⟩ := located i e.name e.ty e.held rty param
    (by rw [List.getElem?_map, at_, Option.map_some]) (congrArg (fun a => a.2.2) eq) (passed.2.1 e he) refers
  obtain ⟨q, cap⟩ := passed_capture h own ref kind (passed.2.1 e he) keyed
  obtain ⟨y, sel⟩ : ∃ y, e.held.sel? = some y := by
    cases held : e.held with
    | owned => rw [held] at ref; cases ref
    | ref | range => exact ⟨_, rfl⟩
  exact ⟨e, y, q, FormsProof.lookup_named (List.nodup_cons.mp ret.2.1).2 he, rfl, cap, sel⟩

/-- The kind recorded for a reference parameter is that of the operand the
last event resolves at its index, an empty range's included. -/
theorem host_kind_at_row {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (d : RowDone (Started SiteCode) SourcePt R.BodyTy)
    (h : LandsAt w permits src env start received d.m)
    (run : d.R = (w.realized src env start received).run)
    {dest : Place} {writes : List Place} (call : HostPlaces.HostCall d dest writes)
    {fn : HostFn} {args : List Owned} {waits : Bool} {next : SourcePt}
    (ctl : d.ctl = .host fn args waits dest writes next)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (order : ∀ last hs, d.node.evs.getLast? = some last →
      hostPassed d.context (d.R.val d.m d.f) d.store d.f.act last args = some hs → HostReferencesAt params hs)
    {k : Nat} {x : String} {t : R.BodyTy} {u : Held} (slot : call.cb.params[k]? = some (x, t, .ref))
    (at_ : (params.map (·.held))[k]? = some u) (ref : u.targets.isSome = true) :
    u.base.map RunBase.keyed = w.types.runs call.f x := by
  obtain ⟨i, p, pos, actual, typed, selected, _⟩ := host_reference_at d call ctl order slot at_ ref
  subst k
  have named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true := by rw [run]; exact h.ownership.named
  have refs : referencesFormed d.R.prog w.types.runs (Code.entryStart (P := SourcePt) d.R.code).args = true := by
    rw [run]; exact h.rows.references
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  have counted : ∀ m, d.R.UpTo d.m m → ∀ p v, m.store.get? p = some v → v.counted := by
    rw [run]
    exact fun m before => h.counted m (Realized.run_passedBy.mp before)
  have initial := ReferenceKinds.held_before (R := d.R) named refs counted
    d.reached d.running.2.1 d.running.2.2.1 stack
  have after := ReferenceKinds.row_held (R := d.R) named refs h.countedAt d.reached d.running stack
    d.toRowWhole.ran initial d.point d.body
  exact EntryRows.selected_kind d named refs after call.last call.callee call.body actual slot selected ref

/-- An operand is a range exactly where the declaration says so. The control's
list of writes shows it neither for a read-only operand nor for an empty range. -/
theorem host_ranges_at_row {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (d : RowDone (Started SiteCode) SourcePt R.BodyTy)
    (h : LandsAt w permits src env start received d.m)
    (run : d.R = (w.realized src env start received).run)
    {dest : Place} {writes : List Place} (call : HostPlaces.HostCall d dest writes)
    {fn : HostFn} {args : List Owned} {waits : Bool} {next : SourcePt}
    (ctl : d.ctl = .host fn args waits dest writes next)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (order : ∀ last hs, d.node.evs.getLast? = some last →
      hostPassed d.context (d.R.val d.m d.f) d.store d.f.act last args = some hs → HostReferencesAt params hs)
    {t : CallTarget} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {decl : DeclaredFn (R.setting src)}
    (declared : HostReferenceParameters w src call.f call.cb sig)
    (agree : DeclarationAgrees R src t sig ty written decl)
    (listed : params.map (fun e => (e.name, e.ty, e.held.targets.isSome)) = sig.params) :
    ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome := by
  intro e he
  obtain ⟨k, at_⟩ := List.getElem?_of_mem he
  have param : sig.params[k]? = some (e.name, e.ty, e.held.targets.isSome) := by
    rw [← listed, List.getElem?_map, at_, Option.map_some]
  by_cases ref : e.held.targets.isSome = true
  · rw [ref] at param
    obtain ⟨rty, refers⟩ := Option.isSome_iff_exists.mp
      (EntrySig.formed_refs agree.formed _ (List.mem_of_getElem? param))
    obtain ⟨_, slot, _, table⟩ := declared k e.name e.ty rty param refers
    have kind := host_kind_at_row d h run call ctl order slot
      (by rw [List.getElem?_map, at_, Option.map_some]) ref
    have ranges := congrArg Option.isSome (kind.trans table)
    rw [Option.isSome_map, Option.isSome_map] at ranges
    exact ranges
  · have owned : e.held.targets.isSome = false := Bool.eq_false_iff.mpr ref
    rw [owned] at param
    have names := congrArg (fun l : List String => l[k]?) agree.params.1
    have flags := congrArg (fun l : List Bool => l[k]?) agree.modes
    simp only [List.getElem?_map, param, Option.map_some] at names flags
    obtain ⟨p, there, name⟩ := Option.map_eq_some_iff.mp names.symm
    rw [there, Option.map_some] at flags
    have flag : (p.2 != .owned) = false := (Option.some.inj flags).symm
    have mode : p.2 = .owned := by simpa using flag
    rw [← name, agree.ranges p (List.mem_of_getElem? there), mode]
    cases held : e.held with
    | owned => rfl
    | ref | range => rw [held] at owned; cases owned

/-- Use the same last event for the operand's type, selection and range
kind. The static correspondence is indexed by the complete parameter list. -/
theorem host_captures_at_row {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (d : RowDone (Started SiteCode) SourcePt R.BodyTy)
    (h : LandsAt w permits src env start received d.m)
    (run : d.R = (w.realized src env start received).run)
    {dest : Place} {writes : List Place} (call : HostPlaces.HostCall d dest writes)
    {fn : HostFn} {args : List Owned} {waits : Bool} {next : SourcePt}
    (ctl : d.ctl = .host fn args waits dest writes next)
    {s : Store} (same : BodyStoresAgree s d.store [dest])
    {params : List (RootEntry (R.setting src).toRelSetting)} {targets : List (Place × (R.setting src).Ty)}
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {v : SValuation}
    {sig : EntrySig (R.setting src)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) st info v params)
    (order : ∀ last hs, d.node.evs.getLast? = some last →
      hostPassed d.context (d.R.val d.m d.f) d.store d.f.act last args = some hs → HostReferencesAt params hs)
    (declared : HostReferenceParameters w src call.f call.cb sig) :
    EntryArguments.Captures sig s params := by
  apply captures_at_host d call same (order call.e call.hs call.last (call.passed fn args waits next ctl)).mem
  refine host_captures h.static passed ret ?_
  intro k x ty u rty param at_ ref _ refers
  obtain ⟨t, slot, own, table⟩ := declared k x ty rty param refers
  have keyed := host_kind_at_row d h run call ctl order slot at_ ref
  obtain ⟨i, p, pos, actual, typed, selected, kind⟩ := host_reference_at d call ctl order slot at_ ref
  subst k
  have fit := (HostSites.host_operands call).1 i x p t u actual slot typed selected
  have cells : d.R.tc = R.cells src := by rw [run]; rfl
  change (u.base.isNone || (d.R.tc.rangeElem? t).isSome) = true at kind
  rw [cells] at kind fit
  refine ⟨_, t, own, fit, kind, ?_⟩
  intro b base
  rw [base, Option.map_some, table] at keyed
  cases look : sig.ranges.lookup x with
  | none => rw [look] at keyed; cases keyed
  | some _ => rw [look] at keyed; exact (Option.some.inj keyed).symm

/-- Even when moving an argument empties a binding, the host row
leaves every reference argument live at the argument arrival. -/
theorem host_live {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : RunsCovered)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out) :
    ∀ x r held ty rty, info.refs.lookup x = some r →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ((st.applyAll pre).canon r) = some held →
      (st.applyAll pre).tyOf ((st.applyAll pre).canon r) = some ty → (R.setting src).referent ty = some rty →
      LiveReference st (R.reading src made earlier s g) inputs pre a1 out v r := by
  intro x r _ _ _ ref _ _ _
  obtain ⟨params, ret, _, _, _, clear⟩ := given.2.2.2.2.2 v hv cov
  have named := (Extend.callFormed_of (call_transfer h.accepts h.reads at_.into at_.state).2.2).formed
  have listed := mem_of_lookup _ ref
  obtain ⟨e, he, _, there, type, isRef, rty, referent⟩ := HeldReferences.sent_reference named ret listed
  exact (HeldReferences.row_argument h covered acceptedCodeFormed free (soFar_before so row.before).execution
    row.ready row.running row.row trivial at_.into at_.state at_.taken hv cov listed there isRef type referent
    (clear e he)).1

/-- Keep the actual parameter and its selected target together. A range
uses the type path of each element of the same capture. -/
theorem target_at_host {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : RunsCovered) (led : EveryDescribed CallLed) (selects : EveryDescribed SelectsReferences)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5) (well : (st.applyAll pre).WellFormed = true)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {sig : EntrySig (R.setting src)}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (captures : EntryArguments.Captures sig a1.store params)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {x : String × RowRegion} (mem : x ∈ callWrites (R.setting src) info (st.applyAll pre).canon) :
    let S := st.applyAll pre
    let memo := evalAll (R.setting src) v S
    ∃ e ∈ params, ∃ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee ∧
      info.actualWrite S.canon (e.name, region) = some x ∧
      ∃ r, info.refs.lookup e.name = some r ∧ x.1 = S.canon r ∧
      S.tyOf x.1 = some e.ty ∧ contentIn memo x.1 = some e.held ∧
      ∃ t ty p, (R.setting src).referent e.ty = some ty ∧ chosenTargets S v x = [t] ∧
      targetAt (R.setting src) S v a1.store t e.held ty = true ∧
      contentIn memo (S.rangeSource t.root x.1).ref = some e.held ∧
      (S.tyOf (S.rangeSource t.root x.1).ref).bind (R.setting src).referent = some ty ∧
      captureTyped (R.setting src) ty (sig.ranges.lookup e.name) a1.store p e.held = true ∧
      ReferentThere (R.setting src) a1.store ty e.held ∧
      (∀ y ∈ e.held.typedPlaces ty, ∃ u ∈ rootPlaces S a1 t.root, ∃ path, y.1 = u.1.below path ∧
        TypeLeads (R.setting src) (tagsAt a1.store u.1) u.2 path y.2) ∧
      ∀ d c τ, S.formal? t.root = some d → a1.capture d = some c →
        (S.rootVer t.root).bind S.tyOf = some τ → ReferentThere (R.setting src) a1.store τ c := by
  intro S memo
  have before := soFar_before so row.before
  have paths := led R w permits src env start received h free made earlier before
  have selection := selects R w permits src env start received h free made earlier before
  have owed := (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2
  have live := host_live h free covered so row at_ hv cov given
  have source := EntryRows.live_selection h.static selection at_.state owed at_.traced at_.taken hv cov ret live
  have formed := (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).1
  obtain ⟨⟨name, region⟩, listed, actual, e, he, named, r, ref, eq, t, ty, refers, tp, held, only,
      target, content, type⟩ := Returns.write_target well formed ret mem source
  change e.name = name at named
  subst name
  -- Preserve the original reference before using its canonical name for CallLed.
  have actualType := tp
  have actualValue := held
  rw [eq] at held tp
  have can := Growing.canon_of_has well (has_of_tyOf tp)
  have selected := only
  unfold chosenTargets at selected
  rw [eq, CallReads.targetsOf_canon can] at selected
  have here := live e.name r e.held e.ty ty ref held tp refers
  have leads := paths s g row.ready q pre info post st inputs a1 out at_ v hv cov e.name region r
    listed ref here t selected e.held ty held (by rw [tp, Option.bind_some]; exact refers)
  have mode : e.held.targets.isSome = true := by
    have good := EntryRows.owed_formed h.accepts owed at_.state
    obtain ⟨_, argument⟩ := (EntryFrame.given good ret).2 e he
    rcases argument.kind with ⟨no, _⟩ | ⟨_, _, kind⟩
    · rw [no] at refers
      cases refers
    · rcases kind with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> rw [eq] <;> rfl
  have param : (e.name, e.ty, true) ∈ sig.params := by
    rw [← passed.1]
    exact List.mem_map.mpr ⟨e, he, by simp [mode]⟩
  obtain ⟨other, _, p, found, _, cap, _⟩ := captures e.name e.ty param ty refers
  rw [FormsProof.lookup_named (List.nodup_cons.mp ret.2.1).2 he] at found
  obtain rfl := Option.some.inj found
  exact ⟨_, he, region, listed, actual, r, ref, eq, actualType, actualValue,
    t, ty, p, refers, only, target, content, type, cap, EntryArguments.there_of_captured cap, leads⟩

theorem separate_targets {ws : List (String × Place)}
    (apart : (ws.map Prod.snd).Pairwise (fun p q => p.overlaps q = false)) :
    ∀ w ∈ ws, ∀ v ∈ ws, v.2.covers w.2 = true → v.1 = w.1 := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at apart
    intro w hw v hv cover
    rcases List.mem_cons.mp hw with rfl | tail <;> rcases List.mem_cons.mp hv with rfl | rest
    · rfl
    · have away := apart.1 v.2 (List.mem_map_of_mem rest)
      simp [Place.overlaps, cover] at away
    · have away := apart.1 w.2 (List.mem_map_of_mem tail)
      simp [Place.overlaps, cover] at away
    · exact ih apart.2 w tail v rest cover

/-- The replay supplies the changed values and the shapes outside
the writes. Identify each part with its original parameter, so the
caller can use the type path of that very argument. -/
theorem typed_after_host_reads {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : RunsCovered) (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : EveryDescribed CallLed) (selects : EveryDescribed SelectsReferences)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5) (well : (st.applyAll pre).WellFormed = true)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {sig : EntrySig (R.setting src)}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (captures : EntryArguments.Captures sig a1.store params)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {a2 : ArrivalAt (R.setting src)} {atEnd : Machine SourcePt} {values : List Held}
    (callee : info.callee = sig.fn)
    (fit : hostWritesFit (R.setting src) targets values = true)
    (answer : AnswerReads a1.store a2.store writes values)
    {ending : List (RootEntry (R.setting src).toRelSetting)}
    (order : (callPlaces (R.setting src) (st.applyAll pre) info v a1.store).map Prod.snd = writes) :
    let S := st.applyAll pre
    let ws := callPlaces (R.setting src) S info v a1.store
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 ending atEnd →
    (∀ z ∈ ws, PhysicalApart S a2 z.1 z.2) → lookupsKept S a1 a2 ws = true →
    StoreTyped (R.setting src) S a2 := by
  intro S ws taken apart lookups
  have reached := newest_reached (soFar_before so row.before).execution
  have pairwise : writes.Pairwise (fun p q => p.overlaps q = false) :=
    WaysKept.host_apart h free reached row
  refine Returns.typed_at_call h covered free so frames reach row at_ well cov taken
    (separate_targets (by rw [order]; exact pairwise)) apart lookups ?_
  rintro ⟨r, z⟩ hz
  obtain ⟨x, hx, t, chosen, rfl, among⟩ := mem_callPlaces.mp hz
  obtain ⟨e, he, region, listed, _, _, _, _, _, _,
      target, ty, _, refers, only, _, content, type, _, there, paths, cap⟩ :=
    target_at_host h free covered led selects so row at_ five well hv cov passed ret captures given hx
  rw [only] at chosen
  have targetEq : t = target := List.mem_singleton.mp chosen
  subst target
  rw [callee] at listed
  have parts := AnswerReads.parameter_parts passed listed (FormsProof.lookup_named (List.nodup_cons.mp ret.2.1).2 he)
    refers there fit pairwise answer
  refine ⟨e.held, ty, ?_, there, parts, paths, cap⟩
  cases found : rowPlaces (R.setting src) (st.applyAll pre) v a1.store x.1 t x.2 with
  | none => rw [found] at among; cases among
  | some ps =>
    rw [found] at among
    have places := Returns.physical_places found content type
    unfold RowRegion.places at places
    dsimp only at places
    obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp places
    obtain ⟨_, _, physical⟩ := Extend.mapM_mem _ mapped z among
    exact FollowsProof.physical_held physical

/-- A call placed by the executed row and a call read at the head
of its statement are the same expression, also after a part move
or at a single stage of a result list. -/
private theorem placed_first {R : Reader} {src : SourceProgram} (reads : R.Reads src)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) {pt : SourcePt} (named : pt.fn = f.name)
    {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0)
    {x : Tree} (placed : EntryCalls.Placed (R.params src) (R.source src) f pt s0 x)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead (R.params src) (R.source src) f pt = some (stmt, scope, fuel))
    (first : (rowExprs stmt).head? = some e) {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    e = x := by
  unfold statementRead at read
  obtain ⟨pi, info, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨st, sc⟩ : pi.stmt = s0.stmt ∧ pi.scope = scopeAt f pt.pos := by
    unfold posInfo at info
    rw [stands] at info
    obtain rfl := Option.some.inj info
    exact ⟨rfl, rfl⟩
  dsimp only at read
  rw [st, named, sc] at read
  rcases placed with ⟨s, rowed, call⟩ | ⟨es, i, second, stage, listed⟩
  · have stage : listStage? (R.params src) (R.source src) f.name s0.stmt pt.phase = none := by
      cases eq : listStage? (R.params src) (R.source src) f.name s0.stmt pt.phase with
      | none => rfl
      | some triple =>
        obtain ⟨es, i, second⟩ := triple
        exact (EntryCalls.stage_sole (CallEdges.rewritten_of_row rowed) call eq).elim
    rw [stage] at read
    obtain ⟨stmt0, staged, read⟩ := Option.bind_eq_some_iff.1 read
    obtain rfl : s0.stmt = stmt0 := Option.some.inj staged
    have same : s = stmt := by
      rcases rowed with ⟨_, moved, rfl⟩ | ⟨_, _, moved, rfl⟩ <;>
        simp only [moved, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at read <;> exact read.1
    subst stmt
    exact HeldReferences.row_first (EntryCalls.rowed_side (RootTypes.stmt_derived reads hf stands) rowed)
      call first kids
  · rw [stage] at read
    obtain ⟨stmt0, staged, read⟩ := Option.bind_eq_some_iff.1 read
    have staged : (es[i]?.map fun e => Tree.node "return_stmt" [e]) = some stmt0 := staged
    obtain ⟨e0, there, rfl⟩ := Option.map_eq_some_iff.1 staged
    have expr0 : e0.prod = "expr" := by
      obtain ⟨_, rfl, _⟩ := EntryCalls.stage_facts stage
      exact eq_of_beq (List.mem_filter.1 (List.mem_of_getElem? there)).2
    cases moved : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e0]) with
    | none =>
      rw [moved] at read
      have read : some (Tree.node "return_stmt" [e0], scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
      cases read
      have same : e0 = e := (by simpa [rowExprs, Tree.prod, Tree.kids, expr0] using first : _ ∧ e0 = e).2
      rw [← same]
      simpa [listedExpr, there, moved] using listed
    | some m =>
      rw [moved] at read
      have read : some (m.stmt, m.names pt.pos ++ scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
      cases read
      cases rows : rowExprs m.stmt with
      | nil => rw [rows] at first; cases first
      | cons y ys =>
        rw [rows] at first
        obtain rfl := Option.some.inj first
        cases second <;> simp [listedExpr, there, moved, rows, List.headD] at listed
        exact listed

/-- The host control fixes the kind of return. An in-place operation
would have to resolve the same call token to an operation. -/
theorem host_outcome_of_ended {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of g.point) = some st)
    {ending : List (RootEntry (R.setting src).toRelSetting)} {atEnd : Machine SourcePt}
    (ended : CallEnds R src (m :: prior) s made earlier g store events ending atEnd
      (.host fn args waits dest writes next)) :
    ∃ result values, HostGives R src made g strand store fn args writes ending result values ∧
      HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next
        result values atEnd := by
  cases ended with
  | host _ _ _ _ _ _ other result values found gives wrote =>
    obtain rfl := Option.some.inj (row.running.symm.trans found)
    exact ⟨result, values, gives, wrote⟩
  | inPlace _ _ _ _ _ _ _ _ here _ _ _ =>
    obtain ⟨f, stmt, scope, fuel, e, ck, found, read, first, kids, resolved⟩ :=
      WaysKept.inPlace_operation here
    have reach := newest_reached (soFar_before so row.before).execution
    have plain := Others.ready_plain (h.runsAt free reach) row.ready
    have ran := EntryRows.source_begins (R := R) (src := src) (ph := 0) plain (by exact fun no => no) row.row
    obtain ⟨f', hf, named, s0, stands, fired⟩ := EntryCalls.row_fired h.accepts h.reads plain state ran
    obtain ⟨x, host, placed⟩ := fired
    rw [named, Formed.found_fn h.reads hf] at found
    obtain rfl := Option.some.inj found
    obtain rfl := placed_first h.reads hf named stands placed read first kids
    obtain ⟨cs, _, _, _, _, shape, _, external, _⟩ := host
    have eq : ck = cs := by simpa using kids.symm.trans shape
    subst cs
    rw [resolved] at external
    cases external

/-- The host may justify its answer with a different parameter list.
Both lists give the same ordered, typed targets at the executed row.
Only the actual arguments supply the caller's reference paths. -/
theorem typed_after_host_outcome {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : RunsCovered) (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : EveryDescribed CallLed) (selects : EveryDescribed SelectsReferences)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5) (well : (st.applyAll pre).WellFormed = true)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {sig : EntrySig (R.setting src)}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (captures : EntryArguments.Captures sig a1.store params)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {a2 : ArrivalAt (R.setting src)} {atEnd : Machine SourcePt}
    (callee : info.callee = sig.fn)
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (declared : R.declaration src fn = some (sig, ty, written))
    {ending : List (RootEntry (R.setting src).toRelSetting)}
    (order : (callPlaces (R.setting src) (st.applyAll pre) info v a1.store).map Prod.snd = writes) :
    let S := st.applyAll pre
    let ws := callPlaces (R.setting src) S info v a1.store
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 ending atEnd →
    (∀ z ∈ ws, PhysicalApart S a2 z.1 z.2) → lookupsKept S a1 a2 ws = true →
    StoreTyped (R.setting src) S a2 := by
  intro S ws taken apart lookups
  have reached := newest_reached (soFar_before so row.before).execution
  have running : RunningFrom (R.code src) env (R.startOf src start) made s strand g := by
    obtain ⟨live, _, found, _, idle, mode, rest⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans found)
    exact ⟨reaches_started.mp reached, live, row.running, idle, mode, rest⟩
  obtain ⟨_, _, gives, wrote⟩ := host_outcome_of_ended h free so row at_.state taken.ended
  obtain ⟨_, _, _, other, dec, witness, fit, _⟩ := gives
  cases declared.symm.trans dec
  have agreed := h.hostArguments made s strand g store events fn args waits dest writes next
    sig ty written running row.row declared
  have equal : targets = other := Option.some.inj
    ((agreed params targets passed).2.symm.trans (agreed ending other witness).2)
  subst other
  have same : BodyStoresAgree a1.store store [dest] := given.2.2.2.2.1
  have answer := AnswerReads.of_host h free so.execution (List.suffix_refl _) row wrote
    (fun p hp => (same.single_read p (WaysKept.host_off_hole h free reached row hp)).symm)
    order taken.toReplayedWrites
  exact typed_after_host_reads h free covered frames reach led selects so row at_ five well hv cov
    passed ret captures given callee fit answer order taken apart lookups

/-- Specialization for the continuation whose replay was built by puts. -/
theorem typed_after_host {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : RunsCovered) (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : EveryDescribed CallLed) (selects : EveryDescribed SelectsReferences)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5) (well : (st.applyAll pre).WellFormed = true)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {sig : EntrySig (R.setting src)}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (ret : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (captures : EntryArguments.Captures sig a1.store params)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {a2 : ArrivalAt (R.setting src)} {atEnd : Machine SourcePt} {values : List Held}
    (callee : info.callee = sig.fn)
    (fit : hostWritesFit (R.setting src) targets values = true)
    (puts : SerialMemberCalls.Puts a1.store (writes.zip values) a2.store)
    (order : (callPlaces (R.setting src) (st.applyAll pre) info v a1.store).map Prod.snd = writes) :
    let S := st.applyAll pre
    let ws := callPlaces (R.setting src) S info v a1.store
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 params atEnd →
    (∀ z ∈ ws, PlaceApart S a2 z.1 z.2 true) → lookupsKept S a1 a2 ws = true →
    StoreTyped (R.setting src) S a2 := by
  intro S ws taken apart lookups
  have pairwise := WaysKept.host_apart h free (newest_reached (soFar_before so row.before).execution) row
  exact typed_after_host_reads h free covered frames reach led selects so row at_ five well hv cov
    passed ret captures given callee fit (AnswerReads.of_puts pairwise puts) order taken
    (fun z hz => PhysicalApart.of_place (apart z hz)) lookups

end Kernel.DescribeProof.HostCalls
