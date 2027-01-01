module

public import Whitefoot.DescribeProof.CreatedStates
public import Whitefoot.DescribeProof.SuppliedEntry
public import Whitefoot.DescribeProof.ClauseReads.RootedReads
public import Whitefoot.StateProof.FramesAlike
public import Whitefoot.CallProof.CallWritten
public import Whitefoot.DescribeProof.Since

/-! # The value installed by a supplied shared constructor -/

@[expose] public section


namespace Kernel.DescribeProof.SuppliedBirth

open StateProof ClauseRoots RelSubst ReadMapProof NamedClauses

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {x : String} {ty : σ.Ty}

/-- Undo the substitution of the parameter name for the invariant binder.
An owned parameter has no reference through which the clause can observe
the change from a binding root to an object root. -/
theorem entry_invariants (laws : StateLaws σ)
    (plain : ∀ y t k, σ.constant y = some (t, k) → σ.referent t = none)
    (formed : sig.formed = true) (params : sig.params = [(x, ty, false)])
    (positions : ∀ c ∈ σ.carries ty, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx)
    (met : EntryMeets σ sig a) (same : a.entry = a.store)
    {p : Place} {v : Owned} (place : a.place x = some p) (get : a.store.get? p = some (.owned v))
    (root : Root) : InvariantsMet σ a.history a.store root v ty := by
  have mem : (x, ty, false) ∈ sig.params := by simp [params]
  have fresh : (σ.constant x).isNone = true := ((params_apart formed).2.2 _ mem).1
  have owned : (σ.referent ty).isSome = false := ((params_apart formed).2.2 _ mem).2
  intro c hc
  have pos := positions c hc
  have holds := met.2.2.2 x c pos ty false mem
  unfold EntrySig.formed at formed
  simp only [Bool.and_eq_true, List.all_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨_, checked⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have ok := checked (x, c, .requirement) pos
  simp [params, Option.any, carriedFormed] at ok
  have valid : statedFailure σ.toRelSetting
      { sig.ctx with params := [(x, ty)], binder := some ((σ.carriedClause c).1, ty) }
      .typeInvariant (σ.carriedClause c).2 = none := ok
  generalize hb : (σ.carriedClause c).1 = b at valid holds ⊢
  generalize hs : (σ.carriedClause c).2 = s at valid holds ⊢
  have over : StatedOver (fun y => y = b ∨ (σ.constant y).isSome = true) s :=
    statedOver_of_formed inv_ne_post (fun B y h => rootTy_binder (q0 := (b, ty)) rfl h) _ valid
  let before : RelFrame σ.toRelSetting :=
    { entry := a.store, now := a.store, history := a.history, roots := [⟨b, p.root, .owned v, ty⟩] }
  have here : Holds σ.toRelSetting before s := by
    refine holds_named (F1 := before) (F2 := entryFrame σ sig a) (m := [(b, .name x)])
      ⟨same.symm, rfl, rfl⟩ (fun y hy => ?_) s over holds
    by_cases eq : y = b
    · subst y
      have image : img [(b, Term.name x)] b = .name x := img_some (by simp [List.lookup])
      refine ⟨nrt_congr image (nrt_root (r := p.root) (h := .owned v) (ty := ty) rfl rfl ?_ ?_), x, image⟩
      · simp [before, RelFrame.lookup]
      · simp [entryFrame, params, place, get, RelFrame.lookup]
    · have image : img [(b, Term.name x)] y = .name y :=
        img_none (by simp [List.lookup, show (y == b) = false by simpa using eq])
      have ne : x ≠ y := by
        intro e
        have found := hy.resolve_left eq
        rw [← e, Option.isNone_iff_eq_none.1 fresh] at found
        cases found
      refine ⟨nrt_congr image (nrt_same (F1 := before) (F2 := entryFrame σ sig a)
        ⟨same.symm, rfl, rfl⟩ rfl ?_), y, image⟩
      simp [before, entryFrame, params, place, get, RelFrame.lookup, ne, Ne.symm eq]
  let after : RelFrame σ.toRelSetting :=
    { entry := a.store, now := a.store, history := a.history, roots := [⟨b, root, .owned v, ty⟩] }
  have alike : FramesAlike.Like before after (fun _ => True) (fun _ => False) := by
    refine ⟨rfl, fun y _ _ => ?_, fun _ h => h.elim⟩
    by_cases e : b = y
    · subst y
      exact .inl ⟨⟨b, p.root, .owned v, ty⟩, ⟨b, root, .owned v, ty⟩,
        by simp [before, RelFrame.lookup], by simp [after, RelFrame.lookup], rfl, rfl⟩
    · exact .inr ⟨by simp [before, RelFrame.lookup, e], by simp [after, RelFrame.lookup, e],
        fun _ => ⟨rfl, rfl⟩⟩
  refine FramesAlike.holds_like alike s (fun _ _ => trivial) (fun y through => ?_) here
  have ref := statedRooted_through s (ClauseReads.carried_rooted laws plain
    (ctx := { sig.ctx with params := [(x, ty)] }) (binder := b) (bt := ty) valid) through
  exact Bool.noConfusion (owned.symm.trans ref.2)

/-- Transport the entry's one owned argument to the state root after both
writes. The parameter may have been consumed in the meantime. -/
theorem installed_argument (laws : StateLaws σ)
    (plain : ∀ y t k, σ.constant y = some (t, k) → σ.referent t = none)
    (formed : sig.formed = true) (params : sig.params = [(x, ty, false)])
    (positions : ∀ c ∈ σ.carries ty, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx)
    (met : EntryMeets σ sig a) (same : a.entry = a.store)
    {p : Place} {v : Owned} (place : a.place x = some p) (get : a.store.get? p = some (.owned v))
    {after : Store} (kept : ConstantsKept σ.toRelSetting a.store after) (history : σ.History) (o : ObjId) :
    typedHeld σ (.owned v) ty = true ∧ InvariantsMet σ history after (.state o) v ty := by
  have mem : (x, ty, false) ∈ sig.params := by simp [params]
  obtain ⟨q, h, atQ, held, typed, _⟩ := met.1 _ _ _ mem
  cases Option.some.inj (atQ.symm.trans place)
  cases Option.some.inj (held.symm.trans get)
  exact ⟨typed, invariantsMet_store kept
    (entry_invariants laws plain formed params positions met same place get (.state o))⟩

open ReadyArrivalsProof Others

section Prefix

variable {C P T : Type} [Code C P] [DecidableEq T] {A : Realized C P T}
  {initial : Machine P} {earlier : List (Machine P)} {sid : StrandId}
  {first : Frame P} {next : P}

/-- Up to the creation the strand still has the argument it received. After
creation its only remaining row returns, ending the activation. -/
theorem until_create {walk : Owned → List ObjId}
    (flow : CreationFlow A.code first.point next .shared walk)
    {st : Strand P} (began : RunningFrame A.code A.env initial sid st first)
    (x : String) (prior : List (Machine P)) (m : Machine P)
    (ex : Execution A.code A.env (m :: prior)) (lands : A.Landed m)
    (sub : (initial :: earlier) <:+ (m :: prior)) (live : m.ended = none)
    (stays : ∀ n later, (initial :: earlier) <:+ (n :: later) → (n :: later) <:+ (m :: prior) →
      ∃ y ∈ n.strands, ∃ g ∈ y.frames, g.act = first.act) :
    ∃ z g, RunningFrame A.code A.env m sid z g ∧ g.act = first.act ∧
      (g.point = next ∨ (g.point = first.point ∧
        m.store.root? (.binding first.act x) = initial.store.root? (.binding first.act x))) := by
  induction prior generalizing m with
  | nil =>
    have eq := sub.eq_of_length_le (by simp)
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact ⟨st, first, began, rfl, .inr ⟨rfl, rfl⟩⟩
  | cons n later ih =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨st, first, began, rfl, .inr ⟨rfl, rfl⟩⟩
    obtain ⟨⟨src, step⟩, before⟩ := execution_tail ex
    have reach := newest_reached before
    obtain ⟨land, reached, agreed, edge⟩ := lands.back reach step
    obtain ⟨z, g, run, act, atPoint⟩ := ih n before land shorter (running_of_stepAt step)
      (fun u rest a b => stays u rest a (b.trans (List.suffix_cons _ _)))
    obtain ⟨_, alive, found, pending, mode, callers, frames⟩ := id run
    have now := newest_reached ex
    by_cases mine : src = .strand sid
    · subst src
      have from_ := RootsLive.step_from lands reach found step
      obtain ⟨h, rest, out, events, ctl, stack, row⟩ := row_of_stepFrom from_ pending mode
      have eq := (List.cons.inj (stack.symm.trans frames)).1
      subst h
      have ran : execRow z.reach (Code.rowAt A.code g.point g.act) n.store [] =
          .ok out events ctl := row
      rcases atPoint with resumed | ⟨entry, _⟩
      · have done := ran
        rw [resumed] at done
        obtain ⟨y, hy, k, hk, same⟩ := stays m (n :: later) (shorter.trans (List.suffix_cons _ _))
          (List.suffix_refl _)
        obtain ⟨v, ret⟩ := flow.after _ _ _ _ _ _ done
        exfalso
        exact (CallProof.left_gone run step live ran (.inl ⟨[v], ret⟩) y hy)
          (CallProof.mem_framed.mpr ⟨k, hk, same.trans act.symm⟩)
      · have started := ran
        rw [entry] at started
        obtain ⟨v, rfl⟩ := flow.first _ _ _ _ _ _ started
        have made := WaitingCreate.step_of from_ (Realized.run_running.mpr run) frames row
        exact ⟨_, { g with point := next }, ⟨now, live, made.strand, pending, mode, callers, rfl⟩,
          act, .inl rfl⟩
    · have away := not_supplied (R := A.run) found (not_at_host mode) step
      have same := record_kept reached found mine away step live
      refine ⟨z, g, ⟨now, live, same.trans found, pending, mode, callers, frames⟩, act, ?_⟩
      rcases atPoint with resumed | ⟨entry, value⟩
      · exact .inl resumed
      have busy : z.frames ≠ [] := by rw [frames]; exact List.cons_ne_nil _ _
      have kept := source_keeps (R := A.run) reached agreed edge step mine away found busy
      have owner : A.run.order.home first.act.1 = sid := by
        rw [← act]
        exact (ExitHistory.frame_ids reached alive (List.mem_of_find?_eq_some found) g
          (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
      exact .inr ⟨entry, (kept.root (.binding first.act x) owner).trans value⟩

end Prefix

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m' : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {o : ObjId}

/-- At the actual creating frame, match the entry of this activation
with its sole parameter and the value read by the constructor. -/
theorem received_value (h : RunsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior))
    (entered : LibraryEntered R src env start m prior)
    {st : Strand SourcePt} (run : RunningFrame (R.started src start received) env m s st f)
    {name : String} {signature : EntrySig (R.setting src)} {result t : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {v : Owned} {next : SourcePt}
    (entry : (R.layout src).entry name = some f.point) (marked : (R.layout src).supplied f.point = some name)
    (decl : R.declaration src name = some (signature, result, written))
    (params : signature.params = [(x, t, false)])
    (positions : ∀ c ∈ (R.setting src).carries t,
      (x, c, PlaceKind.requirement) ∈ invariantPositions (R.setting src).toRelSetting signature.ctx)
    (get : m.store.get? ((Place.binding f.act x).redirectBy st.reach.redirect) = some (.owned v))
    {walk : Owned → List ObjId} (flow : CreationFlow (R.code src) f.point next .shared walk)
    (reach' : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m')
    (id : ObjId) :
    typedHeld (R.setting src) (.owned v) t = true ∧
      InvariantsMet (R.setting src) (R.history src m'.trace) m'.store (.state id) v t := by
  have running : RunningFrom (R.code src) env (R.startOf src start) m s st f :=
    ⟨reaches_started.1 run.1, run.2⟩
  obtain ⟨initial, earlier, sid, z, g, fn, sig₀, result₀, written₀, store, args, lib⟩ :=
    entered s st f running (h.placed.supplied _ (by rw [marked]; rfl))
  obtain rfl := Option.some.inj (lib.run.point.symm.trans marked)
  cases lib.run.declared.symm.trans decl
  have pt := Option.some.inj (lib.run.entry.symm.trans entry)
  have atStart := h.suffix ex lib.within
  have began : RunningFrame (R.started src start received) env initial sid z g :=
    ⟨atStart.reaches, lib.run.began.2⟩
  obtain ⟨y, k, now, same, phase⟩ := until_create (A := w.realized src env start received)
    (first := g) (next := next) (walk := walk) (by rw [pt]; exact ⟨flow.distinct, flow.first, flow.after⟩)
    began x prior m ex h.landed lib.within run.2.1 lib.framed
  have owner : ∀ (i : StrandId) (u : Strand SourcePt) (j : Frame SourcePt),
      RunningFrame (R.started src start received) env m i u j → j.act.1 = i := by
    rintro i u j ⟨_, live, found, _, _, fs, stack⟩
    exact (ExitHistory.frame_ids h.source live (List.mem_of_find?_eq_some found) j
      (by rw [stack]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  have strand : sid = s := (owner _ _ _ now).symm.trans
    ((congrArg Prod.fst (same.trans lib.run.act.symm)).trans (owner _ _ _ run))
  subst sid
  have yz := Option.some.inj (now.2.2.1.symm.trans run.2.2.1)
  subst y
  obtain ⟨_, stack⟩ := now.2.2.2.2.2
  obtain ⟨_, top⟩ := run.2.2.2.2.2
  have kf := (List.cons.inj (stack.symm.trans top)).1
  subst k
  have value := (phase.resolve_left flow.distinct).2
  have straight := (exitStackOrigins _ _ _ (w.realized src env start received).run m s st h.source
    run.2.1 run.2.2.1).1
  change m.store.get? (st.reached (Place.binding f.act x)) = _ at get
  rw [Strand.reached_nil straight, lib.run.act] at get
  have atEntry : initial.store.get? (Place.binding g.act x) = some (.owned v) := value.symm.trans get
  obtain ⟨_, frames⟩ := began.2.2.2.2.2
  have read := read_own atStart.toLandsAt began.2.2.1
    (f := g) (by rw [frames]; exact List.mem_cons_self)
  have ordinary : referentBinding x = none := (lib.plain (x, t, false) (by simp [params])).1
  refine installed_argument h.laws (fun y u c hc => (h.reads.constants y u c hc).1) lib.formed params
    positions lib.run.meets rfl ?_ atEntry (constants_kept atStart.reaches reach') _ id
  change placesAt initial.store [] g.readAct referentBinding x = _
  rw [read]
  simp [placesAt, ordinary]

/-- The successful step installs the same owned value the linked
constructor read. No description of the successor is used. -/
theorem _root_.Kernel.DescribeProof.ObjectPrefix.Birth.supplied_meets
    (birth : ObjectPrefix.Birth R src env m m' s f o)
    (h : LandsAt w permits src env start received m') (_covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (entered : LibraryEntered R src env start m prior)
    (_described : R.Described src env start (m :: prior)) (_expressions : ExpressionsTake R src env start m prior)
    {t : (R.setting src).Ty} {own : R.BodyTy} (created : R.SuppliedShare src m s f o t own) :
    R.StateMeets src m' o t := by
  obtain ⟨name, signature, result, written, arg, st, store, events, v, dest, next, entry, marked,
    decl, _, params, positions, _, found, id, get, row, _, flow⟩ := created
  have reach := newest_reached so.execution
  have step := (stepBy_started (R.started src start received) env m s).trans birth.step
  have ran := h.from_ (by_ := .strand s) reach step
  obtain ⟨z, _, _, _, _, _, _, _, run, _⟩ := birth.row ran
  have eq := Option.some.inj (run.2.2.1.symm.trans found)
  subst z
  have from_ := RootsLive.step_from (R := w.realized src env start received) h.landed reach found step
  have root := (CreatedStates.installed from_ run row).2
  change m'.store.get? ⟨.state (f.origin, (m.counts f.origin).creations), []⟩ = some (.owned v) at root
  rw [← id] at root
  refine fun _ => ⟨fun _ _ _ _ => ⟨v, root⟩, fun u held => ?_⟩
  cases root.symm.trans held
  exact received_value ran so.execution entered run entry marked decl params positions get flow h.reaches o

end Kernel.DescribeProof.SuppliedBirth
