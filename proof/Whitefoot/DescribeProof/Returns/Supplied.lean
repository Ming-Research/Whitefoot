module

public import Whitefoot.SourceRowsRealize
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.Returns.Statements
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.DescribeProof.WaysKept.Paths
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.WrittenFits

/-! # References across a supplied call

The caller supplies the selection and the empty destinations. The definition
gives typing on return for a written parameter only. For a read through a
different parameter use the separation of the actual edits instead.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.Supplied

open StateProof ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {before after : Store} {v : Held} {chosen : Place → Prop}

private theorem fits_one (h : StaticPremises w permits src env start received)
    {ty : (R.setting src).Ty} {t : R.BodyTy} (own : R.ownType src ty = some t)
    {p : Place} (at_ : (ownedAt after p).any (fun u => typedHeld (R.setting src) (.owned u) ty) = true) :
    holdsFitExcept (R.cells src) after t p [] = true := by
  obtain ⟨u, there, typed⟩ := (Option.any_eq_true ..).1 at_
  have fit := typed_of_typedHeld typed
  rw [h.typed ty t own u] at fit
  simpa [holdsFitExcept, exemptUnder, ownedAt_get there, fitsTyExcept, fitsTy] using fit

/-- The range element type comes from the call, including for an empty
range. The capture is the very same value at the two stores. -/
theorem capture_fits (h : StaticPremises w permits src env start received)
    {ty : (R.setting src).Ty} {t : R.BodyTy} (own : R.ownType src ty = some t)
    (old : selFitsExcept (R.cells src) before [] t v.sel? = true)
    {mode : Option RangeMode} {q : Place} (typed : captureTyped (R.setting src) ty mode after q v = true) :
    selFitsExcept (R.cells src) after [] t v.sel? = true := by
  cases v with
  | owned => cases typed
  | ref p ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨⟨_, rfl⟩, value⟩ := typed
    exact fits_one h own value
  | range b es ks =>
    simp only [Held.sel?, selFitsExcept] at old ⊢
    cases elem : (R.cells src).rangeElem? t with
    | none => rw [elem] at old; cases old
    | some e =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      obtain ⟨el, found, each⟩ := (Option.any_eq_true ..).1 typed.2
      obtain ⟨e', translate, eq⟩ := h.types.elements ty el t own found
      obtain rfl : e = e' := Option.some.inj ((rangeElem_eq elem).symm.trans eq)
      exact List.all_eq_true.mpr fun p hp =>
        fits_one h translate (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each p hp)).2

private theorem same_fit {T : Type} {tc : TypeCells T} {t : T}
    (same : ∀ p ∈ heldPlaces v, after.get? p = before.get? p)
    (old : selFitsExcept tc before [] t v.sel? = true) : selFitsExcept tc after [] t v.sel? = true := by
  cases v with
  | owned => cases old
  | ref p ks =>
    simp only [Held.sel?, selFitsExcept, holdsFitExcept, same p (List.mem_singleton_self p)] at *
    exact old
  | range b es ks =>
    simp only [Held.sel?, selFitsExcept] at old ⊢
    split at old
    · rename_i e _
      refine List.all_eq_true.mpr fun p hp => ?_
      simpa only [holdsFitExcept, same p hp] using List.all_eq_true.mp old p hp
    · cases old

/-- The two shapes of the caller's pending destination (as in
`Dests.dest_shape`). For an emptied update, use the consumed operand
and the reference operand selected at the same cut of the caller row. The
emptied place is a written one, so it is in no frozen value.
No control check on the entered definition is needed. -/
def Destination {T : Type} [DecidableEq T] (tc : TypeCells T) (caller : ActId)
    (value : Held) (ds : List Place) (d : Place) : Prop :=
  (∃ y, d = Place.binding caller y) ∨
  (ds = [d] ∧ d.root.isFrozen = false ∧ ∃ (ctx : Ctx T) (a : AState T), ∃ p fn args ws q,
    ctx.tc = tc ∧ argumentsApart ctx a (.update p fn args ws) = true ∧
    (true, p) ∈ (Ev.update p fn args ws).argPlaces ctx ∧
    (false, q) ∈ (Ev.update p fn args ws).argPlaces ctx ∧
    ∃ val entry now G l r left right,
      RowComparison.Facts ctx.tc ctx.proves val entry now caller ∧
      l ∈ resolve a p ∧ r ∈ resolve a q ∧
      RowComparison.Selected ctx.tc val now caller G l left ∧
      RowComparison.Selected ctx.tc val now caller G r right ∧
      d ∈ left.places ∧ value.sel? = some right)

private theorem occupied {T : Type} {tc : TypeCells T} {t : T}
    (fit : selFitsExcept tc before [] t v.sel? = true) :
    ∀ p ∈ heldPlaces v, ∃ u, before.get? p = some (.owned u) := by
  intro p hp
  cases v with
  | owned => cases hp
  | ref q _ =>
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨u, eq, _⟩ := fits_value (q := p) (tc := tc) (s := before) (t := t) fit
    exact ⟨u, eq⟩
  | range b es ks =>
    simp only [Held.sel?, selFitsExcept] at fit
    split at fit
    · obtain ⟨u, eq, _⟩ := fits_value (List.all_eq_true.mp fit p hp)
      exact ⟨u, eq⟩
    · cases fit

theorem dest_apart {T : Type} [DecidableEq T] {tc : TypeCells T} {t : T}
    {caller : ActId} {d : Place} {ds : List Place}
    (checked : Destination tc caller v ds d) (fit : selFitsExcept tc before [] t v.sel? = true)
    (gone : before.get? d = none) (z : Place) (hz : z ∈ heldPlaces v) : d.overlaps z = false := by
  rcases checked with ⟨y, rfl⟩ |
    ⟨_, nf, ctx, a, p, fn, args, ws, q, _, pairs, take, pass, val, entry, now, G, l, r, left, right,
      facts, hl, hr, picked, given, dest, sel⟩
  · obtain ⟨u, here⟩ := occupied fit z hz
    apply Bool.eq_false_iff.mpr
    intro over
    have root : z.root = .binding caller y := by
      rcases Bool.or_eq_true_iff.mp over with cover | cover
      · exact (ov_covers_iff.mp cover).1
      · exact (ov_covers_iff.mp cover).1.symm
    have empty : before.root? z.root = none := by
      rw [root]
      exact (Store.get?_root _ _).symm.trans gone
    rw [FrameStep.get?_of_root?_none empty] at here
    cases here
  · have sep := moveApart pairs take pass l hl r hr
    have distinct := (RowComparison.compare facts picked given).2.2 (by simp [overlapsLoc]; exact sep)
    have eq : heldPlaces v = right.places := by cases v <;> cases sel <;> rfl
    exact ov_unfrozen nf (distinct.1 _ dest _ (eq ▸ hz))

/-- The type check on the return row is needed only if this parameter
was written. Otherwise its selected values survive every edit. -/
theorem across (h : StaticPremises w permits src env start received)
    {ty : (R.setting src).Ty} {t : R.BodyTy} (own : R.ownType src ty = some t)
    {dests : List Place} {ts : List Place} (targets : v.targets = some ts)
    (whole : ∃ r : Root, rangeHeldOk (r, v) = true)
    (old : selFitsExcept (R.cells src) before [] t v.sel? = true)
    {caller : ActId} (checked : letI := R.bodyTypes src
      ∀ d ∈ dests, before.get? d = none → Destination (R.cells src) caller v dests d)
    (edits : ∀ p ∈ heldPlaces v, FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    {mode : Option RangeMode} {q : Place} {written : Prop}
    (typed : written → captureTyped (R.setting src) ty mode after q v = true)
    (apart : ¬ written → ∀ c, chosen c → ∀ p ∈ heldPlaces v, c.overlaps p = false) :
    CallWrites.FitsAcross (R.cells src) before after dests t v ts := by
  have places : heldPlaces v = ts := by cases v <;> cases targets <;> rfl
  letI := R.bodyTypes src
  refine ⟨fun d hd gone p hp => dest_apart (checked d hd gone) old gone p (places.symm ▸ hp), whole, old, ?_⟩
  by_cases writes : written
  · exact capture_fits h own old (typed writes)
  refine same_fit (fun p hp => ?_) old
  apply Classical.byContradiction
  intro changed
  obtain ⟨a, _, ⟨c, hc, over⟩, hit⟩ := (edits p hp).changes rfl changed
  exact Bool.false_ne_true ((ov_apart_of_covers (apart writes c hc p hp) over (ov_covers_refl p)).symm.trans hit)

private theorem head {p : Place} (ed : FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    (off : ∀ c, chosen c → c.covers p ≠ true) :
    RowKept.SameHead (before.get? p) (after.get? p) := by
  induction ed with
  | refl => exact .same _
  | put _ under _ put ih =>
    obtain ⟨c, hc, over⟩ := under
    exact ih.trans (RowKept.Edit.head (.inr ⟨_, put⟩) fun hit => off c hc (ov_covers_trans over hit))
  | same _ eq ih => rw [FrameStep.get?_of_root (q := p) eq]; exact ih

private theorem shorter {p z : Place} (above : z.covers p = true) (ne : z ≠ p) :
    z.path.length < p.path.length := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp above
  exact Nat.lt_of_not_le fun back => ne (by
    have paths := pre.eq_of_length (Nat.le_antisymm pre.length_le back)
    cases z; cases p; simp_all)

/-- A write may replace the selected value itself. -/
theorem ancestors {p z : Place} (ed : FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    (safe : WritesUnder.Spared chosen p) (above : z.covers p = true) (strict : p.covers z = false) :
    (after.get? z).map Held.shape = (before.get? z).map Held.shape := by
  have ne : z ≠ p := by rintro rfl; rw [above] at strict; cases strict
  exact WritesUnder.shape_after ed (ov_covers_iff.mp above).1.symm fun c hc =>
    safe c hc z above (shorter above ne)

/-- The base and selecting sets, unlike a writable target, also keep
their own head. This includes the base of a range with no elements. -/
theorem heads (edits : ∀ p ∈ heldPlaces v ++ v.support.places,
      FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    (safe : ∀ p ∈ heldPlaces v, WritesUnder.Spared chosen p)
    (support : ∀ p ∈ v.support.places, ∀ c, chosen c → c.covers p ≠ true) :
    WaysKept.HeadsKept before after v := by
  intro p z above which
  have root := (ov_covers_iff.mp above).1
  rcases which with ⟨hp, ne⟩ | hp
  · apply head (chosen := chosen) (root.symm ▸ edits p (List.mem_append_left _ hp))
    exact fun c hc => safe p hp c hc z above (shorter above ne)
  · apply head (chosen := chosen) (root.symm ▸ edits p (List.mem_append_right _ hp))
    exact fun c hc hit => support p hp c hc (ov_covers_trans hit above)


/-- Events after the entry binding may bind other references. Check
invalidation against the original places and support at each event. -/
def Preserves (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Prop :=
  (∀ us b, e.kind ≠ .refBind r us b) ∧ OtherSteps.Spares r ts base e ∧ completesState r ts base e = false

theorem extend {r : Root} {ts : List Place} {base : RefSupport} {i : Nat}
    (events : List Event) (t : History) (last : lastBind t r = some (i, ts, base))
    (valid : refValid t r = true) (ok : ∀ e ∈ events, Preserves r ts base e) :
    lastBind (t ++ events.toArray) r = some (i, ts, base) ∧ refValid (t ++ events.toArray) r = true := by
  induction events generalizing t with
  | nil => simpa using And.intro last valid
  | cons e es ih =>
    obtain ⟨quiet, safe, calm⟩ := ok e List.mem_cons_self
    have same : lastBind (t.push e) r = lastBind t r := by
      rw [Creation.last_push]
      split
      · rename_i q us b k
        by_cases eq : q = r
        · subst q
          exact (quiet _ _ k).elim
        · simp [eq]
      · rfl
    rw [ConsumeKeeps.append_cons_toArray]
    exact ih _ (same.trans last) (Creation.valid_push last valid e same safe calm)
      fun a ha => ok a (List.mem_cons_of_mem _ ha)

/-- Use the incoming control's actual arguments, including its copy.
The history ends after the return row for the copy and before it for
the parameter used by the definition. -/
theorem binding {next : Machine SourcePt} {act : ActId} {args : List (String × Held)}
    (bound : EntryRows.Bound next before act args) (logged : ExitHistory.Logged next.store next.trace)
    {x : String} {ts : List Place} (arg : (x, v) ∈ args) (targets : v.targets = some ts)
    {trace : History} {es : List Event} (since : trace = next.trace ++ es.toArray)
    (events : ∀ e ∈ es, Preserves (.binding act x) ts v.support e) :
    refValid trace (.binding act x) = true ∧
    ∃ i, lastBind trace (.binding act x) = some (i, ts, v.support) := by
  have root : next.store.root? (.binding act x) = some v := by
    rw [bound.stored]
    exact bindArgs_lookup _ _ _ bound.distinct arg
  obtain ⟨i, _, last, _⟩ := logged _ _ _ root targets
  obtain ⟨kept, valid⟩ := extend es _ last (bound.valid x v ts arg targets) events
  rw [since]
  exact ⟨valid, i, kept⟩


variable {m : Machine SourcePt} {prior : List (Machine SourcePt)} {b : BodyReturn R src m prior}

/-- The incoming step and the actual returning row belong to one call.
The definition can return from a different point of the same instance. -/
structure Run (b : BodyReturn R src m prior) (env : Env) (start : EntryStart) (received : start.Formed) where
  next : Machine SourcePt
  first : Frame SourcePt
  top : Strand SourcePt
  last : Machine SourcePt
  earlier : List (Machine SourcePt)
  strand : Strand SourcePt
  initial : first.act = (b.g.origin, (b.made.counts b.g.origin).acts)
  target : SuppliedAt R src b.g.point b.entry b.passed
  interval : CallInterval R src env start received b.s b.made b.earlier b.strand b.store b.entry b.passed
    last earlier b.k next top first
  returns : FrameReturns R src prior b.s strand last earlier b.k b.rs b.atEnd
  sig : EntrySig (R.setting src)
  instanceRun : ∃ result written, SuppliedRuns (R := R) src env start next b.s top first last b.s strand b.k
    b.info.callee sig result written
  logged : ExitHistory.Logged next.store next.trace

/-- The entry mark identifies the target selected at this occurrence.
The declaration lookup is then the very lookup of the returning instance. -/
theorem Run.selected (run : Run b env start received) :
    ∃ offset path t result written d,
      EntryCalls.AtToken (R.params src) (R.source src) b.g.point offset path ∧
      (R.params src).target b.g.point.fn offset = some t ∧ t.kind = .supplied b.entry ∧
      t.name = b.info.callee ∧ t.Binds b.passed ∧ DeclarationAgrees R src t run.sig result written d ∧
      SuppliedRuns (R := R) src env start run.next b.s run.top run.first run.last b.s run.strand b.k
        b.info.callee run.sig result written := by
  obtain ⟨offset, t, sig, ty, ws, d, target, kind, _, decl, _, agrees, _, _, binds, path, token⟩ := run.target
  obtain ⟨result, written, inst⟩ := run.instanceRun
  have mark := inst.first
  rw [run.interval.point] at mark
  have name := Option.some.inj ((agrees.entered _ kind).2.1.symm.trans mark)
  rw [name] at decl
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (Option.some.inj (decl.symm.trans inst.declared))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  exact ⟨offset, path, t, _, _, d, token, target, kind, name, binds, agrees, inst⟩

/-- The binding and the operand reading must belong to the same token.
Only the ordinary prefix is read as operands. The saved roots use the
returning declaration's parameter names, including for a renamed call. -/
theorem Run.references (run : Run b env start received) {site : CallSite} {places : CodePath → List Place}
    (read : ∀ offset path (t : CallTarget),
      EntryCalls.AtToken (R.params src) (R.source src) b.g.point offset path →
      (R.params src).target b.g.point.fn offset = some t → t.kind = .supplied b.entry →
      t.name = b.info.callee →
      ∃ actual, (R.functions src).fn? t.name = some actual ∧ DescribesCall t actual site ∧
        SelectsPaths places site ((b.passed.take t.params.length).map Prod.snd)) :
    RefArgsRealized (R.functions src) places { site with callee := b.info.callee } b.passed := by
  obtain ⟨offset, path, t, _, _, _, token, target, kind, name, binds, _⟩ := run.selected
  obtain ⟨actual, known, call, selects⟩ := read offset path t token target kind name
  obtain ⟨values, xs, pass, eq⟩ := binds
  have vals : (b.passed.take t.params.length).map Prod.snd = values := by
    rw [eq]
    exact CallTarget.values_of_pass (t := t) pass
  rw [vals] at selects
  have bound : t.bindsValues values b.passed = true :=
    CallTarget.bindsValues_iff.mpr ⟨xs, pass, eq⟩
  rw [← name]
  exact CallTarget.references known call selects bound

theorem Run.named (run : Run b env start received) : run.sig.fn = b.info.callee := by
  obtain ⟨_, _, _, _, _, _, _, _, _, name, _, agrees, _⟩ := run.selected
  exact agrees.name.trans name

def writes (b : BodyReturn R src m prior) (x : String) : Prop :=
  ∃ region, (x, region) ∈ (R.setting src).rowWrites b.info.callee

/-- Facts from argument checking and the definition, indexed by the
physical capture. Coverage is per root so private writes need no row
entry. The final typing implication is the return case of #2452. -/
structure Capture (run : Run b env start received) (x : String) (v : Held) (ty : (R.setting src).Ty) where
  body : Body R.BodyTy
  t : R.BodyTy
  own : R.ownType src ty = some t
  arg : (x, v) ∈ b.passed
  param : (x, t, BindMode.ref) ∈ body.params
  names : b.passed.map Prod.fst = body.boundNames
  copies : entriesPaired body b.passed = true
  counted : ∀ r, run.next.store.root? r = some v → v.counted
  whole : ∃ r : Root, rangeHeldOk (r, v) = true
  fits : selFitsExcept (R.cells src) b.store [] t v.sel? = true
  destinations : letI := R.bodyTypes src
    ∀ d ∈ b.dests, b.store.get? d = none → Destination (R.cells src) b.g.act v b.dests d
  selected : Place → Prop
  edits : ∀ p ∈ heldPlaces v ++ v.support.places,
    FrameStep.Edits (WritesUnder.Under selected) p.root b.store b.atEnd.store
  protectedParts : ∀ p ∈ heldPlaces v, WritesUnder.Spared selected p
  apart : ¬ writes b x → ∀ c, selected c → ∀ p ∈ heldPlaces v, c.overlaps p = false
  formal : ∃ pty, (x, pty, true) ∈ run.sig.params ∧ (R.setting src).referent pty = some ty
  base : Place
  initial : captureTyped (R.setting src) ty (run.sig.ranges.lookup x) run.next.store base v = true
  typed : ∀ result written, SuppliedRuns (R := R) src env start run.next b.s run.top run.first
      run.last b.s run.strand b.k b.info.callee run.sig result written →
    ∀ pty, (x, pty, true) ∈ run.sig.params → (R.setting src).referent pty = some ty →
    ∀ store es, execRow run.strand.reach (Code.rowAt (R.code src) b.k.point b.k.act)
      run.last.store [] = .ok store es (.ret b.rs) →
    run.next.store.root? (.binding b.k.act x) = some v →
    (∃ region, (x, region) ∈ (R.setting src).rowWrites run.sig.fn) →
    captureTyped (R.setting src) ty (run.sig.ranges.lookup x) run.next.store base v = true →
    captureTyped (R.setting src) ty (run.sig.ranges.lookup x) store base v = true

variable {run : Run b env start received} {x : String} {ty : (R.setting src).Ty}

/-- The supplied definition runs in its original activation. -/
theorem Run.act (run : Run b env start received) : b.k.act = run.first.act := by
  obtain ⟨_, _, inst⟩ := run.instanceRun
  exact inst.act

theorem Run.bound (run : Run b env start received) :
    EntryRows.Bound run.next b.store b.k.act b.passed :=
  run.act.symm ▸ run.interval.bound

/-- The same argument supplies both names. No inference from equality
of the values in two different slots is needed. -/
theorem Capture.pair (c : Capture run x v ty) :
    (entryName x, v) ∈ b.passed ∧ v.targets = some (heldPlaces v) := by
  obtain ⟨u, here, saved, ref⟩ := entry_pair c.names c.copies c.param
  have eq : u = v := Option.some.inj ((bindArgs_lookup b.store b.k.act _ run.bound.distinct here).symm.trans
    (bindArgs_lookup _ _ _ run.bound.distinct c.arg))
  subst u
  refine ⟨saved, ?_⟩
  cases v <;> first | rfl | cases ref

theorem Capture.fit (c : Capture run x v ty) (h : StaticPremises w permits src env start received) :
    v.counted ∧ CallWrites.FitsAcross (R.cells src) b.store b.atEnd.store b.dests c.t v (heldPlaces v) := by
  have held : run.next.store.root? (.binding b.k.act x) = some v := by
    rw [run.bound.stored]
    exact bindArgs_lookup _ _ _ run.bound.distinct c.arg
  refine ⟨c.counted _ held, across h c.own c.pair.2 c.whole c.fits (caller := b.g.act) c.destinations
    (fun p hp => c.edits p (List.mem_append_left _ hp)) (mode := run.sig.ranges.lookup x) (q := c.base) ?_ c.apart⟩
  intro wrote
  obtain ⟨store, es, row, end_⟩ := run.returns.row
  rw [end_, Machine.afterRow_store]
  obtain ⟨result, written, inst⟩ := run.instanceRun
  obtain ⟨pty, param, referent⟩ := c.formal
  exact c.typed result written inst pty param referent store es row held (by rw [run.named]; exact wrote) c.initial

theorem written_passed (h : StaticPremises w permits src env start received)
    (c : Capture run x v ty) {region : RowRegion}
    (_write : (x, region) ∈ (R.setting src).rowWrites b.info.callee) :
    v.counted ∧ ∃ t ts, R.ownType src ty = some t ∧ v.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) b.store b.atEnd.store b.dests t v ts ∧
      ∀ p ∈ ts, ∀ z : Place, z.covers p = true → p.covers z = false →
        (b.atEnd.store.get? z).map Held.shape = (b.store.get? z).map Held.shape := by
  obtain ⟨counted, fit⟩ := c.fit h
  exact ⟨counted, c.t, _, c.own, c.pair.2, fit, fun p hp _ above strict =>
    ancestors (c.edits p (List.mem_append_left _ hp)) (c.protectedParts p hp) above strict⟩

/-- Comparison protects a read's support. The two event intervals have
different endpoints, since the return row can write. -/
structure Read (c : Capture run x v ty) : Prop where
  support : ∀ p ∈ v.support.places, ∀ a, c.selected a → a.covers p ≠ true
  readable : ∀ p ∈ heldPlaces v ++ v.support.places, StrandLocal.Readable id b.s b.under.holding p.root
  old : ∀ p ∈ heldPlaces v ++ v.support.places, ∀ a y, p.root = .binding a y → FrameStep.Allocated b.made a
  events : ∀ y trace, (y = x ∧ trace = run.last.trace) ∨ (y = entryName x ∧ trace = b.atEnd.trace) →
    ∃ es : List Event, trace = run.next.trace ++ es.toArray ∧
      ∀ e ∈ es, Preserves (.binding b.k.act y) (heldPlaces v) v.support e

theorem read_passed (h : StaticPremises w permits src env start received)
    (c : Capture run x v ty) (read : b.info.readsThrough x) (checks : b.info.readsThrough x → Read c) :
    refValid run.last.trace (.binding b.k.act x) = true ∧
    refValid b.atEnd.trace (.binding b.k.act (entryName x)) = true ∧ v.counted ∧
    CallWrites.FitsAcross (R.cells src) b.store b.atEnd.store b.dests c.t v (heldPlaces v) ∧
    (∃ i, lastBind b.atEnd.trace (.binding b.k.act (entryName x)) = some (i, heldPlaces v, v.support)) ∧
    (∀ p ∈ heldPlaces v ++ v.support.places, KeptRoot b.s b.under.holding b.k.act p.root) ∧
    WaysKept.HeadsKept b.store b.atEnd.store v := by
  have ok := checks read
  obtain ⟨_, before_, safe⟩ := ok.events x run.last.trace (.inl ⟨rfl, rfl⟩)
  obtain ⟨_, after_, saved⟩ := ok.events (entryName x) b.atEnd.trace (.inr ⟨rfl, rfl⟩)
  obtain ⟨valid, last⟩ := binding run.bound run.logged c.pair.1 c.pair.2 after_ saved
  obtain ⟨counted, fit⟩ := c.fit h
  refine ⟨(binding run.bound run.logged c.arg c.pair.2 before_ safe).1, valid, counted, fit, last, ?_,
    heads c.edits c.protectedParts ok.support⟩
  intro p hp
  refine ⟨ok.readable p hp, fun y eq => run.interval.fresh ?_⟩
  rw [← run.act]
  exact ok.old p hp _ y eq

end Kernel.DescribeProof.Returns.Supplied
