module

public import Whitefoot.SafetyProof.HostSource
public import Whitefoot.SafetyProof.HostComparison
public import Whitefoot.SafetyProof.HostEntry
public import Whitefoot.RowsAlong

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
  {child : Strand SourcePt} {f : Frame SourcePt} {fn : HostFn} {args : List Owned}
  {dest : Place} {ps : List Place} {q : SourcePt} {t : Store} {events : List RowEvent}

/-- The source occurrence and its control, with addresses on both sides
of member relocation. The argument list precedes any reconstruction
from the store left by the row. -/
structure CapturedHost (R : Reader) (src : SourceProgram) (f : Frame SourcePt)
    (fn : HostFn) (args : List Owned) (dest : Place) (ps : List Place) (q : SourcePt) (cut : HostSource.Cut) where
  member : MemberAt
  caller : SourceFn
  info : PosInfo
  scope : List (String × String)
  stmt : Tree
  expr : Tree
  target : CallTarget
  trees : List Tree
  writes : List String
  held : List Held
  bound : List (String × Held)
  original : Place
  next : SourcePt
  offset : Nat
  role : f.point.caller = some (.member member)
  function : (R.source src).fn? f.point.fn = some caller
  position : posInfo caller f.point.pos = some info
  carried : HostSource.ScopeAt info f.point stmt scope
  site : DescribeProof.RowCall stmt expr
  instanceAt : instanceOf? (R.params src) (R.source src) f.point.fn none expr = some (target, trees)
  token : ∃ ck tok, expr.kids = [.node "call" ck] ∧
    (((Tree.node "call" ck).kids.find? (·.prod == "callee")).bind fun c => c.tokens.head?) = some tok ∧
    tok.start = offset
  found : (R.params src).target f.point.fn offset = some target
  kind : target.kind = .host fn writes false
  waits : target.waits = false
  pass : passArgs target.params held = .ok bound
  result : HostSource.Result (R.code src).marking.base.params (R.source src) f.point.fn f.act stmt target trees original held
    member scope info.fuel cut
  owned : (held.filterMap fun | .owned v => some v | _ => none) = args
  place : member.place f.act original = dest
  places : (writes.flatMap fun x =>
    (((boundArgs (referencesOf target.params) bound).lookup x).bind (·.targets)).getD []).map
      (member.place f.act) = ps
  resume : member.next next = q

theorem Edge.captureHost
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events) :
    Nonempty (CapturedHost R src f fn args dest ps q ⟨child.reach,b.store,t,events⟩) := by
  obtain ⟨w, original, raw, next, role, point, place, places, resume⟩ :=
    edge.hostSource checks tells lookup frames path
  obtain ⟨caller, info, stmt, scope, function, position, carried, record⟩ := point
  obtain ⟨expr, target, trees, writes, held, bound, site, inst, kind, waits, pass, result, owned, eq⟩ := record
  obtain ⟨ck, _, kids, _, _, atCall⟩ := DescribeProof.instance_shape inst
  unfold Kernel.instanceAt at atCall
  obtain ⟨tok, token, found⟩ := Option.bind_eq_some_iff.mp atCall
  subst raw
  exact ⟨⟨w, caller, info, scope, stmt, expr, target, trees, writes, held, bound, original, next, tok.start,
    role, function, position, carried, site, inst, ⟨ck, tok, kids, token, rfl⟩, found, kind, waits, pass,
    result, owned, place, places, resume⟩⟩

/-- Use only the declarations returned at this offset. Both the names and
types stay on the same entries when their addresses change. -/
theorem CapturedHost.passed {cut : HostSource.Cut} (c : CapturedHost R src f fn args dest ps q cut)
    {sig ty written d} (ag : DeclarationAgrees R src c.target sig ty written d) :
    ∃ params targets, HostPassed (R.setting src) sig args ps params targets ∧
      params.map (·.held) = c.held.map (c.member.held f.act) := by
  obtain ⟨params, targets, passed, held⟩ := hostPassedOfBindings ag c.kind f.act c.pass
  obtain ⟨moved, actual⟩ := HostRelocation.passed c.member f.act passed held
  have transport {as bs : List Owned} {xs ys : List Place} {entries table}
      (a : as = bs) (b : xs = ys) (h : HostPassed (R.setting src) sig as xs entries table) :
      HostPassed (R.setting src) sig bs ys entries table := by
    subst bs
    subst ys
    exact h
  exact ⟨_, _, transport c.owned c.places moved, actual⟩

/-- This projection needs no storage hypothesis, even when the result
position was consumed by an update. -/
theorem Edge.hostTable
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start) :
    ∃ c : CapturedHost R src f fn args dest ps q ⟨child.reach,b.store,t,events⟩, ∃ sig ty written d params targets,
      R.declaration src c.target.name = some (sig, ty, written) ∧
      (R.stateParams src).declared c.target.name = some d ∧
      DeclarationAgrees R src c.target sig ty written d ∧
      HostPassed (R.setting src) sig args ps params targets ∧
      params.map (·.held) = c.held.map (c.member.held f.act) ∧
      hostTargets? (R.setting src) (R.hostArguments src f.point f.act t)
        (((R.setting src).rowWrites sig.fn).map Prod.fst) = some targets := by
  obtain ⟨c⟩ := edge.captureHost checks tells lookup frames path
  obtain ⟨sig, ty, written, d, declared, state, ag⟩ := decls _ _ _ c.found
  obtain ⟨params, targets, passed, held⟩ := c.passed ag
  refine ⟨c, sig, ty, written, d, params, targets, declared, state, ag, passed, held, ?_⟩
  rw [← (ag.host _ _ _ c.kind).1] at declared
  exact (agree b y child f t events fn args false dest ps q sig ty written
    (edge.runningFrom lookup frames) ((CutRow.path_runs path).trans (by rw [execRow]))
    declared params targets passed).2

/-- A complete application for child bindings. The control alone
identifies the addresses, including any repeated writes. -/
theorem Edge.hostSourceBindings
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (result : ∃ name, child.reached dest = Place.binding (child.id, 0) name)
    (writes : ∀ p ∈ ps, ∃ name, child.reached p = Place.binding (child.id, 0) name) :
    CutOperands R src child f t (.finish (.host fn args false dest ps q)) := by
  obtain ⟨c⟩ := edge.captureHost checks tells lookup frames path
  apply edge.hostOperands lookup frames path decls agree c.found c.kind
  intro sig ty written d _ _ ag
  obtain ⟨params, targets, passed, _⟩ := c.passed ag
  refine ⟨_, _, passed, ?_⟩
  obtain ⟨name, eq⟩ := result
  rw [eq]
  apply HostSlots.bindings (edge.activeChild lookup path)
  intro x hx
  apply writes
  rw [← passed.2.2.2.2]
  exact List.mem_map_of_mem hx

/-- No write can be strictly above a whole binding. The activation
comes from the launch, including any inherited redirection. -/
theorem Edge.hostBindingResult {ms : Nat → Machine SourcePt} {p j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {next : SourcePt}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src)
      m (ms j) (ms (j+1)) st.id y k)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs next y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs next)
    (formed : SitesFormed (R.code src))
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.host fn args false dest ps q)) t events)
    (outer : ∀ w, g.point.inside = some w → ∀ n, w.home g.act n ∈ (ms j).store.acts)
    (c : CapturedHost R src f fn args dest ps q ⟨child.reach,(ms (j+1)).store,t,events⟩)
    (whole : ∃ name, c.original = Place.binding f.act name) :
    (∀ v, Writable t child.writes (child.reached dest) (.owned v)) ∧
      ∀ z : Place, z.covers dest = true → z = dest := by
  obtain ⟨x, original⟩ := whole
  have place : dest = Place.binding (c.member.home f.act x) x := by
    refine c.place.symm.trans ?_
    rw [original]
    simp [MemberAt.place, Place.binding]
  obtain ⟨_, _, _, ready⟩ := L.running
  have live := launchDestination L batch formed lookup frames path
    (dest := dest) ⟨x, .inr ⟨c.member, c.role, place⟩⟩ outer
    (liveRedirects L.begins.begins.running.1 ready.lookup ready.active)
  obtain ⟨a, n, hit⟩ := edge.wholeBinding lookup (c.member.home f.act x) x
  rw [← place] at hit
  have active : a ∈ t.acts := by
    by_cases eq : a = (child.id, 0)
    · rw [eq]; exact edge.activeChild lookup path
    · exact live a n hit eq
  constructor
  · rw [hit]
    exact fun _ => ⟨FirstAccess.binding_there active n, rfl, rfl⟩
  · rintro ⟨r, steps⟩ h
    rw [place] at h ⊢
    obtain ⟨root, pre⟩ := ov_covers_iff.mp h
    have nil : steps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero pre.length_le)
    change Root.binding _ _ = r at root
    subst r
    subst steps
    rfl

/-- The type of one write comes from its own argument and the shape of
that argument, independently of the order in which the formal compares it. -/
theorem typedWriteAt {σ : StateSetting} {sig : EntrySig σ} {params targets hs}
    (passed : HostPassed σ sig args ps params targets) (held : params.map (·.held) = hs)
    {z : Place} {a : σ.Ty} (mem : (z,a) ∈ targets) :
    ∃ i x ty h rt, HostWriteAt σ sig hs i z ∧ sig.params[i]? = some (x,ty,true) ∧
      hs[i]? = some h ∧ σ.referent ty = some rt ∧
      (if h.base.isSome then σ.element rt else some rt) = some a := by
  obtain ⟨_, atIndex⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, x, i, e, es, _, _, row, arg, found, sel, elem, _, _, rt, refer, eq⟩ :=
    hostTargetTypedAt passed.2.2.2.1 atIndex
  have name : e.name = x := by simpa using List.find?_some found
  have param : sig.params[i]? = some (x, e.ty, true) := by
    simp [← passed.1, arg, name, sel]
  have atHeld : hs[i]? = some e.held := by rw [← held, List.getElem?_map, arg]; rfl
  exact ⟨i, x, e.ty, e.held, rt, ⟨x, e.ty, e.held, es, param, List.mem_of_getElem? row,
    atHeld, sel, List.mem_of_getElem? elem⟩, param, atHeld, refer, eq⟩

private theorem exchangeDistinct (w : MemberAt) (a : ActId) (es : List Place)
    (ok : distinctPlaces es = true) :
    distinctPlaces (es.map (Place.renamed (w.exchange a))) = true := by
  have inj : Function.Injective (Place.renamed (w.exchange a)) := by
    apply Function.LeftInverse.injective (g := Place.renamed (w.exchange a))
    intro p
    simp [Place.renamed, MemberAt.exchange, swapOwner_twice]
  induction es with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, distinctPlaces, Bool.and_eq_true, Bool.not_eq_true'] at ok ⊢
    refine ⟨Bool.eq_false_iff.mpr ?_, ih ok.2⟩
    intro hit
    obtain ⟨q, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
    exact Bool.eq_false_iff.mp ok.1 (List.contains_iff_mem.mpr (inj eq ▸ mem))

/-- The exchange changes the base and every element together, including
ranges in bindings that this frame cannot see. -/
theorem exchangedRanges (w : MemberAt) (a : ActId) (ok : rangesWellFormed t = true) :
    rangesWellFormed (t.renamed (w.exchange a)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨⟨r, h⟩, mem, rfl⟩ := List.mem_map.mp hx
  cases h with
  | owned | ref => rfl
  | range base es ks =>
    obtain ⟨slots, distinct⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, exchangeDistinct w a es distinct⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact beq_iff_eq.mpr (congrArg (Place.renamed (w.exchange a))
      (beq_iff_eq.mp (List.all_eq_true.mp slots q hq)))

/-- Check entry arguments at the owner of each snapshot. A selector can
have a different owner from the snapshot or the range it supports. -/
theorem exchangedOutside (w : MemberAt) (a : ActId)
    (owners : ∀ n h, (Root.binding (w.home a n) n, h) ∈ t.roots → isEntryName n = true →
      ∀ z ∈ h.targets.getD [] ++ h.support.places, ∀ b x,
        z.root = .binding b x → b ≠ w.home a x) :
    passedRefsOutside (t.renamed (w.exchange a)) w.base = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨⟨r, h⟩, mem, rfl⟩ := List.mem_map.mp hx
  change passedOutside w.base (w.exchange a r, h.renamed (w.exchange a)) = true
  cases eq : w.exchange a r with
  | binding b n =>
    simp only [passedOutside, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
    by_cases same : b = w.base
    · subst b
      by_cases entry : isEntryName n = true
      · right
        have root : r = .binding (w.home a n) n := by
          rw [← swapOwner_twice w.base (w.home a) r, ← MemberAt.exchange, eq]
          simp [MemberAt.exchange, swapOwner]
        rw [root] at mem
        have all : ((h.targets.getD [] ++ h.support.places).all fun p =>
            outsideAct w.base (p.renamed (w.exchange a))) = true := by
          apply List.all_eq_true.mpr
          intro p hp
          simp only [outsideAct, Place.renamed, MemberAt.exchange]
          cases er : p.root with
          | binding c name =>
            have ne := owners _ _ mem entry p hp c name er
            by_cases e : c = w.base
            · subst c
              simp [swapOwner, Ne.symm ne]
            · simp [swapOwner, e, ne]
          | _ => rfl
        cases h with
        | owned => rfl
        | ref | range => simpa [Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places,
            Held.renamed, List.all_map, Function.comp_def] using all
      · exact .inl (.inr (Bool.eq_false_iff.mpr entry))
    · exact .inl (.inl same)
  | _ => rfl

theorem CapturedHost.comparisonHeld {ms : Nat → Machine SourcePt} {p j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {next : SourcePt}
    {cut : HostSource.Cut} (c : CapturedHost R src f fn args dest ps q cut)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs next y k)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun v => ¬ Race v.trace ∧ Prior v) (ms p))
    (prep : Preparation (R.started src start received) env ms j st g)
    (earlier : ∀ i, i ≤ j → rangesWellFormed (ms i).store = true)
    (owners : ∀ n h, (Root.binding (c.member.home f.act n) n, h) ∈ (ms (j+1)).store.roots →
      isEntryName n = true → ∀ z ∈ h.targets.getD [] ++ h.support.places, ∀ b x,
        z.root = .binding b x → b ≠ c.member.home f.act x) :
    heldWellFormed ((ms (j+1)).store.renamed (c.member.exchange f.act)) f.readAct = true := by
  have act : f.readAct = c.member.base := by
    change f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = _
    simp [SourcePt.callAct?, SourcePt.inside, c.role]
  rw [act]
  exact Bool.and_eq_true_iff.mpr ⟨exchangedOutside _ _ owners,
    exchangedRanges _ _ (rangesAtLaunch run L names past prep earlier)⟩

/-- Storage facts at the completed cut, before the first control write.
A moved update may have left the final component empty. -/
def HostAddress (R : Reader) (src : SourceProgram) (t : Store) (allowed : List ObjId)
    (p : Place) (a : (R.setting src).Ty) : Prop :=
  ((∃ old, t.get? p = some (.owned old)) ∨ (t.rootExists p.root = true ∧ lastPart t p = true)) ∧
  ((∃ act x, p.root = .binding act x) ∨ ∃ o ∈ allowed, p.root = .state o) ∧
  ∃ rootTy ty holes, R.ownType src a = some ty ∧
    RowKept.walk (R.cells src) t ⟨p.root, []⟩ rootTy p.path = some ty ∧
    holdsFitExcept (R.cells src) t rootTy ⟨p.root, []⟩ holes = true ∧
    ∀ h ∈ holes, h.covers p = true → h = p

/-- Apply the comparison at the witness's node. The storage inputs are
indexed by the original reference or range element, before flattening.
No write success or separation of two addresses is an input. -/
theorem Edge.hostCompared {ms : Nat → Machine SourcePt} {p j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {next : SourcePt}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src)
      (ms p) (ms j) (ms (j+1)) st.id y k)
    (w : Witness R) (accepted : R.Accepts src)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (run : RunTo (R.started src start received) env ms p)
    (past : PrefixInduction.Before (R.started src start received) env (fun v => ¬ Race v.trace ∧ Prior v) (ms p))
    (prep : Preparation (R.started src start received) env ms j st g)
    (earlier : ∀ i, i ≤ j → rangesWellFormed (ms i).store = true)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs next y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs next)
    (formed : SitesFormed (R.code src))
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.host fn args false dest ps q)) t events)
    (outer : ∀ w, g.point.inside = some w → ∀ n, w.home g.act n ∈ (ms j).store.acts)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (typed : ∀ a u, R.ownType src a = some u →
      ∀ v, (R.setting src).typed v a = fitsTy (R.cells src) u v)
    {i n caller body site}
    (node : w.nodeOf f.point = some (i,n))
    (runs : RunsAgree w.views w.nodeOf.node (w.realization src) w.ownVal)
    {permits : HostPermits} (base : R.TrustedBase permits src env start)
    (read : (R.functions src).fn? (w.views.name i) = some caller)
    (view : caller.body = some body)
    (atSite : (body.node (w.views.node i n)).callSite? = some site)
    {tyOf : R.BodyTy → (R.setting src).Ty} {spelling : List String}
    {entry : Store} :
    ∃ c : CapturedHost R src f fn args dest ps q ⟨child.reach,(ms (j+1)).store,t,events⟩, ∃ sig ty written d formal,
    boundaryOf (R.functions src) site.callee = some formal ∧
    R.declaration src c.target.name = some (sig, ty, written) ∧
    (R.stateParams src).declared c.target.name = some d ∧
    DeclarationAgrees R src c.target sig ty written d ∧
    letI := R.bodyTypes src
    let o := R.nodeStates src (w.views.name i) (w.views.node i n)
    let rename := c.member.exchange f.act
    let now := (ms (j+1)).store.renamed rename
    let selects := SelectsAt o (w.callVal (ms (j+1)) f) now f.readAct (w.targets (ms (j+1)) f) rename
    let hs := c.held.map (c.member.held f.act)
    (∃ actual, boundaryOf (R.functions src) c.target.name = some actual ∧
      CallViewsAgree sig.fn sig tyOf actual ∧ SuppliedBinding spelling c.target.name site actual formal) →
    (∀ h ∈ c.held, ∀ r : Root, rangeHeldOk (r, h) = true) →
    (∀ n h, (Root.binding (c.member.home f.act n) n, h) ∈ (ms (j+1)).store.roots →
      isEntryName n = true → ∀ z ∈ h.targets.getD [] ++ h.support.places, ∀ b x,
        z.root = .binding b x → b ≠ c.member.home f.act x) →
    LawfulCells o.tc →
    (∀ q : Query R.BodyTy, q.isApart = false → (o.withRow caller.boundary).pr q = true →
      q.holds o.tc (w.callVal (ms (j+1)) f) entry f.readAct = true) →
    (∀ p q x y, (o.withRow caller.boundary).pr (.apart p q) = true →
      RowComparison.Cut o.tc (w.callVal (ms (j+1)) f) now f.readAct p x →
      RowComparison.Cut o.tc (w.callVal (ms (j+1)) f) now f.readAct q y → x.Apart y) →
    (∀ l z, HostWriteAt (R.setting src) sig hs l z →
      ∃ paths r, site.args[l]? = some (.ref paths) ∧ r ∈ paths ∧ selects r z) →
    (∀ l z x a h rt u, HostWriteAt (R.setting src) sig hs l z →
      sig.params[l]? = some (x,a,true) → hs[l]? = some h → (R.setting src).referent a = some rt →
      (if h.base.isSome then (R.setting src).element rt else some rt) = some u →
      HostAddress R src t child.writes (child.reached z) u) →
    ((∃ x, c.original = Place.binding f.act x) ∨
      ∃ move r offsets name, site.args[0]? = some (.byValue move (some r) offsets name) ∧
        selects r dest ∧ HostAddress R src t child.writes (child.reached dest) ty) →
    CutOperands R src child f t (.finish (.host fn args false dest ps q)) ∧
      (R.layout src).site f.point = some (w.views.name i, w.views.node i n) ∧
      ControlReady env ((ms (j+1)).afterRow child.id t events) (tick child) f
        (.host fn args false dest ps q) := by
  letI := R.bodyTypes src
  obtain ⟨c⟩ := edge.captureHost checks tells lookup frames path
  obtain ⟨sig, ty, written, d, declared, state, agreement⟩ := decls _ _ _ c.found
  have pass := (accepted_body accepted.calls read view).2 (w.views.node i n)
  rw [fn_name read] at pass
  obtain ⟨formal, resolved, _⟩ := accepted_call pass atSite
  refine ⟨c, sig, ty, written, d, formal, resolved, declared, state, agreement, ?_⟩
  intro o rename now selects hs linked shape owners cells answers apart selection address result
  have facts : RowComparison.RowFacts o.tc (o.withRow caller.boundary).pr
      (w.callVal (ms (j+1)) f) entry now f.readAct :=
    ⟨cells, c.comparisonHeld run L names past prep earlier owners, answers, apart⟩
  obtain ⟨actual, _, views, binding⟩ := linked
  suffices cut : CutOperands R src child f t (.finish (.host fn args false dest ps q)) by
    refine ⟨cut, runs.1 _ _ _ node, ?_⟩
    obtain ⟨_, _, _, _, dec, selected, places, slots⟩ := cut
    exact edge.hostAt base lookup frames path dec selected places slots
  apply edge.hostOperands lookup frames path decls agree c.found c.kind
  intro sig' ty' written' d' dec st' ag
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (dec.symm.trans declared)) |>.imp_right Prod.mk.inj
  cases Option.some.inj (st'.symm.trans state)
  obtain ⟨params, targets, passed, held⟩ := c.passed ag
  have ready : ∀ z a, HostAddress R src t child.writes z a → ∀ v,
      typedHeld (R.setting src) (.owned v) a = true → Writable t child.writes z (.owned v) := by
    rintro z a ⟨present, home, _, _, _, own, walk, fits, off⟩ v hv
    exact edge.writableAtCut path present home walk fits off (typed _ _ own) hv
  have sep := fun l z (h : HostWriteAt (R.setting src) _ hs l z) =>
    hostSeparation ag c.kind views binding accepted.calls read view atSite resolved facts selection h
  have endAt : (∀ v, typedHeld (R.setting src) (.owned v) ty' = true →
        Writable t child.writes (child.reached dest) (.owned v)) ∧
      ∀ z ∈ ps, z.covers dest = true → z = dest := by
    rcases result with whole | ⟨move, r, offsets, name, first, sel, addr⟩
    · obtain ⟨live, keep⟩ := edge.hostBindingResult L batch formed lookup frames path outer c whole
      exact ⟨fun v _ => live v, fun z _ => keep z⟩
    refine ⟨ready _ _ addr, ?_⟩
    intro z mem cover
    rw [← passed.2.2.2.2] at mem
    obtain ⟨⟨_, a⟩, hz, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, _, _, _, _, write, _⟩ := typedWriteAt passed held hz
    exact False.elim (Bool.eq_false_iff.mp (StorePut.not_covers_of_overlaps
      ((sep l _ write).2 move r offsets name dest first sel)).1 cover)
  refine ⟨_, _, passed, edge.hostSlots names lookup path passed.2.2.2.2 endAt.1 ?_ endAt.2
    (hostWriteOrder passed held (relocatedSlots c.member f.act shape)
      fun l l' z z' ne h => (sep l z h).1 l' z' ne)⟩
  rintro ⟨z,a⟩ hz
  obtain ⟨l, x, u, h, rt, write, arg, atHeld, ref, elem⟩ := typedWriteAt passed held hz
  exact ready _ _ (address l z x u h rt a write arg atHeld ref elem)

#print axioms Edge.hostTable
#print axioms Edge.hostSourceBindings
#print axioms Edge.hostBindingResult
#print axioms typedWriteAt
#print axioms CapturedHost.comparisonHeld
#print axioms Edge.hostCompared

end Kernel.MemberEntry
