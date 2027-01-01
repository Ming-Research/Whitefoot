module

public import Whitefoot.DescribeProof.Expressions.ExchangeThrough
public import Whitefoot.DescribeProof.Expressions.ExchangeChild
public import Whitefoot.DescribeProof.Expressions.ExchangeSiteHeld
public import Whitefoot.DescribeProof.Expressions.ExchangeStarts
public import Whitefoot.DescribeProof.Expressions.ExchangeTemporaryRoot
public import Whitefoot.DescribeProof.Expressions.ExchangeTemporarySlots
public import Whitefoot.DescribeProof.Expressions.ExchangeUnaliased
public import Whitefoot.DescribeProof.Expressions.ExchangeUnheld
public import Whitefoot.DescribeProof.Expressions.ExchangeWhole
public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.DescribeProof.Expressions.PlaceRows

/-! # The cut between the two writes of one exchange [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.ValueActs StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The two walks, both saved values and the step taken at the first write.
The second write occurs only in the remaining list of acts. -/
structure ExchangePrefix (u : ExchangeSite R src m prior) where
  S : State (R.setting src)
  state : S = (u.st.applyAll u.as).applyAll u.bs
  T : State (R.setting src)
  read : T = (S.perform u.i).perform u.j
  out : SValuation → Prop
  reads : ActsTaken (R.setting src) S [u.i,u.j] u.endWalk u.endWalk u.out out
  sx : Saved T u.endWalk out (u.name ++ " operand 0") (.owned u.x)
  sy : Saved T u.endWalk out (u.name ++ " operand 1") (.owned u.y)
  named : ∀ v, out v → CoversUnder (R.setting src) T u.endWalk v →
    u.l.Is T u.endWalk v u.p ∧ u.r.Is T u.endWalk v u.q
  b : ArrivalAt (R.setting src)
  after : SValuation → Prop
  taken : ActsTaken (R.setting src) T [u.c] u.endWalk b out after
  put : u.endWalk.store.put u.p (some (.owned u.y)) = some b.store
  same : b.place = u.endWalk.place
  next : InRow R src m prior u.s u.f
    (u.acc ++ u.es ++ u.es' ++ [.access { kind := .read, place := u.p } none,
      .access { kind := .read, place := u.q } none] ++ changeRecords u.p (some (.owned u.y)))
    [u.d,.lit u.name .unit u.ty] (T.perform u.c) b after
  z : SValuation
  hz : after z
  cz : CoversUnder (R.setting src) (T.perform u.c) b z
  v : SValuation
  before : out v
  cv : CoversUnder (R.setting src) T u.endWalk v
  memo : evalAll (R.setting src) z T = evalAll (R.setting src) v T
  places : z.place = v.place
  took : z.took = v.took
  root : String
  old : String
  ty : (R.setting src).Ty
  base : Place
  path : Path
  write : Writes.Wrote T (T.perform u.c) u.endWalk z root old ty base u.p path (some (.owned u.y))
  ref : String
  via : u.r.through = some ref

variable {u : ExchangeSite R src m prior}

theorem ExchangePrefix.edge (c : ExchangePrefix u) :
    OnEdge R src m prior u.s u.f [u.c,u.d,.lit u.name .unit u.ty] c.T u.endWalk c.out := by
  rw [c.read]
  apply onEdge_after (xs := [u.i,u.j]) (ys := [u.c,u.d,.lit u.name .unit u.ty]) _ c.reads
  rw [c.state]
  exact u.located.last.on


/-- A holder of the right operand is an ordinary binding. -/
theorem ExchangePrefix.holder_ordinary {w : Witness R} {env : Env} {start : EntryStart}
    {received : start.Formed} {permits : HostPermits} {A : Place → (R.setting src).Ty → Prop}
    (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received)
    (alive : AliveNumbers c.T c.v u.endWalk A)
    {r ver : String} (mem : (r,ver) ∈ c.T.holdersOf c.ref) :
    c.T.formal? r = none := by
  obtain ⟨wf,acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form,tail⟩ := RootTypes.formed_cons acts
  obtain ⟨⟨_,_,place⟩,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨_,tr,_,_,typed,refer,_⟩ := HeldReferences.through_parts place
  have wd := u.wd
  simp only [PlaceAt.writing,c.via,Option.some.injEq] at wd
  rw [← wd] at tail
  have known := placesKnown_before h.laws wf (acts := [u.c]) (by simp [State.actsFormed,form]) typed
    (placesKnown_act (path := u.r.path) (ref := c.ref) rfl (RootTypes.formed_cons tail).1)
  obtain ⟨root,_,link,types⟩ := holder_link_of_plain h.laws wf alive.plain mem
  cases eq : c.T.formal? r with
  | none => rfl
  | some d =>
      have no := alive.clean r ver tr root (.inl (by rw [eq]; rfl))
        (types.symm.trans typed) (by rw [refer]; rfl)
      unfold State.placesKnown at link known
      rw [known_canon c.T _ (canon_of_has wf (has_of_tyOf typed)),known] at link
      exact nomatch link.trans no

/-- Different aliases of the second operand all hold the canonical
value. Only the incoming liveness of an escaping alias needs a
history argument. -/
theorem ExchangePrefix.alias_value {w : Witness R} {env : Env} {start : EntryStart}
    {received : start.Formed} {permits : HostPermits} {A : Place → (R.setting src).Ty → Prop}
    (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received)
    (alive : AliveNumbers c.T c.v u.endWalk A)
    {r ver : String} {loc : Place} (mem : (r,ver) ∈ c.T.holdersOf c.ref)
    (placed : u.endWalk.place r = some loc) :
    u.endWalk.store.get? loc = contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) := by
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨⟨_,_,place⟩,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨_,_,_,content,_⟩ := HeldReferences.through_parts place
  obtain ⟨root,_⟩ := holder_link_of_plain h.laws wf alive.plain mem
  have own := c.holder_ordinary h alive mem
  rw [(ordinary_held c.cv root own placed).1,content]
  rcases (holder_kind mem).2 with ⟨n,node,kind⟩ | ⟨n,node,kind | ⟨old,kind⟩⟩
  · obtain ⟨among,named⟩ := node?_mem node
    rw [← named] at content
    have value := val_content wf among kind content
    unfold nodeContent at value
    rw [kind] at value
    exact value
  · obtain ⟨among,named⟩ := node?_mem node
    have value := node_content wf c.v among
    unfold evalNode nodeContent at value
    rw [kind] at value
    rw [← named]
    exact value.trans content
  · exact absurd kind (alive.plain r ver n old _ root node)

/-- No target of a reference is a binding that holds a reference, so the
first write versions none. -/
theorem ExchangePrefix.unreferred {w : Witness R} {env : Env} {start : EntryStart}
    {received : start.Formed} {permits : HostPermits}
    (c : ExchangePrefix u) (know : FormalsApart.RunsKnown R src)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {n : Nat} {name k : String} {t : RefTarget}
    (among : t ∈ c.T.targetsOf n name) (root : (t.root,k) ∈ c.T.roots) {tr ty : (R.setting src).Ty}
    (typed : c.T.tyOf k = some tr) (refer : (R.setting src).referent tr = some ty) {loc : Place} {g : Held}
    (placed : u.endWalk.place t.root = some loc) (stored : u.endWalk.store.get? loc = some g)
    (refers : g.targets.isNone = false) : False := by
  have once := exchange_roots_once know h.accepts c.edge
  have machine := (edge_unreferred h.accepts h.reads h.laws c.edge).target among
    (RootTypes.rootTyOf_some (once.listed_ver root) typed) refer
  have reads := c.reads
  have cover := c.cv
  rw [c.read] at cover
  have admits := (acts_back (acts := [u.i,u.j]) reads ⟨c.v,c.before,cover⟩).1
  rw [c.state] at admits
  exact u.reserved_unheld h free so machine admits placed stored refers

/-- No candidate the first write skipped is a binding that holds the
second operand's reference. -/
theorem ExchangePrefix.unaliased {w : Witness R} {env : Env} {start : EntryStart}
    {received : start.Formed} {permits : HostPermits} {A : Place → (R.setting src).Ty → Prop}
    (c : ExchangePrefix u) (know : FormalsApart.RunsKnown R src)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (alive : AliveNumbers c.T c.v u.endWalk A) {n : Nat} {name k : String} {t : RefTarget}
    (among : t ∈ c.T.targetsOf n name) (holder : (t.root,k) ∈ c.T.holdersOf c.ref) : False := by
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨⟨_,_,place⟩,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨g,tr,_,content,typed,refer,sel⟩ := HeldReferences.through_parts place
  obtain ⟨root,_,_,types⟩ := holder_link_of_plain h.laws wf alive.plain holder
  obtain ⟨loc,placed,_⟩ := c.cv.2.2.2.1 _ root
  have refers : g.targets.isNone = false := by
    obtain ⟨_,shape,_⟩ := selected_below sel
    rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
  exact c.unreferred know h free so among root (types.symm.trans typed) refer placed
    ((c.alias_value h alive holder placed).trans content) refers

/-- Facts needed only about the prefix at hand. No clause mentions
the execution of the remaining write. -/
structure ExchangeSources (w : Witness R) (c : ExchangePrefix u) (A : Place → (R.setting src).Ty → Prop) : Prop where
  live : AliveNumbers c.T c.v u.endWalk A
  selectors : c.T.holdersOf c.ref ≠ [] → ∀ g key, contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
    key ∈ g.selectors → u.p.covers key = true →
    ∀ fn j body, w.nodeOf u.f.point = some (fn,j) → (R.bodies src)[fn]? = some body → EntryKey m.store body u.f.act key
  tracked : c.T.holdersOf c.ref = [] → TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref)
  formal : c.T.holdersOf c.ref = [] → ∀ t,
    (c.T.targetsOf c.T.nodes.length c.ref).filter (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t] →
    c.T.formal? t.root ≠ none → ∀ g tr ty,
    contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
    c.T.tyOf (c.T.canon c.ref) = some tr → (R.setting src).referent tr = some ty →
    ∀ slot ∈ g.typedPlaces ty, ∃ r held x, HeldStart c.T c.v u.endWalk t r held x ∧
    LedFrom (R.setting src) u.endWalk.store x.1 x.2 slot.1 slot.2 ∧
    ∀ key ∈ held.selectors, u.p.covers key = true →
    ∀ fn j body, w.nodeOf u.f.point = some (fn,j) → (R.bodies src)[fn]? = some body → EntryKey m.store body u.f.act key
  within : let U := c.T.perform u.c
    ∀ t, (U.targetsOf U.nodes.length c.ref).filter (RefTarget.selected c.z (evalAll (R.setting src) c.z U)) = [t] →
      t.root = c.root → t.capture ≠ .plain →
      heldWithin (R.setting src) c.T c.z t (t.capture.source (c.T.canon c.ref)) = true →
      (U.writeSource (U.locationsOf t) t.root (t.capture.source (U.canon c.ref))).locs ≠ [] →
      heldWithin (R.setting src) U c.z t (t.capture.source (U.canon c.ref)) = true

variable {w : Witness R} {A : Place → (R.setting src).Ty → Prop}

variable {env : Env} {start : EntryStart} {received : start.Formed} {permits : HostPermits}

/-- A name that a live binding holds is tracked with the binding, and any
other by the acts that read it. -/
theorem ExchangePrefix.tracks (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received) (live : AliveNumbers c.T c.v u.endWalk A)
    (unheld : c.T.holdersOf c.ref = [] → TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref)) :
    TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref) := by
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨_,valid,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  by_cases empty : c.T.holdersOf c.ref = []
  · exact unheld empty
  · exact numbers_ref h.laws wf c.cv live (HeldReferences.referenceValid_held valid empty) empty

/-- The target of the second operand before the first write, and the
places it is known to go through. -/
theorem ExchangePrefix.settled (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received)
    (tracked : TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref)) {t : RefTarget}
    (one : (c.T.targetsOf c.T.nodes.length c.ref).filter
      (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t])
    (place : throughPlace (R.setting src) c.T c.v u.endWalk.store c.ref t u.r.path = some u.q) :
    t.writable = true ∧ c.T.placesKnown c.ref = true ∧ ∃ g tr ty,
      contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g ∧
      c.T.tyOf (c.T.canon c.ref) = some tr ∧ (R.setting src).referent tr = some ty ∧
      selectedPlace (R.setting src) u.endWalk.store (contentIndex (evalAll (R.setting src) c.v c.T)) ty g
        (u.r.path.canonical c.T.canon) = some u.q ∧
      HeldReferences.Settled (R.setting src) c.T c.v u.endWalk.store A t g ty := by
  obtain ⟨wf,acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form,tail⟩ := RootTypes.formed_cons acts
  obtain ⟨g,tr,ty,content,typed,refer,sel⟩ := HeldReferences.through_parts place
  have wd := u.wd
  simp only [PlaceAt.writing,c.via,Option.some.injEq] at wd
  rw [← wd] at tail
  have known := placesKnown_before h.laws wf (acts := [u.c]) (by simp [State.actsFormed,form]) typed
    (placesKnown_act (path := u.r.path) (ref := c.ref) rfl (RootTypes.formed_cons tail).1)
  have canon := canon_of_has wf (has_of_tyOf typed)
  have writable := exchange_second_writable h.laws wf form c.via (RootTypes.formed_cons tail).1 typed one
  obtain ⟨_,only,settled⟩ := tracked_name canon (tracked.ordinary (fun t' eq => by
    rw [targetsOf_canon _ canon,one] at eq
    cases eq
    exact writable_ordinary writable)) content typed refer known
  cases (List.cons.inj (one.symm.trans only)).1
  exact ⟨writable,known,g,tr,ty,content,typed,refer,sel,settled⟩

/-- Where the first write is of a whole root and the second place is below it, the second is
that root too. The version holds the second value there, so it has a place for it. -/
theorem ExchangePrefix.whole_points (c : ExchangePrefix u) (h : DescribePremises w permits src env start received)
    (nil : c.path = []) {t : RefTarget} {g : Held} {tr ty : (R.setting src).Ty}
    (only : (c.T.targetsOf c.T.nodes.length c.ref).filter
      (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t])
    (same : t.root = c.root) (other : t.capture ≠ .plain) (ordinary : t.entriesLength = false)
    (content : contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g)
    (typed : c.T.tyOf (c.T.canon c.ref) = some tr)
    (resolves : targetAt (R.setting src) c.T c.v u.endWalk.store t g ty = true) {steps : SPath} {k : Path}
    (found : rangeAddress (R.setting src) c.T c.z
      (c.T.rangeSource c.root (t.capture.source (c.T.canon c.ref))) steps = some (u.q,k)) :
    u.y.partAt [] = true := by
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  have lands := c.write.lands
  have loc : c.z.place c.root = some c.base := by rw [c.places,c.cv.2.1,c.write.place]
  have second := Writes.rangeAddress_lands loc found
  have empty : k = [] :=
    (exchange_lands lands second u.safe (by rw [nil]; exact List.nil_prefix)).symm.trans nil
  subst empty
  have mem := (List.mem_filter.1 (show t ∈ (c.T.targetsOf c.T.nodes.length c.ref).filter
    (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) by rw [only]; exact List.mem_singleton_self t)).1
  have modeless : ∀ d, c.T.formal? c.root = some d → d.mode = none := by
    intro d is
    cases mode : d.mode with
    | none => rfl
    | some _ =>
      have run : c.T.projectionOf c.root = some d.capture := by rw [projection_of_formal is,mode]; rfl
      unfold Writes.Lands at lands
      rw [run,nil] at lands
      obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := lands
      cases bad
  have known : c.T.versionRead t.root t.path = true := by
    cases is : c.T.formal? t.root with
    | none => exact versionRead_none _ is
    | some d =>
      cases fixed : u.r.root with
      | none =>
        have reads := c.reads
        have cover := c.cv
        rw [c.state] at reads
        rw [c.read,c.state] at cover only ⊢
        exact u.second_known h reads c.via fixed c.before cover only other ordinary
      | some root =>
        obtain ⟨at_,capture⟩ := u.second_whole h c.via fixed (by rw [← c.state,← c.read]; exact mem)
        rw [← c.state,← c.read,← at_,is] at capture
        have none_ := modeless d (by rw [← same]; exact is)
        exact (other (capture.trans (by simp [none_]))).elim
  rw [← same] at found
  have address := (rangeAddress_spec found).1
  have part := exchange_empty_part found
  rw [c.memo,c.places] at address
  rw [c.memo] at part
  have ok := targetsOf_ok (wellFormed_iff.1 wf) _ _ _ mem
  obtain ⟨V,version,at_⟩ := saved_held h.laws wf c.cv (ref := c.T.canon c.ref) (fun y hy =>
    (List.mem_append.1 hy).elim (ok.path y) (ok.operands y))
    (by rw [canon_of_has wf (has_of_tyOf typed)]; exact content) resolves other ordinary known (ownedAt_some u.qy)
    address
  change ((c.T.rootVer t.root).bind (contentValue (evalAll (R.setting src) c.v c.T))).any (·.partAt []) = true at part
  rw [version] at part
  obtain rfl : V = u.y := Option.some.inj ((show V.at? [] = some V by simp [Owned.at?]).symm.trans at_)
  exact part

/-- Specialize the remaining whole-root and header obligations to the
actual target selected by the two reads. -/
theorem ExchangePrefix.rangeFacts (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received) (srcs : ExchangeSources w c A)
    {t : RefTarget}
    (only : (c.T.targetsOf c.T.nodes.length c.ref).filter
      (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t])
    (place : throughPlace (R.setting src) c.T c.v u.endWalk.store c.ref t u.r.path = some u.q)
    (same : t.root = c.root) :
    ExchangeRangeFacts c.T (c.T.perform u.c) c.z c.root c.ref c.path u.y t u.r.path u.q := by
  intro ne inside k addr
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨writable,_,_,_,_,content,typed,_,_,settled⟩ :=
    c.settled h (c.tracks h srcs.live srcs.tracked) only place
  refine ⟨fun nil => c.whole_points h nil only same ne (writable_ordinary writable) content typed settled.at_ addr,?_⟩
  have carry : Carried c.T (c.T.perform u.c) c.v c.z :=
    ⟨wf,c.write.wf.wellFormed,c.write.rooted.adds,c.write.rooted.known,fun _ _ => by rw [c.write.rooted.canon],
      fun _ _ => by rw [c.memo],c.took,c.places⟩
  exact srcs.within t ((filter_carried carry (known_of_content content) (has_of_tyOf typed)).trans only)
    same ne inside

/-- Version resolution depends on the captured operand and the actual
first edit, including when that edit ended the reference. -/
theorem ExchangePrefix.version (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received) (srcs : ExchangeSources w c A)
    {t : RefTarget}
    (only : (c.T.targetsOf c.T.nodes.length c.ref).filter
      (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t])
    (place : throughPlace (R.setting src) c.T c.v u.endWalk.store c.ref t u.r.path = some u.q) :
    ExchangeVersion (c.T.perform u.c) c.z c.b.store c.ref t u.r.path u.q := by
  obtain ⟨wf,acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form,_⟩ := RootTypes.formed_cons acts
  have dest := (c.named c.v c.before c.cv).1
  have priorMem := (List.mem_filter.1 (show t ∈ (c.T.targetsOf c.T.nodes.length c.ref).filter
    (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) by rw [only]; simp)).1
  by_cases same : t.root = c.root
  · obtain ⟨_,_,_,_,_,content,typed,refer,sel,settled⟩ :=
      c.settled h (c.tracks h srcs.live srcs.tracked) only place
    obtain ⟨_,led⟩ := exchange_first_reached h.laws wf srcs.live u.wc form c.taken c.before c.cv dest
    exact exchange_same_version h.laws wf c.cv c.write c.memo c.places c.took srcs.live.aligned led
      c.put u.safe same priorMem place content typed refer sel (ownedAt_some u.qy) settled
      (c.rangeFacts h srcs only place same)
  exact exchange_other_version_at (b := c.b) wf c.write c.memo c.places c.took c.put u.safe same priorMem place

theorem ExchangePrefix.address (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received) (srcs : ExchangeSources w c A)
    {t : RefTarget} {g : Held} {tr ty : (R.setting src).Ty}
    (one : ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
      (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) = [t])
    (value : contentIn (evalAll (R.setting src) c.z (c.T.perform u.c)) ((c.T.perform u.c).canon c.ref) = some g)
    (type : (c.T.perform u.c).tyOf ((c.T.perform u.c).canon c.ref) = some tr)
    (refer : (R.setting src).referent tr = some ty)
    (sel : selectedPlace (R.setting src) c.b.store (contentIndex (evalAll (R.setting src) c.z (c.T.perform u.c)))
      ty g (u.r.path.canonical (c.T.perform u.c).canon) = some u.q)
    (valid : referenceValid (c.T.perform u.c) c.b c.z c.ref = true)
    (resolves : TemporaryResolves (R.setting src) (c.T.perform u.c) c.z c.b c.ref) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  refine ⟨fun _ bad => (nomatch bad), fun ref eq => ?_⟩
  obtain rfl : c.ref = ref := Option.some.inj (c.via.symm.trans eq)
  refine ⟨⟨t,one,?_⟩,valid,resolves⟩
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  have second := (c.named c.v c.before c.cv).2
  obtain ⟨⟨tg,only,place⟩,_⟩ := second.2 c.ref c.via
  obtain ⟨_,_,_,content,typed,_⟩ := HeldReferences.through_parts place
  have carry : Carried c.T (c.T.perform u.c) c.v c.z :=
    ⟨wf,c.write.wf.wellFormed,c.write.rooted.adds,c.write.rooted.known,fun _ _ => by rw [c.write.rooted.canon],
      fun _ _ => by rw [c.memo],c.took,c.places⟩
  have agree := (filter_carried carry (known_of_content content) (has_of_tyOf typed)).trans only
  cases (List.cons.inj (one.symm.trans agree)).1
  obtain ⟨_,chosen⟩ := List.mem_filter.1 (show t ∈
      ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
        (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) by rw [one]; simp)
  have tyEq : ((c.T.perform u.c).tyOf ((c.T.perform u.c).canon c.ref)).bind (R.setting src).referent =
      some ty := by rw [type]; exact refer
  exact (exchange_selected (path := u.r.path) chosen value tyEq sel).2 (c.version h srcs only place)

/-- The elements of the run the second operand goes through are slots of
one place, whether or not a binding holds the run. -/
theorem ExchangePrefix.slots (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some (.range run es ks)) :
    ExchangeSlots run.toPlace es := by
  have reads := c.reads
  have cover := c.cv
  rw [c.state] at reads
  rw [c.read,c.state] at cover content
  exact u.second_slots h free so reads c.via c.before cover content

/-- A holder persists as a version even if the first write ends its
validity. Only a reference already unheld can need a formal start. -/
theorem ExchangePrefix.origins (c : ExchangePrefix u) (know : FormalsApart.RunsKnown R src)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (srcs : ExchangeSources w c A) :
    ExchangeOrigins c.T (c.T.perform u.c) c.v c.z u.endWalk c.b c.ref := by
  intro emptyAfter
  obtain ⟨wf,_⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨dest,second⟩ := c.named c.v c.before c.cv
  obtain ⟨⟨_,_,place⟩,valid,_⟩ := second.2 c.ref c.via
  obtain ⟨g,tr,ty,content,typed,refer,sel⟩ := HeldReferences.through_parts place
  have empty : c.T.holdersOf c.ref = [] := by
    refine Classical.byContradiction fun held => ?_
    obtain ⟨⟨holder,k⟩,mem,_,loc,_,same⟩ :=
      heldReferenceValid_source (referenceValid_held valid held) held
    have stored := (sameHeld_eq same).trans content
    have refers : g.targets.isNone = false := by
      obtain ⟨_,shape,_⟩ := selected_below sel
      rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
    have stable := exchange_other_version (S := c.T) (r := holder) u.wc (fun _ at_ =>
      exchange_direct_misses c.cv (c.holder_ordinary h srcs.live mem) (dest.1 holder at_).1
        u.px loc stored refers) (fun _ _ t among eq =>
          c.unaliased know h free so srcs.live (k := k) among (by rw [← eq]; exact mem))
    have later := (exchange_holder_version wf (exchange_roots_once know h.accepts c.edge)
      c.write c.memo mem typed content stable).1
    rw [emptyAfter] at later
    cases later
  refine ⟨empty,?_⟩
  intro t g' tr' ty' one val ht he own x mem
  cases Option.some.inj (content.symm.trans val)
  cases Option.some.inj (typed.symm.trans ht)
  cases Option.some.inj (refer.symm.trans he)
  have slots : ∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es := by
    rintro run es ks rfl
    exact c.slots h free so content
  have off : u.p.covers x.1 = true → u.p = x.1 := by
    have held := places_held mem
    obtain ⟨e,shape,above⟩ := selected_below sel
    rcases shape with ⟨ks,rfl⟩ | ⟨run,es,ks,rfl,_⟩
    · rw [List.mem_singleton.1 (show x.1 ∈ [e] from held)]
      exact spared_above u.safe above
    exact (slots run es ks rfl).selected sel u.safe _ held
  obtain ⟨r,held,first,atStart,way,keys⟩ := srcs.formal empty t one own g tr ty content typed refer x mem
  have misses : ∀ name, u.l.through = some name → ∀ t ∈ c.T.targetsOf c.T.nodes.length name, r ≠ t.root := by
    rintro name _ t' among rfl
    obtain ⟨_,refers',_,placed,stored⟩ := atStart.stored c.cv srcs.live
    obtain ⟨_,_,_,_,root,_,_,_,type,_⟩ := atStart
    obtain ⟨_,typed',refer'⟩ := Option.bind_eq_some_iff.1 type
    exact c.unreferred know h free so among root typed' refer' placed stored refers'
  have kept := exchange_start_kept wf (exchange_roots_once know h.accepts c.edge) srcs.live u.wc c.taken c.before c.cv
    dest (c.sy c.v c.before c.cv).1 u.px c.write c.memo c.places c.took atStart way
    ((u.stored_slots h free so).emptied (u.words h).emptied) misses off fun key inside => by
      cases hit : u.p.covers key with
      | false => rfl
      | true => exact hit.symm.trans (u.entry_missed h free so (keys key inside hit))
  exact ⟨first,kept,way⟩

/-- Rebuild each path of the temporary. No selector condition on a
stored alias is needed when the temporary has never been bound. -/
theorem ExchangePrefix.temporary (c : ExchangePrefix u) (know : FormalsApart.RunsKnown R src)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (srcs : ExchangeSources w c A)
    (empty : c.T.holdersOf c.ref = []) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  obtain ⟨wf,acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form,_⟩ := RootTypes.formed_cons acts
  obtain ⟨dest,second⟩ := c.named c.v c.before c.cv
  obtain ⟨⟨t,one,place⟩,valid,resolves⟩ := second.2 c.ref c.via
  obtain ⟨writable,known,g,tr,ty,content,typed,refer,sel,settled⟩ :=
    c.settled h (c.tracks h srcs.live srcs.tracked) one place
  have temp : c.T.temporaryReference (c.T.canon c.ref) = true := by
    have reads := c.reads
    rw [c.state] at reads
    have none_ := empty
    rw [c.read,c.state] at none_ ⊢
    exact u.second_temporary h reads ⟨c.v,c.before⟩ c.via none_
  have refers : g.targets.isNone = false := by
    obtain ⟨_,shape,_⟩ := selected_below sel
    rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
  obtain ⟨_,ok⟩ := exchange_temporary_write (b := c.b) wf u.wc (c.sy c.v c.before c.cv).1 content refers temp
    c.write c.memo
  have slots : ∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es := by
    rintro run es ks rfl
    exact c.slots h free so content
  obtain ⟨tp,led⟩ := exchange_first_reached h.laws wf srcs.live u.wc form c.taken c.before c.cv dest
  have spare := exchange_slots_spare settled sel u.safe slots (.owned u.y)
  obtain ⟨chosen,value,type,target,selected⟩ := exchange_moved_target h.laws wf c.write c.memo c.places
    c.took srcs.live.aligned led c.put u.safe one content typed settled sel spare
  apply c.address h srcs chosen value type refer selected ok
  intro emptyAfter g' tr' ty' val ht he
  cases Option.some.inj (value.symm.trans val)
  cases Option.some.inj (type.symm.trans ht)
  cases Option.some.inj (refer.symm.trans he)
  obtain ⟨t',picked,_,kept,paths⟩ := resolves empty g tr ty content typed refer
  cases (List.cons.inj (one.symm.trans picked)).1
  refine ⟨t,chosen,target.at_,?_,?_⟩
  · unfold InputsKept
    rw [c.write.rooted.adds.joins]
    exact kept
  by_cases own : c.T.formal? t.root = none
  · exact exchange_temporary_root h.laws wf c.write c.cv srcs.live c.put c.same u.safe empty resolves
      valid known content typed refer one sel own writable slots
  intro x mem
  obtain ⟨here,_⟩ := paths x mem
  have off := spare.held _ rfl x.1 (places_held mem)
  obtain ⟨_,got⟩ := Option.isSome_iff_exists.1 here
  obtain ⟨_,now⟩ := exchange_occupied (a := u.endWalk) (b := c.b) c.put (ownedAt_get got) off
  obtain ⟨first,kept,d,eq,leads⟩ :=
    (c.origins know h free so srcs emptyAfter).2 t g tr ty one content typed refer own x mem
  refine ⟨by rw [now]; rfl,first,kept,d,eq,ReferencesSelect.leads_put c.put ?_ leads⟩
  rw [← eq]
  exact off


theorem ExchangePrefix.target (c : ExchangePrefix u)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (srcs : ExchangeSources w c A) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  by_cases empty : c.T.holdersOf c.ref = []
  · exact c.temporary (FormalsApart.runsKnown covered formed h.static) h free so srcs empty
  rcases exchange_site_held covered formed h free so u c.S c.state c.T c.read c.reads c.sy c.named c.taken
      c.before c.cv c.memo c.places c.took c.cz c.write c.via empty srcs.live with
    done_ | ⟨g,key,value,mem,hit,fn,j,body,node,lookup,local_⟩ |
    ⟨name,t,k,_,_,among,_,holder,_⟩ |
    ⟨t,g,tr,el,one,_,_,value,type,refer,_,sel,valid,resolves⟩
  · exact done_
  · exact (local_ (srcs.selectors empty g key value mem hit fn j body node lookup)).elim
  · exact (c.unaliased (FormalsApart.runsKnown covered formed h.static) h free so srcs.live among holder).elim
  exact c.address h srcs one value type refer sel valid resolves

/-- Request the lower facts only on a described execution, for the
exchange and intermediate valuation actually under consideration. -/
def ExchangeSourceFacts : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays →
    ReferencesSelect → ReferentsTyped → ReferentsKnown → ReferentsLedAlike →
    EveryDescribed KeepsRootKeys → WrittenPlacesLed →
    ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
      (start : EntryStart) (received : start.Formed),
      DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ m prior, DescribedSoFar (R := R) src env start received m prior →
      ∀ {u : ExchangeSite R src m prior} (c : ExchangePrefix u), ∃ A, ExchangeSources w c A

/-- Use only the source witnesses of the actual intermediate prefix. -/
theorem exchange_second_at (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (sources : ∀ {site : ExchangeSite R src m prior} (c : ExchangePrefix site), ∃ A, ExchangeSources w c A) :
    SecondTargetAt R src env start m prior := by
  intro u S T mid out put reads sx sy named b after taken store same next z hz cz v hv cv memo places took
    root old ty base path write indirect
  obtain ⟨ref,via⟩ := Option.ne_none_iff_exists'.1 indirect
  let c : ExchangePrefix u :=
    ⟨S,rfl,T,rfl,out,reads,sx,sy,named,b,after,taken,by rw [store]; exact put,same,next,z,hz,cz,v,hv,cv,
      memo,places,took,root,old,ty,base,path,write,ref,via⟩
  obtain ⟨A,srcs⟩ := sources c
  exact c.target covered formed h free so srcs

theorem exchange_second_of_sources (sources : ExchangeSourceFacts) : ExchangeSecondTarget := by
  intro covered formed typed ways select refs known led keys written R w permits src env start received h free m prior so
  exact exchange_second_at covered formed h free so
    (sources covered formed typed ways select refs known led keys written R w permits src env start received h free m prior so)

end Kernel.DescribeProof
