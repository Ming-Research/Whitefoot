module

public import Whitefoot.DescribeProof.Expressions.ExchangeThrough
public import Whitefoot.DescribeProof.Expressions.ExchangeRange
public import Whitefoot.DescribeProof.Expressions.ExchangeSiteHeld
public import Whitefoot.DescribeProof.Expressions.ExchangeTemporaryRoot
public import Whitefoot.DescribeProof.Expressions.ExchangeUnaliased
public import Whitefoot.DescribeProof.Expressions.ExchangeUnheld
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
  obtain ⟨wf,acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form,tail⟩ := RootTypes.formed_cons acts
  obtain ⟨⟨_,_,place⟩,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨g,tr,_,content,typed,refer,_⟩ := HeldReferences.through_parts place
  have wd := u.wd
  simp only [PlaceAt.writing,c.via,Option.some.injEq] at wd
  rw [← wd] at tail
  have known := placesKnown_before h.laws wf (acts := [u.c]) (by simp [State.actsFormed,form]) typed
    (placesKnown_act (path := u.r.path) (ref := c.ref) rfl (RootTypes.formed_cons tail).1)
  obtain ⟨root,_,link,types⟩ := holder_link_of_plain h.laws wf alive.plain mem
  have own : c.T.formal? r = none := by
    cases eq : c.T.formal? r with
    | none => rfl
    | some d =>
      have no := alive.clean r ver tr root (.inl (by rw [eq]; rfl))
        (types.symm.trans typed) (by rw [refer]; rfl)
      unfold State.placesKnown at link known
      rw [known_canon c.T _ (canon_of_has wf (has_of_tyOf typed)),known] at link
      exact nomatch link.trans no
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

/-- No target of a reference is a binding that holds the second operand's
reference, so no candidate the first write skipped is one. -/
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
  have once := exchange_roots_once know h.accepts c.edge
  have machine := (edge_unreferred h.accepts h.reads h.laws c.edge).target among
    (RootTypes.rootTyOf_some (once.listed_ver root) (types.symm.trans typed)) refer
  obtain ⟨loc,placed,_⟩ := c.cv.2.2.2.1 _ root
  have refers : g.targets.isNone = false := by
    obtain ⟨_,shape,_⟩ := selected_below sel
    rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
  have reads := c.reads
  have cover := c.cv
  rw [c.read] at cover
  have admits := (acts_back (acts := [u.i,u.j]) reads ⟨c.v,c.before,cover⟩).1
  rw [c.state] at admits
  exact u.reserved_unheld h free so machine admits placed ((c.alias_value h alive holder placed).trans content) refers

/-- Facts needed only about the prefix at hand. No clause mentions
the execution of the remaining write. -/
structure ExchangeSources (w : Witness R) (c : ExchangePrefix u) (A : Place → (R.setting src).Ty → Prop) : Prop where
  live : AliveNumbers c.T c.v u.endWalk A
  selectors : c.T.holdersOf c.ref ≠ [] → ∀ g key, contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
    key ∈ g.selectors → u.p.covers key = true →
    ∀ fn j body, w.nodeOf u.f.point = some (fn,j) → (R.bodies src)[fn]? = some body → EntryKey m.store body u.f.act key
  tracked : c.T.holdersOf c.ref = [] → TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref)
  slots : c.T.holdersOf c.ref = [] → ∀ run es ks,
    contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some (.range run es ks) →
    ExchangeSlots run.toPlace es
  formal : c.T.holdersOf c.ref = [] → ∀ t,
    (c.T.targetsOf c.T.nodes.length c.ref).filter (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t] →
    c.T.formal? t.root ≠ none → ∀ g tr ty,
    contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
    c.T.tyOf (c.T.canon c.ref) = some tr → (R.setting src).referent tr = some ty →
    ∀ slot ∈ g.typedPlaces ty, ∀ x ∈ rootSpots (R.setting src) c.T c.v u.endWalk t.root,
    LedFrom (R.setting src) u.endWalk.store x.1 x.2 slot.1 slot.2 →
    ∃ y ∈ rootSpots (R.setting src) (c.T.perform u.c) c.z c.b t.root,
      LedFrom (R.setting src) c.b.store y.1 y.2 x.1 x.2
  alike : let U := c.T.perform u.c
    ∀ t, (U.targetsOf U.nodes.length c.ref).filter (RefTarget.selected c.z (evalAll (R.setting src) c.z U)) = [t] →
      t.root = c.root → t.path ++ u.r.path ≠ [] → PlainAlike (R.setting src) U c.z c.b t u.r.path
  range : let U := c.T.perform u.c
    ∀ t, (U.targetsOf U.nodes.length c.ref).filter (RefTarget.selected c.z (evalAll (R.setting src) c.z U)) = [t] →
      t.root = c.root → t.capture ≠ .plain →
      let σ := R.setting src
      let name := t.capture.source (c.T.canon c.ref)
      let steps := t.capture.below ++ u.r.path.canonical c.T.canon
      let source := t.capture.source (U.canon c.ref)
      ∀ k, rangeAddress σ c.T c.z (c.T.rangeSource c.root name) steps = some (u.q,k) →
        heldWithin σ c.T c.z t name = true →
        (∀ V, contentValue (evalAll σ c.z c.T) c.old = some V →
          ExchangeChildTypes σ V c.path k (contentIndex (evalAll σ c.z c.T)) steps (c.T.tyOf name)
            (c.T.rangeSource c.root name) (c.z.place c.root)
            ((c.T.projectionOf c.root).bind (contentIn (evalAll σ c.z c.T)))
            (contentIn (evalAll σ c.z c.T) name)) ∧
        (c.path = [] → u.y.partAt [] = true) ∧
        ((U.writeSource (U.locationsOf t) t.root source).locs ≠ [] → heldWithin σ U c.z t source = true)

variable {w : Witness R} {A : Place → (R.setting src).Ty → Prop}

theorem ExchangePrefix.address (c : ExchangePrefix u) (laws : StateLaws (R.setting src))
    (wf : c.T.WellFormed = true) (srcs : ExchangeSources w c A)
    {t : RefTarget} {g : Held} {tr ty : (R.setting src).Ty}
    (one : ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
      (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) = [t])
    (value : contentIn (evalAll (R.setting src) c.z (c.T.perform u.c)) ((c.T.perform u.c).canon c.ref) = some g)
    (type : (c.T.perform u.c).tyOf ((c.T.perform u.c).canon c.ref) = some tr)
    (refer : (R.setting src).referent tr = some ty)
    (at_ : targetAt (R.setting src) (c.T.perform u.c) c.z c.b.store t g ty = true)
    (sel : selectedPlace (R.setting src) c.b.store (contentIndex (evalAll (R.setting src) c.z (c.T.perform u.c)))
      ty g (u.r.path.canonical (c.T.perform u.c).canon) = some u.q)
    (valid : referenceValid (c.T.perform u.c) c.b c.z c.ref = true)
    (resolves : TemporaryResolves (R.setting src) (c.T.perform u.c) c.z c.b c.ref) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  refine ⟨fun _ bad => (nomatch bad), fun ref eq => ?_⟩
  obtain rfl : c.ref = ref := Option.some.inj (c.via.symm.trans eq)
  refine ⟨⟨t,one,?_⟩,valid,resolves⟩
  obtain ⟨⟨tg,only,place⟩,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨_,_,_,content,typed,_⟩ := HeldReferences.through_parts place
  have carry : Carried c.T (c.T.perform u.c) c.v c.z :=
    ⟨wf,c.write.wf.wellFormed,c.write.rooted.adds,c.write.rooted.known,fun _ _ => by rw [c.write.rooted.canon],
      fun _ _ => by rw [c.memo],c.took,c.places⟩
  have agree := (filter_carried carry (known_of_content content) (has_of_tyOf typed)).trans only
  cases (List.cons.inj (one.symm.trans agree)).1
  obtain ⟨mem,chosen⟩ := List.mem_filter.1 (show t ∈
      ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
        (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) by rw [one]; simp)
  have tyEq : ((c.T.perform u.c).tyOf ((c.T.perform u.c).canon c.ref)).bind (R.setting src).referent =
      some ty := by rw [type]; exact refer
  by_cases same : t.root = c.root
  · obtain ⟨_,got⟩ := exchange_occupied (a := u.endWalk) (b := c.b) c.put u.qy u.safe
    rcases Writes.throughPlace_at place with ⟨plain,was⟩ | ⟨other,_⟩
    · by_cases short : t.path ++ u.r.path = []
      · obtain ⟨empty,nil⟩ := List.append_eq_nil_iff.1 short
        refine through_ways chosen value tyEq sel ?_ (by rw [plain]; rfl)
        rw [plain,ite_eq_left rfl,empty,nil]
        rw [empty,nil] at was
        exact exchange_path_whole laws wf c.cv c.places c.write was
      exact through_plain laws c.write.wf.wellFormed c.cz (targetsOf_ok c.write.wf _ _ _ mem)
        (by simpa using plain) chosen value tyEq at_ sel got (srcs.alike t one same short)
    · have ne : t.capture ≠ .plain := by simpa using other
      have holds : c.z.holds = c.v.holds := by funext x; unfold SValuation.holds; rw [c.took]
      have old := (Writes.throughPlace_val c.places holds c.memo u.endWalk.store c.ref t u.r.path).trans place
      obtain ⟨_,_,_,_,ht,_,picked⟩ := HeldReferences.through_parts old
      rcases Writes.throughPlace_at old with ⟨bad,_⟩ | ⟨_,inside,k,addr⟩
      · exact (ne (by simpa using bad)).elim
      have priorMem := (List.mem_filter.1 (show t ∈ (c.T.targetsOf c.T.nodes.length c.ref).filter
        (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) by rw [only]; simp)).1
      have ok := targetsOf_ok (wellFormed_iff.1 wf) _ _ _ priorMem
      have has_ : c.T.has (t.capture.source (c.T.canon c.ref)) = true := by
        cases capture : t.capture with
        | element parent below =>
          exact ok.operands parent (List.mem_append_left _ (List.mem_append_left _ (by
            rw [capture]
            exact List.mem_append_right _ List.mem_cons_self)))
        | _ => exact has_of_tyOf ht
      have indices : ∀ x ∈ SPath.subscripts (t.capture.below ++ u.r.path.canonical c.T.canon),
          c.T.has x = true := by
        intro x hx
        rw [subscripts_append] at hx
        rcases List.mem_append.1 hx with hx | hx
        · cases capture : t.capture with
          | element parent below =>
            rw [capture] at hx
            exact ok.operands x (List.mem_append_left _ (List.mem_append_left _ (by
              rw [capture]
              exact List.mem_append_left _ hx)))
          | _ => rw [capture] at hx; cases hx
        exact (known_subscripts (selectedPlace_indexed picked)).2 x hx
      rw [same] at addr
      obtain ⟨types,whole,listed⟩ := srcs.range t one same ne k addr inside
      refine FormsProof.through_led ne chosen value tyEq sel ?_ ?_
      · rw [same,c.write.rooted.canon,exchange_range_same laws wf c.write
          (by rw [c.places,c.cv.2.1,c.write.place]) u.safe has_ indices addr types whole]
        rfl
      let U := c.T.perform u.c
      by_cases empty : (U.writeSource (U.locationsOf t) t.root (t.capture.source (U.canon c.ref))).locs = []
      · obtain ⟨new,now⟩ := Option.isSome_iff_exists.1 (c.write.keeps t.root (by rw [same,c.write.rootVer]; rfl))
        unfold heldWithin
        simp only [heldWithin_ordinary inside,now,Option.any_some,RangeSource.within,Bool.not_false]
        exact Bool.and_eq_true_iff.2 ⟨rfl,Bool.or_eq_true_iff.2 (.inl (by unfold U at empty; rw [empty]; rfl))⟩
      exact listed empty
  have was := (List.mem_filter.1 (show t ∈ (c.T.targetsOf c.T.nodes.length c.ref).filter
    (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) by rw [only]; simp)).1
  exact exchange_other_address (b := c.b) wf c.write c.memo c.places c.took same was place chosen value tyEq sel


variable {env : Env} {start : EntryStart} {received : start.Formed} {permits : HostPermits}

/-- Rebuild each path of the temporary. No selector condition on a
stored alias is needed when the temporary has never been bound. -/
theorem ExchangePrefix.temporary (c : ExchangePrefix u)
    (h : DescribePremises w permits src env start received) (srcs : ExchangeSources w c A)
    (empty : c.T.holdersOf c.ref = []) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  obtain ⟨wf,acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form,tail⟩ := RootTypes.formed_cons acts
  obtain ⟨dest,second⟩ := c.named c.v c.before c.cv
  obtain ⟨⟨t,one,place⟩,valid,resolves⟩ := second.2 c.ref c.via
  obtain ⟨g,tr,ty,content,typed,refer,sel⟩ := HeldReferences.through_parts place
  have wd := u.wd
  simp only [PlaceAt.writing,c.via,Option.some.injEq] at wd
  rw [← wd] at tail
  have known := placesKnown_before h.laws wf (acts := [u.c]) (by simp [State.actsFormed,form]) typed
    (placesKnown_act (path := u.r.path) (ref := c.ref) rfl (RootTypes.formed_cons tail).1)
  have canon := canon_of_has wf (has_of_tyOf typed)
  have unmarked := exchange_unmarked h.laws wf form c.via (RootTypes.formed_cons tail).1 typed one
  obtain ⟨tg,only,settled⟩ := tracked_name canon ((srcs.tracked empty).ordinary (fun t' eq => by
    rw [targetsOf_canon _ canon,one] at eq
    cases eq
    exact unmarked)) content typed refer known
  cases (List.cons.inj (one.symm.trans only)).1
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
    exact srcs.slots empty run es ks content
  obtain ⟨tp,led⟩ := exchange_first_reached h.laws wf srcs.live u.wc form c.taken c.before c.cv dest
  have spare := exchange_spares settled sel u.safe (fun run es ks eq _ _ => by
    subst g
    exact (slots run es ks rfl).selected sel u.safe) (.owned u.y)
  obtain ⟨chosen,value,type,target,selected⟩ := exchange_moved_target h.laws wf c.write c.memo c.places
    c.took srcs.live.aligned led c.put u.safe one content typed settled sel spare
  apply c.address h.laws wf srcs chosen value type refer target.at_ selected ok
  intro _ g' tr' ty' val ht he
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
      valid known content typed refer one sel own unmarked slots
  intro x mem
  obtain ⟨here,start',atStart,way,eq,leads⟩ := paths x mem
  have off : u.p.covers x.1 = true → u.p = x.1 := by
    have held := places_held mem
    obtain ⟨e,shape,above⟩ := selected_below sel
    rcases shape with ⟨ks,rfl⟩ | ⟨run,es,ks,rfl,_⟩
    · rw [List.mem_singleton.1 (show x.1 ∈ [e] from held)]
      exact spared_above u.safe above
    exact (slots run es ks rfl).selected sel u.safe _ held
  obtain ⟨_,got⟩ := Option.isSome_iff_exists.1 here
  obtain ⟨_,now⟩ := exchange_occupied (a := u.endWalk) (b := c.b) c.put (ownedAt_get got) off
  obtain ⟨y,atEnd,link⟩ := srcs.formal empty t one own g tr ty content typed refer x mem start' atStart ⟨way,eq,leads⟩
  refine ⟨by rw [now]; rfl,y,atEnd,ledFrom_trans link ⟨way,eq,ReferencesSelect.leads_put c.put ?_ leads⟩⟩
  rw [← eq]
  exact off


theorem ExchangePrefix.target (c : ExchangePrefix u)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (srcs : ExchangeSources w c A) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  by_cases empty : c.T.holdersOf c.ref = []
  · exact c.temporary h srcs empty
  rcases exchange_site_held covered formed h free so u c.S c.state c.T c.read c.reads c.sy c.named c.taken
      c.before c.cv c.memo c.places c.took c.cz c.write c.via empty srcs.live with
    done_ | ⟨g,key,value,mem,hit,fn,j,body,node,lookup,local_⟩ |
    ⟨name,t,k,_,_,among,_,holder,_⟩ |
    ⟨t,g,tr,el,one,_,_,value,type,refer,at_,sel,valid,resolves⟩
  · exact done_
  · exact (local_ (srcs.selectors empty g key value mem hit fn j body node lookup)).elim
  · exact (c.unaliased (FormalsApart.runsKnown covered formed h.static) h free so srcs.live among holder).elim
  exact c.address h.laws (c.edge.formed h.accepts h.reads h.laws).1 srcs one value type refer at_ sel valid resolves

/-- Request the lower facts only on a described execution, for the
exchange and intermediate valuation actually under consideration. -/
def ExchangeSourceFacts : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays →
    ReferencesSelect → ReferentsTyped → ReferentsKnown → ReferentsLedAlike →
    EveryDescribed KeepsRootKeys → WrittenPlacesLed →
    ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
      (start : EntryStart) (received : start.Formed),
      DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ m prior, DescribedSoFar (R := R) src env start received m prior →
      ∀ {u : ExchangeSite R src m prior} (c : ExchangePrefix u), ∃ A, ExchangeSources w c A

theorem exchange_second_of_sources (sources : ExchangeSourceFacts) : ExchangeSecondTarget := by
  intro covered formed typed ways select refs known led keys written R w permits src env start received h free
    m prior so u S T mid out put reads sx sy named b after taken store same next z hz cz v hv cv memo places took
    root old ty base path write indirect
  obtain ⟨ref,via⟩ := Option.ne_none_iff_exists'.1 indirect
  let c : ExchangePrefix u :=
    ⟨S,rfl,T,rfl,out,reads,sx,sy,named,b,after,taken,by rw [store]; exact put,same,next,z,hz,cz,v,hv,cv,
      memo,places,took,root,old,ty,base,path,write,ref,via⟩
  obtain ⟨A,srcs⟩ := sources covered formed typed ways select refs known led keys written
    R w permits src env start received h free m prior so c
  exact c.target covered formed h free so srcs

end Kernel.DescribeProof
