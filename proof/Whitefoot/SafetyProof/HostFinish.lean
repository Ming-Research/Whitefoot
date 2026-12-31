module

public import Whitefoot.SafetyProof.HostTable
public import Whitefoot.DescribeProof.Expressions.OperationShape
public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.SafetyProof.HostStorage
public import Whitefoot.SafetyProof.HostSelection

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}
  {fn : HostFn} {args : List Owned} {dest : Place} {ps : List Place} {q : SourcePt}

abbrev HostCut (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (fn : HostFn) (args : List Owned) (dest : Place) (ps : List Place) (q : SourcePt) :=
  FirstCut w src start received env m b y k (.finish (.host fn args false dest ps q))

variable (c : HostCut w src start received env m b y k fn args dest ps q)

abbrev HostCut.capture :=
  CapturedHost R src c.f fn args dest ps q ⟨c.child.reach,b.store,c.t,c.events⟩

open DescribeProof

/-- The grammar gives a single right side even when several different
productions can supply the expression of a let. -/
def SingleLet (source : Source) : Prop :=
  ∀ name fn pos pi, source.fn? name = some fn → posInfo fn pos = some pi →
    pi.stmt.prod = "let_stmt" → (RootTypes.among RootTypes.letParts pi.stmt.kids).length ≤ 1

open RootTypes in
theorem SingleLet.ofReading {source : Source} {σ : StateSetting} {prm : RowParams}
    {sp : SourceStateParams σ} {bound} (reads : StateReading source prm sp bound) :
    SingleLet source := by
  intro name fn pos pi found atPos kind
  obtain ⟨s,here,rfl⟩ := Option.map_eq_some_iff.mp atPos
  change s.stmt.prod = "let_stmt" at kind
  have derived := (stmt_derived reads (List.mem_of_find?_eq_some found) here).self
  obtain ⟨ks,eq⟩ := node_of kind (by decide)
  change (among letParts s.stmt.kids).length ≤ 1
  rw [eq] at derived ⊢
  exact few_kids (by decide) let_parts derived

open RootTypes ReadProgram in
theorem SingleLet.ofParallel {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : readParallel given src = .ok r) (same : R.code src = r.code) :
    SingleLet (R.source src) := by
  change SingleLet (R.code src).base.source
  rw [same,(parallelSource read).2.2.1]
  intro name fn pos pi found atPos kind
  obtain ⟨d,hd,_,rfl⟩ := source_functions (g := given) (src := src) fn (List.mem_of_find?_eq_some found)
  have readable := source_readable d hd
  have tree : Each RootTypes.Derived d := by
    refine shapes_derived readable.shapes (fun t ht => readable.tokens t ?_) d List.mem_cons_self
    rwa [show Tree.tokensList [d] = d.tokens ++ [] from rfl, List.append_nil] at ht
  have body : ∀ s ∈ (readFn d).body, Each RootTypes.Derived s := by
    intro s hs
    have hs := (List.mem_filter.1 hs).1
    cases e : bracedBlocks d.kids with
    | nil => rw [e] at hs; cases hs
    | cons b l =>
      rw [e] at hs
      exact tree.kid (DeliveryProof.mem_bracedBlocks (by rw [e]; exact List.mem_cons_self) hs)
  obtain ⟨s,here,rfl⟩ := Option.map_eq_some_iff.mp atPos
  have derived := (down_stmt (each_down RootTypes.Derived) (down_stmtAt (each_down RootTypes.Derived) body here)).self
  change s.stmt.prod = "let_stmt" at kind
  obtain ⟨ks,eq⟩ := node_of kind (by decide)
  change (among letParts s.stmt.kids).length ≤ 1
  rw [eq] at derived ⊢
  exact few_kids (by decide) let_parts derived

theorem HostCut.phase (formed : SitesFormed (R.code src)) : c.f.point.phase = 0 := by
  have lookup := (congrArg (fun m => Machine.strand? m y) c.post).trans c.lookup
  have batch : SourceBatch (R.started src start received) (c.ms c.j) (c.ms (c.j+1))
      c.st c.g c.es c.cs c.q := by rw [c.post]; exact c.batch
  obtain ⟨site,here,_⟩ := sourceLaunchRow c.launch
  obtain ⟨_,_,_,_,_,run | ⟨loop,_⟩⟩ := indexedEntry c.launch batch lookup c.frames here
  · obtain ⟨pos,_,_,_,made⟩ := run
    unfold siteMember at made
    repeat' split at made
    all_goals try contradiction
    all_goals rw [← (Prod.mk.inj (Except.ok.inj made)).1]
    all_goals simp [MemberAt.next,runMember,SourceSite.entry]
  · have path : RowPrefix c.child.reach c.initial (c.ms (c.j+1)).store
        (.finish (.host fn args false dest ps q)) c.t c.events := by rw [c.post]; exact c.path
    obtain ⟨_,_,_,⟨_,_,_,_,_,phase⟩ | ⟨bad,_⟩⟩ :=
      formedIterationCut c.launch batch lookup c.frames here loop formed path
    · exact phase
    · cases bad

/-- A staged return uses its indexed expression. A member's first row
cannot return from the enclosing function, so this is separate from
the single-expression case of a captured member call. -/
theorem HostSite.ofStage {prm : RowParams} {source : Source} {pt : SourcePt}
    {caller pi es i second e target trees}
    (found : source.fn? pt.fn = some caller) (position : posInfo caller pt.pos = some pi)
    (stage : listStage? prm source pt.fn pi.stmt pt.sourcePhase = some (es,i,second))
    (atIndex : es[i]? = some e)
    (inst : instanceOf? prm source pt.fn none e = some (target,trees)) :
    ∃ offset, HostSite prm source pt offset target := by
  obtain ⟨ck,_,kids,_,_,atCall⟩ := instance_shape inst
  unfold Kernel.instanceAt at atCall
  obtain ⟨tok,token,_⟩ := Option.bind_eq_some_iff.mp atCall
  exact ⟨tok.start,caller,pi,e,ck,trees,tok,found,position,by rw [hostExpression,stage]; exact atIndex,
    kids,inst,token,rfl⟩

theorem CapturedHost.expression {f : Frame SourcePt} {cut}
    (a : CapturedHost R src f fn args dest ps q cut)
    (single : SingleLet (R.source src)) (phase : f.point.phase = 0) :
    hostExpression (R.params src) (R.source src) f.point a.info = some a.expr := by
  have stmt : a.stmt = a.info.stmt := by
    rcases a.carried with ⟨eq,_⟩ | ⟨_,_,_,_,ne⟩
    · exact eq
    · exact (ne phase).elim
  have call := a.site
  have outside : a.stmt.prod ≠ "value_match" := by
    obtain ⟨d | u,mode,_⟩ := a.result
    · obtain ⟨_,_,ne,_⟩ := mode
      exact ne
    · obtain ⟨_,_,_,_,_,kind⟩ := mode
      rw [kind]
      decide
  rw [stmt] at call outside
  unfold hostExpression
  split
  · rename_i stage
    obtain ⟨kind,rfl,many,_⟩ := EntryCalls.stage_facts stage
    have one : ∀ {s e : Tree}, s.prod = "return_stmt" → RowCall s e →
        s.kids.filter (·.prod == "expr") = [e] := by
      intro s e ret h
      cases h with
      | returned _ eq => exact eq
      | tested other => rcases other with other | other | other | other <;> simp [ret] at other
      | _ => simp_all
    rw [one kind call] at many
    cases Nat.not_succ_le_self 1 many
  · exact CallShape.first_expression (single _ _ _ _ a.function a.position) call outside

theorem CapturedHost.hostSite {f : Frame SourcePt} {cut}
    (a : CapturedHost R src f fn args dest ps q cut)
    (single : SingleLet (R.source src)) (phase : f.point.phase = 0) :
    HostSite (R.params src) (R.source src) f.point a.offset a.target := by
  obtain ⟨ck,tok,kids,token,offset⟩ := a.token
  exact ⟨_,_,_,ck,_,tok,a.function,a.position,a.expression single phase,kids,a.instanceAt,token,offset⟩

/-- Physical placement at birth, before any argument is consumed. -/
def AtBirth (roots : Root → Option R.BodyTy) (holes : List Place) (z : Place) (a : (R.setting src).Ty) : Prop :=
  ∃ ty, R.ownType src a = some ty ∧
    Occupied (R.cells src) b.store roots holes (c.child.reached z) ty

/-- The type of a source selection is checked once at its base.
A redirect replaces that address by a part of a launch copy. -/
def BirthSelection (roots : Root → Option R.BodyTy) (holes : List Place) (h : Held)
    (u : (R.setting src).Ty) : Prop :=
  letI := R.bodyTypes src
  ∃ sel ty, h.sel? = some sel ∧ R.ownType src u = some ty ∧
    ((∃ z ∈ sel.places, c.child.reached z = z) →
      InOpening c.st (selectionBase sel) ∧ ∃ t,
        RowEdit.selectionTyped (R.cells src) b.store roots t sel = true ∧
        RowFormedStep.placeTy (R.cells src) t sel = some ty) ∧
    ∀ z ∈ sel.places,
      (c.child.reached z ≠ z → RowEdit.addressTy (R.cells src) b.store roots (c.child.reached z) = some ty) ∧
      (∃ old, b.store.get? (c.child.reached z) = some (.owned old)) ∧
      ∀ p ∈ holes, p.covers (c.child.reached z) = true → p = c.child.reached z

theorem BirthSelection.member {roots holes h u es z}
    (born : BirthSelection c roots holes h u) (eq : h.targets = some es) (mem : z ∈ es) :
    (c.child.reached z = z → InOpening c.st z) ∧ AtBirth c roots holes z u := by
  letI := R.bodyTypes src
  obtain ⟨sel,ty,read,own,source,physical⟩ := born
  have inSel : z ∈ sel.places := by
    cases h <;> cases read <;> cases eq <;> exact mem
  obtain ⟨copy,value,clear⟩ := physical z inSel
  have same := fun hit : c.child.reached z = z => selectedStorage (source ⟨z,inSel,hit⟩) inSel
  refine ⟨fun hit => (same hit).1,ty,own,?_,value,clear⟩
  by_cases hit : c.child.reached z = z
  · rw [hit]
    exact (same hit).2
  exact copy hit

/-- Correspondences needed from the source and history proofs. The
placement data concern the store at birth. The consumed places are
identified by argument index independently of the host write list. -/
def HostReadings (a : c.capture) (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty) : Prop :=
  letI := R.bodyTypes src
  ∃ i n caller body site actual formal spelling tyOf entry roots holes update,
    w.nodeOf c.f.point = some (i,n) ∧
    (R.functions src).fn? (w.views.name i) = some caller ∧ caller.body = some body ∧
    (body.node (w.views.node i n)).callSite? = some site ∧
    boundaryOf (R.functions src) a.target.name = some actual ∧
    boundaryOf (R.functions src) site.callee = some formal ∧
    CallViewsAgree sig.fn sig tyOf actual ∧ SuppliedBinding spelling a.target.name site actual formal ∧
    let o := R.nodeStates src (w.views.name i) (w.views.node i n)
    let rename := a.member.exchange c.f.act
    let now := b.store.renamed rename
    let val := w.callVal b c.f
    let targets := w.targets b c.f
    let hs := a.held.map (a.member.held c.f.act)
    (∀ n h, (Root.binding (a.member.home c.f.act n) n, h) ∈ b.store.roots →
      isEntryName n = true → ∀ z ∈ h.targets.getD [] ++ h.support.places, ∀ b x,
        z.root = .binding b x → b ≠ a.member.home c.f.act x) ∧
    LawfulCells o.tc ∧
    (∀ q : Query R.BodyTy, q.isApart = false → (o.withRow caller.boundary).pr q = true →
      q.holds o.tc val entry c.f.readAct = true) ∧
    (∀ p q x y, (o.withRow caller.boundary).pr (.apart p q) = true →
      RowComparison.Cut o.tc val now c.f.readAct p x → RowComparison.Cut o.tc val now c.f.readAct q y →
      x.Apart y) ∧
    SelectsPaths (o.places val now c.f.readAct targets) site (hs.map (Held.renamed rename)) ∧
    (∀ (j : Nat) x t, sig.params[j]? = some (x,t,true) → ∃ paths, site.args[j]? = some (CallArg.ref paths)) ∧
    (∀ (j : Nat) paths, site.args[j]? = some (CallArg.ref paths) → ∀ p ∈ paths, ∀ l, o.resolve p = some l →
      l.heldAt o.tc val now c.f.readAct targets = true ∧ l.targetHeld o.tc val now c.f.readAct targets = true) ∧
    Consumes o val now c.f.readAct targets rename site c.child c.events update ∧
    (∀ r u, roots r = some u → holdsFitExcept (R.cells src) b.store u ⟨r,[]⟩ holes = true) ∧
    (∀ (j : Nat) x t h rt u es, sig.params[j]? = some (x,t,true) → x ∈ ((R.setting src).rowWrites sig.fn).map Prod.fst →
      hs[j]? = some h → h.targets = some es → (R.setting src).referent t = some rt →
      (if h.base.isSome then (R.setting src).element rt else some rt) = some u →
      es ≠ [] → BirthSelection c roots holes h u) ∧
    (∀ u, HostSource.Mode (R.code src).marking.base.params (R.source src) c.f.point.fn c.f.act
        a.stmt a.target a.trees (.inr u) →
      HostSource.Gives a.member c.f.act ⟨c.child.reach,b.store,c.t,c.events⟩
        (HostSource.operands (R.code src).marking.base.params (R.source src) c.f.act a.scope a.info.fuel
          a.trees (.inr u) fun x => .finish (.goto x)) (a.original,a.held) →
      ∃ move r offsets name, site.args[0]? = some (.byValue move (some r) offsets name) ∧
        (u.moves = false → c.child.reached dest = dest → InOpening c.st dest) ∧
        update = some dest ∧ SelectsAt o val now c.f.readAct targets rename r dest ∧ AtBirth c roots holes dest ty)

/-- Earlier storage and the interpretation of the operands at the given
frame. Neither the delivered values nor any host put occurs here. -/
def HostHistory (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ fn args dest ps q, ∀ c : HostCut w src start received env m b y k fn args dest ps q,
      (∀ i, i ≤ c.j → rangesWellFormed (c.ms i).store = true) ∧
      (∀ outer, c.g.point.inside = some outer → ∀ name, outer.home c.g.act name ∈ (c.ms c.j).store.acts) ∧
      ∀ a : c.capture, ∀ sig ty written d, R.declaration src a.target.name = some (sig,ty,written) →
        (R.stateParams src).declared a.target.name = some d →
        DeclarationAgrees R src a.target sig ty written d → HostReadings c a sig ty

theorem sourceHostOperandsOfSingleLet
    (w : Witness R) (accepted : R.Accepts src)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun v => ¬ Race v.trace ∧ Prior v) m)
    (single : SingleLet (R.source src))
    (launch : LaunchPreparation w src start received env m b y k)
    (typed : ∀ a u, R.ownType src a = some u → ∀ v, (R.setting src).typed v a = fitsTy (R.cells src) u v)
    (history : HostHistory w src start received env m b y k) :
    HostAtFinish w src start received env m b y k := by
  letI := R.bodyTypes src
  intro fn args dest ps q raw
  obtain ⟨ms,p,j,run,rfl,rfl,st,g,es,cs,next,L,batch0,layers,edge0,values,answer,child,f,
    lookup0,frames,t,events,path0⟩ := raw
  let c : HostCut w src start received env (ms p) (ms (j+1)) y k fn args dest ps q :=
    ⟨ms,p,j,run,rfl,rfl,st,g,es,cs,next,L,batch0,layers,edge0,values,answer,child,f,
      lookup0,frames,t,events,path0⟩
  obtain ⟨earlier,outer,readings⟩ := history fn args dest ps q c
  obtain ⟨a⟩ := c.edge.captureHost checks tells c.lookup c.frames c.path
  refine ⟨_,_,_,a.hostSite single (HostCut.phase c checks.formed),a.kind,a.waits,?_⟩
  intro sig ty written d dec state ag
  obtain ⟨params,table,passed,actual⟩ := a.passed ag
  refine ⟨_,_,passed,?_⟩
  have prep := (launch c.ms c.p c.j c.run c.last c.post c.st c.g c.es c.cs c.q c.launch c.batch c.layers).prep
  have input := readings a sig ty written d dec state ag
  obtain ⟨i,n,caller,body,site,real,formal,spelling,tyOf,entry,roots,holes,update,
    node,read,view,atSite,_,resolved,views,binding,owners,cells,answers,apart,
    paths,modes,holds,edits,fit,storage,result⟩ := input
  have ok := (accepted_body accepted.calls read view).2 (w.views.node i n)
  rw [fn_name read] at ok
  obtain ⟨_,found,check⟩ := accepted_call ok atSite
  have checked := congrArg Option.isNone check
  rw [Option.some.inj (found.symm.trans resolved)] at checked
  have edge := c.edge
  have lookup := c.lookup
  have path := c.path
  have batch := c.batch
  let o := R.nodeStates src (w.views.name i) (w.views.node i n)
  let rename := a.member.exchange c.f.act
  let now := (c.ms (c.j+1)).store.renamed rename
  let val := w.callVal (c.ms (c.j+1)) c.f
  let targets := w.targets (c.ms (c.j+1)) c.f
  let hs := a.held.map (a.member.held c.f.act)
  have facts : RowComparison.RowFacts o.tc (o.withRow caller.boundary).pr val entry now c.f.readAct :=
    ⟨cells,a.comparisonHeld c.run c.launch names past prep earlier owners,answers,apart⟩
  have selection := fun j z (h : HostWriteAt (R.setting src) sig hs j z) => h.selection paths modes holds
  have sep := fun j z (h : HostWriteAt (R.setting src) sig hs j z) =>
    hostSeparation ag a.kind views binding accepted.calls read view atSite resolved facts selection h
  have valid := (copy_origins (edge.reached.tail (s := .strand c.st.id) edge.step) c.child
    (List.mem_of_find?_eq_some lookup)).valid
  have success : execRow c.child.reach (Code.rowAt (R.started src start received) c.f.point c.f.act)
      (ms (j+1)).store [] = .ok c.t c.events (.host fn args false dest ps q) :=
    (CutRow.path_runs path).trans (by rw [execRow])
  have plain := ((SiteCode.rowAt_plain (c := R.code src) names c.f.point c.f.act).checked
    _ _ _ _ _ batch.batch.resources.plain (by simp) success).2.2.2.1
  have outside : ∀ z ∈ dest :: ps, z.outsideCopies = true :=
    fun z hz => List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 z (List.mem_append_left _ hz)
  have ready : ∀ z u, AtBirth c roots holes z u →
      ({kind := .write, place := c.child.reached z} : Access).admitted c.child.writes = true →
      ∀ effect ∈ callAccesses formal site.args,
      z ∈ dest :: ps → SelectsAt o val now c.f.readAct targets rename effect.access.path z →
      (∀ p offsets name, site.args[effect.arg]? = some (.byValue true (some p) offsets name) →
        effect.arg = 0 ∧ update = some z) →
      ∀ v, typedHeld (R.setting src) (.owned v) u = true → Writable c.t c.child.writes (c.child.reached z) (.owned v) := by
    rintro z u ⟨t,own,occupied⟩ allowed effect mem hz sel same v hv
    exact edge.hostSurvives path fit allowed occupied
      (edits.safe valid checked facts (outside z hz) mem sel same)
      ((typed _ _ own v).symm.trans (Bool.and_eq_true_iff.mp hv).2)
  have lastAt : (∀ v, typedHeld (R.setting src) (.owned v) ty = true →
      Writable c.t c.child.writes (c.child.reached dest) (.owned v)) ∧
      ∀ z ∈ ps, z.covers dest = true → z = dest := by
    obtain ⟨mode,kind,gave⟩ := a.result
    have destination := gave.destination
    rcases mode with p | u
    · obtain ⟨name,named,_⟩ := kind
      have whole : ∃ x, a.original = Place.binding c.f.act x := ⟨name,destination.trans named⟩
      obtain ⟨live,keep⟩ := edge.hostBindingResult c.launch batch checks.formed lookup c.frames path outer a whole
      exact ⟨fun v _ => live v, fun z _ => keep z⟩
    obtain ⟨move,r,offsets,name,first,opening,isUpdate,sel,addr⟩ := result u kind gave
    have allowed : ({kind := .write, place := c.child.reached dest} : Access).admitted c.child.writes = true := by
      cases moves : u.moves with
      | false => exact edge.hostAuthority c.launch lookup (opening moves)
      | true =>
        rw [← congrArg c.child.reached a.place]
        exact destination moves
    refine ⟨ready _ _ addr allowed _ (List.mem_append_right _ (updateEffect first))
      List.mem_cons_self sel (fun _ _ _ _ => ⟨rfl,isUpdate⟩), ?_⟩
    intro z mem cover
    rw [← passed.2.2.2.2] at mem
    obtain ⟨⟨_,u⟩,hz,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,_,_,_,_,write,_⟩ := typedWriteAt passed actual hz
    exact False.elim (Bool.eq_false_iff.mp (StorePut.not_covers_of_overlaps
      ((sep j _ write).2 move r offsets name dest first sel)).1 cover)
  have writeAt : ∀ z ∈ ps, ∃ i, HostWriteAt (R.setting src) sig hs i z := by
    intro z hz
    rw [← passed.2.2.2.2] at hz
    obtain ⟨⟨_,_⟩,mem,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,_,_,_,_,h,_⟩ := typedWriteAt passed actual mem
    exact ⟨i,h⟩
  have order : ps.Pairwise fun z u => z.covers u = true → z = u := by
    refine List.pairwise_iff_getElem.mpr fun _ _ hp hq _ cover => ?_
    obtain ⟨i,left⟩ := writeAt _ (List.getElem_mem hp)
    obtain ⟨j,right⟩ := writeAt _ (List.getElem_mem hq)
    by_cases eq : i = j
    · subst j
      exact FitEdit.same_of_cover cover (Nat.le_of_eq (left.sameDepth paths modes holds facts.ranges right).symm)
    exact False.elim (Bool.eq_false_iff.mp (StorePut.not_covers_of_overlaps
      ((sep i _ left).1 j _ eq right)).1 cover)
  refine edge.hostSlots names lookup path passed.2.2.2.2 lastAt.1 ?_ lastAt.2 order
  rintro ⟨z,u⟩ hz
  obtain ⟨j,x,t,h,rt,write,param,arg,ref,elem⟩ := typedWriteAt passed actual hz
  obtain ⟨ps',r,atArg,choice,sel⟩ := selection j z write
  have effect := (write.boundary ag a.kind views binding).2.effect atArg choice
  obtain ⟨x',t',h',es,param',listed,arg',esEq,mem⟩ := write
  cases Option.some.inj (param'.symm.trans param)
  cases Option.some.inj (arg'.symm.trans arg)
  have born := storage j _ _ _ rt u es param listed arg esEq ref elem (List.ne_nil_of_mem mem)
  obtain ⟨opening,addr⟩ := BirthSelection.member c born esEq mem
  have inPs : z ∈ ps := by rw [← passed.2.2.2.2]; exact List.mem_map_of_mem hz
  apply ready _ _ addr (edge.hostAuthority c.launch lookup opening) _ (List.mem_append_left _ effect) (List.mem_cons_of_mem _ inPs) sel
  intro _ _ _ eq
  cases Option.some.inj (atArg.symm.trans eq)

/-- Specialize the grammatical condition to the joined parallel reader. -/
theorem sourceHostOperands
    (w : Witness R) (accepted : R.Accepts src)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun v => ¬ Race v.trace ∧ Prior v) m)
    {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel given src = .ok r) (same : R.code src = r.code)
    (launch : LaunchPreparation w src start received env m b y k)
    (typed : ∀ a u, R.ownType src a = some u → ∀ v, (R.setting src).typed v a = fitsTy (R.cells src) u v)
    (history : HostHistory w src start received env m b y k) :
    HostAtFinish w src start received env m b y k :=
  sourceHostOperandsOfSingleLet w accepted checks tells names past
    (SingleLet.ofParallel (R := R) read same) launch typed history

#print axioms sourceHostOperandsOfSingleLet
#print axioms sourceHostOperands

end Kernel.MemberEntry
