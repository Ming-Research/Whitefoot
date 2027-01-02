module

public import Whitefoot.DescribeProof.Expressions.OperationShape
public import Whitefoot.MemberRowsProof
public import Whitefoot.SafetyProof.LaunchHomes
public import Whitefoot.SafetyProof.SourceFirst

/-! # The enclosing homes that a member's first step uses -/

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- An object that the first row creates or shares goes to a home that
stands as its member is launched. -/
theorem enclosingHomes (w : Witness R) (accepted : R.Accepts src)
    (rows : RowPremises w src env start received) (formed : SitesFormed (R.code src)) :
    EnclosingHomes w src start received env m b y k :=
  fun _ c _ => launchHomes (CalleeRows.inputs rows accepted.contexts formed) c.run c.launch

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.enclosingHomes

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}

/-- An assignment to a whole name has a live destination even when the
right side has consumed its old contents. Follow the selected frame's
home table before applying the child's own redirects. -/
theorem FirstCut.bindingWrite {dest : Place} {v : Held} {next : Row SourcePt}
    (c : FirstCut w src start received env m b y k (.write dest v next))
    (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src))
    (target : ∃ x, dest = Place.binding c.f.act x ∨ ∃ z : MemberAt,
      c.f.point.caller = some (.member z) ∧ dest = Place.binding (z.home c.f.act x) x) :
    CutOperands R src c.child c.f c.t (.write dest v next) := by
  have homes := launchHomes (CalleeRows.inputs rows accepted.contexts formed) c.run c.launch
  obtain ⟨_, _, _, ready⟩ := c.launch.running
  have prior := liveRedirects c.launch.begins.begins.running.1 ready.lookup ready.active
  have external : ExternalLive c.t c.child dest := by
    have batch : SourceBatch (R.started src start received) (c.ms c.j) (c.ms (c.j+1))
        c.st c.g c.es c.cs c.q := by rw [c.post]; exact c.batch
    have lookup := (congrArg (fun u => Machine.strand? u y) c.post).trans c.lookup
    have path : RowPrefix c.child.reach c.initial (c.ms (c.j+1)).store
        (.write dest v next) c.t c.events := by rw [c.post]; exact c.path
    exact launchDestination c.launch batch formed lookup c.frames path target homes prior
  have whole : ∃ a x, c.child.reached dest = Place.binding a x := by
    rcases target with ⟨x, localEq | ⟨z, _, outerEq⟩⟩
    · obtain ⟨a,n,eq⟩ := c.edge.wholeBinding c.lookup c.f.act x
      exact ⟨a,n,(congrArg c.child.reached localEq).trans eq⟩
    · obtain ⟨a,n,eq⟩ := c.edge.wholeBinding c.lookup (z.home c.f.act x) x
      exact ⟨a,n,(congrArg c.child.reached outerEq).trans eq⟩
  obtain ⟨a,x,eq⟩ := whole
  have live : a ∈ c.t.acts := by
    by_cases own : a = (c.child.id, 0)
    · rw [own]
      exact c.edge.activeChild c.lookup c.path
    · exact external a x eq own
  rw [CutOperands, eq]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨FirstAccess.binding_there live x, rfl⟩, rfl⟩, ?_⟩
  suffices ∀ h, FitsWrite c.t (Place.binding a x) h from this v
  intro h
  cases h <;> rfl

#print axioms FirstCut.bindingWrite
end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- The ordinary write itself establishes authority over the root.
Its installed value supplies the selected part until the next
overlapping edit, even if the later use is spelled differently. -/
theorem FirstCut.useAfterWrite {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}
    {row} (c : FirstCut w src start received env m b y k row)
    {p x v next s pre a added t h} {d : Path}
    (useAt : (∃ cont, row = .read p cont) ∨ (∃ cont mark, row = .consume p cont mark))
    (before : RowPrefix c.child.reach c.initial b.store (.write x v next) s pre)
    (edit : RowAdvance c.child.reach (.write x v next) s a added next t)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses c.events).length)
    (dest : c.child.reached p = a.place.below d)
    (part : StorePut.descend (some v) d = some h)
    (apart : ∀ u ∈ (RowEvent.accesses c.events).drop ((RowEvent.accesses pre).length + 1),
      u.writes = true → u.place.overlaps (c.child.reached p) = false) :
    c.t.get? (c.child.reached p) = some h ∧ CutOperands R src c.child c.f c.t row := by
  have got : c.t.get? (c.child.reached p) = some h := by
    rw [dest] at apart ⊢
    exact (afterWrite before edit c.path lt d apart).trans part
  have allowed : ({kind := .write, place := c.child.reached p} : Access).admitted c.child.writes = true := by
    rw [dest]
    cases edit with
    | write eq defined _ =>
      rw [eq] at defined ⊢
      exact (Bool.and_eq_true_iff.mp defined).2
  refine ⟨got, ?_⟩
  rcases useAt with ⟨cont,rfl⟩ | ⟨cont,mark,rfl⟩
  · refine ⟨⟨h,got⟩, ?_⟩
    simp only [Access.admitted] at allowed ⊢
    cases root : (c.child.reached p).root <;> rw [root] at allowed <;> try rfl
    exact List.contains_iff_mem.mpr (StrandReach.writeHolding_sub (List.contains_iff_mem.mp allowed))
  · refine ⟨⟨h,got⟩, ?_⟩
    simp only [Access.admitted] at allowed ⊢
    cases root : (c.child.reached p).root <;> rw [root] at allowed <;> exact allowed

#print axioms FirstCut.useAfterWrite
end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof RowReasons SourceJoins

private def StartsPlain : Control SourcePt → Prop
  | .start entry .. => entry.caller = none
  | _ => True

private theorem plainStarts {c : SiteCode} {pt : SourcePt} (texts : ReaderTexts c.base.params c.base.source)
    (plain : pt.caller = none)
    (stands : ∀ fn pi s, c.base.source.fn? pt.fn = some fn → posInfo fn pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source fn pt s) (act : ActId) :
    RowFinishes StartsPlain (c.plainRow pt act) := by
  refine c.plainRow_finishes pt act ?_ (fun _ => True.intro) (fun _ _ _ _ => True.intro)
  have ends : RowEnds (Control.Settled (fun q : SourcePt => q.caller = none)) RowFine
      (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    sourceRowWith_ends (mk := fun q _ => q) texts (fun _ _ h => h) posInfo plain (stands _ _ _) act
  suffices ∀ row : Row SourcePt, RowEnds (Control.Settled (fun q : SourcePt => q.caller = none)) RowFine row →
      RowFinishes StartsPlain row from this _ ends
  intro row h
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | consume _ _ _ ih => exact .consume _ _ ih
  | write _ _ _ _ ih => exact .write _ _ _ ih
  | claim _ _ _ _ ih => exact .claim _ _ _ ih
  | outside => exact .outside _
  | finish ctl ok =>
    apply RowFinishes.finish
    cases ctl <;> try exact True.intro
    exact ok.1

private theorem startEntry {code : Started SiteCode} {ty : SourceTyping} {f : Frame SourcePt}
    (inputs : CalleeRows.Inputs code ty) (good : code.code.Good f.point)
    {entry args dest next walk} (ends : Ends code f (.start entry args dest next walk)) :
    entry.caller = none := by
  obtain ⟨r,s,t,ev,row⟩ := ends
  cases site : code.code.siteAt f.point with
  | some z =>
    change execRow r (code.code.rowAt f.point f.act) s [] = _ at row
    simp only [SiteCode.rowAt, site] at row
    rcases own_execRow_finishes r (siteRow_controls site f.act) row with
      ⟨_,_,_,bad⟩ | ⟨_,bad,_⟩ <;> cases bad
  | none =>
    cases role : f.point.caller with
    | none =>
      change execRow r (code.code.rowAt f.point f.act) s [] = _ at row
      simp only [SiteCode.rowAt, site, role] at row
      exact own_execRow_finishes r (plainStarts (c := code.code) inputs.texts role
        (fun _ _ _ fn info rows => rows_stand inputs.accepts inputs.texts inputs.once
          (good_steady good role) fn info rows) f.act) row
    | some caller =>
      cases caller with
      | launch _ _ _ =>
        simp only [SiteCode.Good, role, site] at good
        cases good.1
      | call a =>
        rcases DescribeProof.MemberStacks.call_row inputs.accepts inputs.texts inputs.once good role
          (act := f.act) row with bad | ⟨_,_,_,bad,_⟩ <;> cases bad
      | member w =>
        have placed := good.placed
        simp only [SiteCode.Placed, role] at placed
        change execRow r (code.code.rowAt f.point f.act) s [] = _ at row
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte] at row
        by_cases on : f.point.phase = memberReturnPhase
        · simp only [on, beq_self_eq_true, ↓reduceIte] at row
          have bad := own_execRow_finishes r
            (w.handBack_finishes f.act (Q := fun ctl => ctl = .ret []) rfl) row
          cases bad
        · have off : (f.point.phase == memberReturnPhase) = false := by simpa using on
          simp only [off, Bool.false_eq_true, ↓reduceIte] at row
          have base := plainStarts (c := code.code.marking) (pt := {f.point with caller := none})
            (marking_texts inputs.texts) rfl (fun fn pi s found info rows => marking_stands
              (good_stands (pt := f.point) inputs.accepts inputs.texts inputs.once good
                (.inr ⟨⟨w,role⟩,on⟩) fn pi s found info rows)) f.act
          have moved := w.row_finishes f.act (Q' := StartsPlain)
            (fun ctl ok => by cases ctl <;> first | exact True.intro | exact ok) base
          exact own_execRow_finishes r moved row

private theorem nextEntry (w : MemberAt) (fn : String) (pos : SPos) (phase : Nat)
    (bounds : Option (Int × Int)) (refs : Launch.Args) (inside : Option MemberAt) :
    (w.next {fn,pos,phase}).caller ≠ some (.launch bounds refs inside) := by
  unfold MemberAt.next
  split <;> intro bad <;> cases bad

private theorem overlapEntry {code : Started SiteCode} {f : Frame SourcePt}
    {members cells next} (ends : Ends code f (.overlap members cells next))
    {pt : SourcePt} (mem : pt ∈ members.map Prod.fst)
    (bounds : Option (Int × Int)) (refs : Launch.Args) (inside : Option MemberAt) :
    pt.caller ≠ some (.launch bounds refs inside) := by
  obtain ⟨_,_,_,_,row⟩ := ends
  obtain ⟨site,atSite,⟨fn,found,made⟩,_,finish⟩ := SiteCode.launch_row (c := code.code) row
  change code.code.rowAt f.point f.act = _ at finish
  simp only [SiteCode.rowAt, atSite] at finish
  obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
  cases form : site.form with
  | run =>
    simp only [form] at made
    obtain ⟨_,_,entry⟩ := SourceCopies.mapM_ok_mem made pair h
    obtain ⟨_,_,⟨_,_,eq⟩ | eq⟩ := siteMember_entry entry
    · rw [eq]
      intro bad
      cases bad
    · rw [eq]
      exact nextEntry _ _ _ _ _ _ _
  | loop | certified =>
    simp only [siteRow, found, form] at finish
    split at finish
    · cases finish
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact nextEntry _ _ _ _ _ _ _
    · cases finish

/-- Neither a spawned function nor an overlap entry has already saved
its own launch arguments. The preceding turn belongs to this strand. -/
theorem starterTurn {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run) :
    ∃ n : Fin j, ∃ parent frame fs,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧
      st.steps = parent.steps + 1 ∧
      (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) ∧
      Move code (Opens (ms n.val) (.strand st.id) parent) parent.frames parent.mode st.frames st.mode := by
  obtain ⟨n,_,stable,_,born | ⟨parent,frame,fs,old,stack,turn,count,move⟩⟩ :=
    launchArrival run L need
  · exfalso
    obtain ⟨bounds,refs,inside,role⟩ :
        ∃ bounds refs inside, g.point.caller = some (.launch bounds refs inside) := by
      cases eq : g.point.caller with
      | none =>
        rcases need with h | ⟨site,atSite,loop⟩
        · exact (h (by simp [SourcePt.refs, eq])).elim
        · have found := List.find?_some atSite
          cases form : site.form <;> simp [form,eq] at found <;> exact (loop form).elim
      | some c =>
        cases c with
        | launch range refs inside => exact ⟨range,refs,inside,rfl⟩
        | call _ | member _ =>
          rcases need with h | ⟨site,atSite,loop⟩
          · exact (h (by simp [SourcePt.refs, eq])).elim
          · have found := List.find?_some atSite
            cases form : site.form <;> simp [form,eq] at found <;> exact (loop form).elim
    obtain ⟨_,_,_,x,mem,_,f,rest,child,stack,only,_,_,origin⟩ := born
    obtain ⟨_,frames⟩ := L.site.2.2.2.1
    have same := (List.cons.inj (only.symm.trans frames)).1
    subst child
    rcases origin with ⟨_,_,_,_,_,start,eq,_⟩ | ⟨_,_,_,overlap,entry,_⟩
    · have le := Nat.le_of_lt (Nat.lt_trans n.isLt L.begins.lt)
      have lookup := strand?_of_nodup (strandIds_nodup (run.started le)) mem
      obtain ⟨_,_,line,_⟩ := inputs.alignedAt run le _ _ lookup
      have chain := line.chain
      rw [stack] at chain
      have plain := startEntry (f := f) inputs chain.1 start
      rw [eq,plain] at role
      cases role
    · exact overlapEntry overlap entry bounds refs inside role
  · exact ⟨n,parent,frame,fs,old,stack,turn,count,fun l lt h => stable l lt (Nat.le_of_lt h),move⟩

#print axioms starterTurn
end Kernel.MemberEntry

namespace Kernel.MemberEntry
open DescribeProof DescribeProof.RootTypes

/-- Relocation changes destinations and continuations but preserves
the identity and waiting flag of a host call. -/
private theorem hostBeforeRelocation {Q : Control SourcePt → Prop}
    {row : Row SourcePt} {w : MemberAt} {act : ActId}
    {reach : StrandReach} {s t : Store} {events : List RowEvent} {fn args dest ps q}
    (all : RowFinishes Q row)
    (path : RowPrefix reach (w.row act row) s (.finish (.host fn args false dest ps q)) t events) :
    ∃ d writes next, Q (.host fn args false d writes next) ∧
      dest = w.place act d ∧ ps = writes.map (w.place act) ∧ q = w.next next := by
  let P := fun c => ∃ original, Q original ∧ c = w.control act original
  have lifted : RowFinishes P (w.row act row) :=
    w.row_finishes act (fun c h => ⟨c,h,rfl⟩) all
  cases finishesAtCut lifted path with
  | finish _ h =>
    obtain ⟨original,ok,eq⟩ := h
    cases original <;> simp only [MemberAt.control] at eq <;> cases eq
    exact ⟨_,_,_,ok,rfl,rfl,rfl⟩

private theorem hostToken {prm : RowParams} {src : Source} {name : String}
    {e : Tree} {target : CallTarget} {args : List Tree}
    (selected : instanceOf? prm src name none e = some (target,args)) :
    ∃ ck tok, e.kids = [.node "call" ck] ∧
      ((ck.find? (·.prod == "callee")).bind fun c => c.tokens.head?) = some tok := by
  unfold instanceOf? at selected
  split at selected
  · rename_i ck kids
    refine ⟨ck,?_⟩
    repeat' split at selected
    all_goals first
      | (cases selected; done)
      | (obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp selected
         obtain ⟨tok,token,_⟩ := Option.bind_eq_some_iff.mp found
         exact ⟨tok,kids,token⟩)
  · cases selected

/-- At phase zero a list stage evaluates the original first expression
or holds a moved part. The holding row cannot issue a host call. -/
private theorem initialHost {prm : RowParams} {src : Source} {pt : SourcePt} {w : MemberAt}
    {act : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent}
    {f : SourceFn} {pi : PosInfo} {fn args dest ps q}
    (caller : pt.caller = none) (phase : pt.phase = 0)
    (found : src.fn? pt.fn = some f) (atPos : posInfo f pt.pos = some pi)
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (outside : pi.stmt.prod ≠ "value_match")
    (path : RowPrefix reach (w.row act (sourceRowOf prm src posInfo pt act)) s
      (.finish (.host fn args false dest ps q)) t events) :
    ∃ e, hostExpression prm src pt pi = some e ∧ HostRow prm src pt.fn e fn false false := by
  simp only [sourceRowOf, sourceRowWith, caller, found, atPos] at path
  simp only [hostExpression, SourcePt.sourcePhase, caller]
  cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
  | none =>
    rw [stage] at path
    cases part : statementMove? prm src pt.fn pi.scope pi.stmt with
    | none =>
      simp only [part] at path
      obtain ⟨_,_,_,called,_⟩ := hostBeforeRelocation stmtRow_called path
      obtain ⟨e,atExpr,host⟩ := called
      exact ⟨e,CallShape.first_expression one atExpr outside,host⟩
    | some m =>
      simp only [part,phase,↓reduceIte] at path
      obtain ⟨_,_,_,bad,_⟩ := hostBeforeRelocation (holdRow_quiet (ph := 0)) path
      exact False.elim bad
  | some item =>
    obtain ⟨es,i,second⟩ := item
    have first : second = false := by
      rw [listStage_eq] at stage
      simp only [phase, ↓reduceIte] at stage
      repeat' split at stage
      all_goals cases stage <;> rfl
    subst second
    simp only [stage] at path
    obtain ⟨_,_,_,called,_⟩ := hostBeforeRelocation listRow_called path
    obtain ⟨e,listed,host⟩ := called
    obtain ⟨x,there,ok⟩ := Option.bind_eq_some_iff.mp listed
    cases moves : (listedItem pi.scope i x).move? with
    | none =>
      simp only [moves, Option.some.injEq] at ok
      subst ok
      exact ⟨_,there,host.1⟩
    | some m => simp [moves] at ok

/-- Locate the actual host declaration at the callee token, before
asking for any argument or result slot evidence. -/
theorem memberHostSite {code : SiteCode} {pt : SourcePt} {w : MemberAt}
    {act : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent}
    {f : SourceFn} {pi : PosInfo} {fn args dest ps q}
    (plain : code.siteAt pt = none) (member : pt.caller = some (.member w))
    (inside : code.hasMember w = true) (phase : pt.phase = 0)
    (found : code.base.source.fn? pt.fn = some f) (atPos : posInfo f pt.pos = some pi)
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (outside : pi.stmt.prod ≠ "value_match")
    (path : RowPrefix reach (code.rowAt pt act) s (.finish (.host fn args false dest ps q)) t events) :
    ∃ offset target writes, HostSite code.base.params code.base.source pt offset target ∧
      target.kind = .host fn writes false ∧ target.waits = false := by
  let p := {pt with caller := none}
  have row : code.rowAt pt act = w.row act
      (sourceRowOf code.marking.base.params code.base.source posInfo p act) := by
    simp [SiteCode.rowAt, plain, member, inside, phase, memberReturnPhase,
      SiteCode.plainRow, SiteCode.marking, found, loopLaunchPhase, runLeavePhase, p]
  rw [row] at path
  obtain ⟨e,chosen,target,as_,writes,selected,kind,waits⟩ :=
    initialHost (pt := p) (prm := code.marking.base.params) rfl phase found atPos one outside path
  obtain ⟨ck,tok,kids,token⟩ := hostToken selected
  have expr : hostExpression code.base.params code.base.source pt pi = some e := by
    simp only [hostExpression, SourcePt.sourcePhase, member]
    exact chosen
  exact ⟨tok.start,target,writes,⟨f,pi,e,ck,as_,tok,found,atPos,expr,kids,selected,token,rfl⟩,
    kind,waits rfl⟩

#print axioms memberHostSite
end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
  {w : Witness R} {fn : HostFn} {args : List Owned} {dest : Place} {ps : List Place} {q : SourcePt}

private theorem nextRole (u : MemberAt) (name : String) (pos : SPos) (phase : Nat) :
    (u.next {fn := name,pos,phase}).caller = some (.member u) := by
  unfold MemberAt.next
  split <;> rfl

/-- A loop with no executable body can only return. In either live
branch the host point is at the first phase, before any continuation. -/
private theorem hostEntry
    (c : FirstCut w src start received env m b y k (.finish (.host fn args false dest ps q)))
    (formed : SitesFormed (R.code src)) :
    c.f.point.phase = 0 ∧ ((∃ caller, c.f.point.caller = some (.call caller)) ∨
      ∃ u, c.f.point.caller = some (.member u)) := by
  obtain ⟨site,here,_⟩ := c.batch.source
  have lookup := (congrArg (fun m => Machine.strand? m y) c.post).trans c.lookup
  have batch : SourceBatch (R.started src start received) (c.ms c.j) (c.ms (c.j+1))
      c.st c.g c.es c.cs c.q := by rw [c.post]; exact c.batch
  obtain ⟨_,_,_,_,_,group | loop⟩ := indexedEntry c.launch batch lookup c.frames here
  · obtain ⟨pos,_,_,_,made⟩ := group
    obtain ⟨_,_,⟨_,_,eq⟩ | eq⟩ := RowReasons.siteMember_entry made
    · change c.f.point = _ at eq
      rw [eq]
      exact ⟨rfl,.inl ⟨_,rfl⟩⟩
    · change c.f.point = _ at eq
      rw [eq]
      refine ⟨?_,.inr ⟨_,nextRole _ _ _ _⟩⟩
      have under : pos.isPrefixOf pos = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
      simp only [MemberAt.next, runMember, under, ↓reduceIte]
  · obtain ⟨notRun,_, _,_,_,_,_,_,_,_, _,_,_,_, entry,_⟩ := loop
    have path : RowPrefix c.child.reach c.initial (c.ms (c.j+1)).store
        (.finish (.host fn args false dest ps q)) c.t c.events := by rw [c.post]; exact c.path
    obtain ⟨_,_,_,⟨_,_,_,_,_,phase⟩ | ⟨bad,_⟩⟩ :=
      formedIterationCut c.launch batch lookup c.frames here notRun formed path
    · refine ⟨phase,.inr ?_⟩
      rw [entry]
      exact ⟨_,nextRole _ _ _ _⟩
    · cases bad

private theorem relocatedHost {code : SiteCode} {pt : SourcePt} {act : ActId}
    {reach : StrandReach} {s t : Store} {events : List RowEvent}
    (zero : pt.phase = 0) (role : (∃ caller, pt.caller = some (.call caller)) ∨
      ∃ u, pt.caller = some (.member u))
    (path : RowPrefix reach (code.rowAt pt act) s (.finish (.host fn args false dest ps q)) t events) :
    code.siteAt pt = none ∧ ∃ u, pt.caller = some (.member u) ∧ code.hasMember u = true ∧
      ∃ f pi, code.base.source.fn? pt.fn = some f ∧ posInfo f pt.pos = some pi := by
  have ran : execRow reach (code.rowAt pt act) s [] = .ok t events (.host fn args false dest ps q) :=
    (CutRow.path_runs path).trans (by rw [execRow])
  unfold SiteCode.rowAt at ran
  cases site : code.siteAt pt with
  | some nested =>
    rw [site] at ran
    rcases own_execRow_finishes reach (RowReasons.siteRow_controls site act) ran with
      ⟨_,_,_,eq⟩ | ⟨_,eq,_⟩ <;> cases eq
  | none =>
    refine ⟨rfl,?_⟩
    rcases role with ⟨caller,atCall⟩ | ⟨u,atMember⟩
    · have off : pt.returnsMember = false := by
        simp [SourcePt.returnsMember, zero, memberReturnPhase, discardPhase]
      cases active : code.inRun pt.fn pt.pos with
      | false => simp [site,atCall,active,sourceRowOf,sourceRowWith,execRow] at ran
      | true =>
        simp only [site,atCall,active,off,zero,beq_self_eq_true,Bool.false_eq_true,↓reduceIte] at ran
        let Q : Control SourcePt → Prop := fun | .call .. => True | _ => False
        exact False.elim (own_execRow_finishes reach
          (memberCallRow_finishes (Q := Q) _ _ _ _ fun _ _ _ _ _ => True.intro) ran)
    · cases active : code.hasMember u with
      | false => simp [site,atMember,active,sourceRowOf,sourceRowWith,execRow] at ran
      | true =>
        refine ⟨u,atMember,active,?_⟩
        cases found : code.base.source.fn? pt.fn with
        | none =>
          simp [site,atMember,active,zero,memberReturnPhase,SiteCode.plainRow,SiteCode.marking,
            found,sourceRowOf,sourceRowWith,MemberAt.row,execRow] at ran
        | some f =>
          cases loc : posInfo f pt.pos with
          | some pi => exact ⟨f,pi,rfl,loc⟩
          | none =>
            simp [site,atMember,active,zero,memberReturnPhase,SiteCode.plainRow,SiteCode.marking,
              found,loopLaunchPhase,runLeavePhase,sourceRowOf,sourceRowWith,loc,MemberAt.row,execRow] at ran

/-- Resolve the call on the installed child's prefix. The remaining
syntax checks concern the statement at this one source position. -/
theorem FirstCut.hostSite
    (c : FirstCut w src start received env m b y k (.finish (.host fn args false dest ps q)))
    (formed : SitesFormed (R.code src))
    (shape : ∀ f pi, (R.source src).fn? c.f.point.fn = some f →
      posInfo f c.f.point.pos = some pi →
      (pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1) ∧
        pi.stmt.prod ≠ "value_match") :
    ∃ offset target writes, HostSite (R.params src) (R.source src) c.f.point offset target ∧
      target.kind = .host fn writes false ∧ target.waits = false := by
  obtain ⟨phase,role⟩ := hostEntry c formed
  obtain ⟨plain,u,member,inside,f,pi,found,atPos⟩ :=
    relocatedHost (code := R.code src) (act := c.f.act) phase role c.path
  obtain ⟨one,outside⟩ := shape f pi found atPos
  exact memberHostSite plain member inside phase found atPos one outside c.path

#print axioms FirstCut.hostSite
end Kernel.MemberEntry
