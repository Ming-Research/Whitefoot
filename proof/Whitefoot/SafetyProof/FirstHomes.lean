module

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
