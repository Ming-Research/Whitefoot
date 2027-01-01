module

public import Whitefoot.ReadBodies.Launches
public import Whitefoot.SafetyProof.HeaderAttempts
public import Whitefoot.DescribeProof.MemberHomes
public import Whitefoot.OwnProofs.NodeAcceptance

/-! # A counted header on the physical and statement frames -/

@[expose] public section

namespace Kernel.MemberEntry

/-- Use the stack of the actual ordered prefix. Outside a member every
name stays fixed. Inside one, the running exchange includes inherited
names even when the top frame has no copy of its own. -/
theorem headerPlacesAtTop {code : Started SiteCode} {env : Env}
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {ty : SourceTyping}
    (accepts : sourceRejections code.code.base.params code.code.base.source ty = [])
    (sitesFormed : SitesFormed code.code)
    (texts : ReaderTexts code.code.base.params code.code.base.source)
    (once : ty.SettlesAsRows code.code.base.params code.code.base.source)
    (run : OrderedFrame code env m s st f) :
    st.reach.redirect = [] ∧ ∀ x,
      (holderRead st.reach (homeIn f.point.inside f.act) x).place.renamed
        (viewNames m.running) = Place.binding (m.statementFrame f).act x := by
  obtain ⟨⟨reach, _, found, _, _, _, stack⟩, ordered⟩ := run
  have here := DescribeProof.MemberStacks.located accepts sitesFormed texts once reach ordered
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have straight := here.straight st mem
  refine ⟨straight, ?_⟩
  intro x
  cases inside : f.point.inside with
  | none =>
    rw [holderRead, straight]
    have act : (m.statementFrame f).act = f.act := by
      simp [Machine.statementFrame, Frame.asStatement, inside]
    rw [act]
    exact congrArg (fun root => Place.mk root []) (here.fixed mem stack inside x)
  | some w =>
    obtain ⟨_, _, running, apart⟩ := here.running mem stack inside
    have act : (m.statementFrame f).act = w.base := by
      simp [Machine.statementFrame, Frame.asStatement, inside]
    rw [act]
    exact memberHeaderPlaces running apart straight x

#print axioms headerPlacesAtTop

theorem noHeaderLaunch {code : SiteCode} {pt : SourcePt}
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (phase : pt.phase = 2) : code.siteAt pt = none := by
  apply List.find?_eq_none.mpr
  intro site _
  rcases role with plain | ⟨w, member, _⟩
  · cases site.form <;> simp [plain, phase]
  · cases site.form <;> simp [member, phase]

private theorem headerFrameParts {code : SiteCode} (m : Machine SourcePt) {f : Frame SourcePt}
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ code.hasMember w = true)
    (phase : f.point.phase = 2) :
    let g := m.statementFrame f
    g.point.fn = f.point.fn ∧ g.point.pos = f.point.pos ∧
      g.point.phase = 2 ∧ (g.point.caller = none ∨
        ∃ w, g.point.caller = some (.member w) ∧ code.hasMember w = true) ∧
      homeIn g.point.inside g.act = (fun _ => g.act) := by
    intro g
    rcases role with plain | ⟨w, member, has⟩
    · have same : g.point = f.point := by
        simp [g, Machine.statementFrame, SourcePt.atSite, plain]
      rw [same]
      exact ⟨rfl, rfl, phase, .inl plain, by rw [SourcePt.inside, plain]; rfl⟩
    · have same : g.point = { f.point with caller := some (.member w.atSite) } := by
        simp [g, Machine.statementFrame, SourcePt.atSite, member]
      rw [same]
      exact ⟨rfl, rfl, phase, .inr ⟨w.atSite, rfl, has⟩, rfl⟩

private theorem headerBodyPoint {code : SiteCode} {pt : SourcePt}
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (phase : pt.phase = 2) :
    code.memberEnd pt = none ∧ code.bodyPoint pt = some (pt.pos, 2) ∧
      SPt.of pt = SPt.of { fn := pt.fn, pos := pt.pos, phase := 2 } := by
  have last : code.memberEnd pt = none := by
    rcases role with plain | ⟨w, member, _⟩
    · simp [SiteCode.memberEnd, plain]
    · simp [SiteCode.memberEnd, member, phase, memberReturnPhase]
  refine ⟨last, ?_, ?_⟩
  · rw [SiteCode.bodyPoint, last, noHeaderLaunch role phase, phase] <;> rfl
  · rcases role with plain | ⟨w, member, _⟩
    · simp [SPt.of, SourcePt.sourcePhase, SourcePt.callAct?, plain, phase]
    · simp [SPt.of, SourcePt.sourcePhase, SourcePt.callAct?, member, phase]

/-- A generated header keeps both the body lookup and the reverse source
check when a member's private bindings are read under the starter. -/
theorem headerFrameNode {Ty : Type} {code : SiteCode} (r : ReadBodies.ReadBodies Ty)
    (m : Machine SourcePt) {f : Frame SourcePt}
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ code.hasMember w = true)
    (phase : f.point.phase = 2) :
    code.memberEndNode r (m.statementFrame f).point = none ∧
      code.nodeOf r (m.statementFrame f).point = code.nodeOf r f.point := by
  obtain ⟨name, pos, two, member, _⟩ := headerFrameParts m role phase
  obtain ⟨last, atView, backView⟩ := headerBodyPoint member two
  obtain ⟨_, atRow, backRow⟩ := headerBodyPoint role phase
  constructor
  · rw [SiteCode.memberEndNode, last] <;> rfl
  · unfold SiteCode.nodeOf
    simp only [atView, atRow, backView, backRow, name, pos]

#print axioms headerFrameNode

/-- The statement frame retains the outer caller's region, but all the
references the header reads are now under the reaching activation. -/
theorem statementHeader {code : SiteCode} {m : Machine SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo}
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ code.hasMember w = true)
    (body : code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi) :
    let g := m.statementFrame f
    let i := loopBinder pi.stmt f.point.pos
    let top := hiddenName "upper" f.point.pos
    g.point.fn = f.point.fn ∧ g.point.pos = f.point.pos ∧ g.point.phase = 2 ∧
      ∃ done exit, code.rowAt g.point g.act =
        headerReads (Place.binding g.act i) (Place.binding g.act top)
          (fun _ => g.act) (usedRefs fn [f.point.pos]) done exit := by
  obtain ⟨name, pos, two, member, homes⟩ := headerFrameParts m role phase
  refine ⟨name, pos, two, ?_⟩
  have atBody : code.base.source.fn? (m.statementFrame f).point.fn = some fn := by rw [name]; exact body
  have atInfo : posInfo fn (m.statementFrame f).point.pos = some pi := by rw [pos]; exact info
  have row := headerLocations (m.statementFrame f).act (noHeaderLaunch member two) member atBody two
    (by rw [name, pos]; exact loop) atInfo
  simpa only [homes, pos] using row

#print axioms statementHeader

/-- The actual node determines the table, the two endpoint accesses and
the preparation kinds. No row comparison on the original store is used. -/
theorem headerAtFrame {T K : Type} [DecidableEq T] {R : Realized (Started SiteCode) SourcePt T}
    {m : Machine SourcePt} {P : Type} {b q : Machine P} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {k : InOrder.Kept}
    {fn : SourceFn} {pi : PosInfo} {c : Ctx T} {a : AState T} {node : Node T}
    {x : SourceTypes T} {fns : Prog T K} {site : SourcePt → Option (String × Nat)}
    {n j : Nat} {kw : KeyWidths} {widths : List Nat}
    {u : StrandReach} {rest : Held → Held → Row P}
    (typed : SourceTyped x R.code.code R.tc R.pr R.prog R.nodeOf.node fns site)
    (point : R.nodeOf f.point = some (n,j)) (found : nodeAt? R.tc R.prog R.pr n j = some (c,a,node))
    (checks : StatementAttempts R m st f c a node)
    (role : f.point.caller = none ∨
      ∃ w, f.point.caller = some (.member w) ∧ R.code.code.hasMember w = true)
    (body : R.code.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : R.code.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    {ty : SourceTyping}
    (accepts : sourceRejections R.code.code.base.params R.code.code.base.source ty = [])
    (sitesFormed : SitesFormed R.code.code)
    (texts : ReaderTexts R.code.code.base.params R.code.code.base.source)
    (once : ty.SettlesAsRows R.code.code.base.params R.code.code.base.source)
    (run : OrderedFrame R.code R.env m s st f)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ loc h, q.store.get? loc = some h → h.counted)
    (held : ReferenceKinds.HeldSo c.body (x.runs n) q.store (m.statementFrame f).readAct)
    (expanded : expandBlocks (nodeTape sourceWidths c (x.runs n) a node) widths =
      some (nodeTape kw c (x.runs n) a node))
    (evs : node.evs = [.read (wholeOf (loopBinder pi.stmt f.point.pos)),
      .branch (wholeOf (hiddenName "upper" f.point.pos))])
    (straight : u.redirect = []) (live : (m.statementFrame f).act ∈ q.store.acts)
    (answers : RowAnswers R.tc u
      (.read (Place.binding (m.statementFrame f).act (loopBinder pi.stmt f.point.pos)) fun v =>
        .read (Place.binding (m.statementFrame f).act (hiddenName "upper" f.point.pos)) (rest v))
      (nodeTape kw c (x.runs n) a node) q.store) :
    RowAnswers R.tc st.reach (Code.rowAt R.code f.point f.act) (nodeTape kw c (x.runs n) a node) m.store ∧
    RowAnswers R.tc st.reach (Code.rowAt R.code f.point f.act)
      (nodeTape kw c (x.runs n) a (node.preparing (usedRefs fn [f.point.pos]))) m.store := by
  obtain ⟨plain, mapped⟩ := headerPlacesAtTop accepts sitesFormed texts once run
  have sites : R.code.code.sites.isEmpty = false := by
    unfold SiteCode.isLoop at loop
    cases h : R.code.code.sites with
    | nil => simp [h] at loop
    | cons => rfl
  have absent := noHeaderLaunch role phase
  obtain ⟨next, leave, physical⟩ := headerLocations f.act absent role body phase loop info
  obtain ⟨name, pos, two, done, exit, source⟩ := statementHeader (m := m) role body phase loop info
  have checked := typed.rows _ f.act _ _ _ _ _ point found
  have header := headerPlan x R.tc f.act absent role body phase loop info
  have cells : c.tc = R.tc := by
    obtain ⟨_, _, _, _, eq⟩ := nodeAt?_some found
    exact congrArg Ctx.tc eq
  have word := typed.sound.word
  rw [← cells] at checked header word answers ⊢
  have result := headerOnStatement (i := loopBinder pi.stmt f.point.pos)
    (top := hiddenName "upper" f.point.pos) (fn := fn) (next := next) (leave := leave)
    (done := done) (exit := exit) checks sites two
    (by rw [name, pos]; exact loop) (by rw [name]; exact body)
    (by simp [SiteCode.loopEnds, name, pos, body, info]) plain mapped view carry counts held
    word checked (by simpa only [name, pos, two, phase] using header) expanded evs
    (by rw [pos]; exact source) (by rw [pos]; exact physical) straight live answers
  rw [pos] at result
  exact result

#print axioms headerAtFrame

end Kernel.MemberEntry
