module

public import Whitefoot.SafetyProof.HeaderAttempts
public import Whitefoot.OwnProofs.NodeAcceptance

/-! # A counted header on the physical and statement frames -/

@[expose] public section

namespace Kernel.MemberEntry

/-- Locate the actual top frame in the exchanges. Filtering waiting
frames of the same base never filters the top frame itself. -/
theorem headerPlacesAtTop {C : Type} [Code C SourcePt] {code : C} {env : Env}
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame code env m s st f)
    (straight : st.reach.redirect = [])
    (outside : f.point.inside = none → ∀ y ∈ m.running, ∀ x,
      f.act ≠ y.2.base ∧ f.act ≠ y.2.home y.1 x)
    (apart : m.running.Pairwise fun a b => a.2.ApartFrom a.1 b)
    (x : String) :
    (holderRead st.reach (homeIn f.point.inside f.act) x).place.renamed
      (viewNames m.running) = Place.binding (m.statementFrame f).act x := by
  cases inside : f.point.inside with
  | none =>
    have fixed (xs : List (ActId × MemberAt))
        (away : ∀ y ∈ xs, ∀ n, f.act ≠ y.2.base ∧ f.act ≠ y.2.home y.1 n) :
        viewNames xs (.binding f.act x) = .binding f.act x := by
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        obtain ⟨a, w⟩ := y
        obtain ⟨base, home⟩ := away (a, w) List.mem_cons_self x
        change f.act ≠ w.base at base
        change f.act ≠ w.home a x at home
        show viewNames ys (w.exchange a (.binding f.act x)) = _
        simp only [MemberAt.exchange, swapOwner, base, home, ↓reduceIte]
        exact ih (fun z hz => away z (List.mem_cons_of_mem _ hz))
    rw [holderRead, straight]
    have act : (m.statementFrame f).act = f.act := by
      simp [Machine.statementFrame, Frame.asStatement, inside]
    rw [act]
    exact congrArg (fun root => Place.mk root []) (fixed m.running (outside inside))
  | some w =>
    obtain ⟨_, _, found, _, _, rest, stack⟩ := run
    have mem : (f.act, w) ∈ m.running := by
      unfold Machine.running
      refine List.mem_flatMap.mpr ⟨st, List.mem_of_find?_eq_some found, ?_⟩
      rw [stack, runningMembers, inside]
      exact List.mem_cons_self
    obtain ⟨xs, ys, eq⟩ := List.append_of_mem mem
    rw [eq] at apart
    obtain ⟨_, tail, across⟩ := List.pairwise_append.mp apart
    have act : (m.statementFrame f).act = w.base := by
      simp [Machine.statementFrame, Frame.asStatement, inside]
    rw [act]
    refine memberHeaderPlaces eq ?_ straight x
    intro y hy
    rcases List.mem_append.mp hy with before | after
    · intro n
      obtain ⟨bb, bh, hb, hh⟩ := across y before (f.act, w) List.mem_cons_self n
      exact ⟨Ne.symm bb, Ne.symm hb, Ne.symm bh, Ne.symm hh⟩
    · exact (List.pairwise_cons.mp tail).1 y after

#print axioms headerPlacesAtTop

private theorem noHeaderLaunch {code : SiteCode} {pt : SourcePt}
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (phase : pt.phase = 2) : code.siteAt pt = none := by
  apply List.find?_eq_none.mpr
  intro site _
  rcases role with plain | ⟨w, member, _⟩
  · cases site.form <;> simp [plain, phase]
  · cases site.form <;> simp [member, phase]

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
  let g := m.statementFrame f
  have parts : g.point.fn = f.point.fn ∧ g.point.pos = f.point.pos ∧
      g.point.phase = 2 ∧ (g.point.caller = none ∨
        ∃ w, g.point.caller = some (.member w) ∧ code.hasMember w = true) ∧
      homeIn g.point.inside g.act = (fun _ => g.act) := by
    rcases role with plain | ⟨w, member, has⟩
    · have same : g.point = f.point := by
        simp [g, Machine.statementFrame, SourcePt.atSite, plain]
      rw [same]
      exact ⟨rfl, rfl, phase, .inl plain, by rw [SourcePt.inside, plain]; rfl⟩
    · have same : g.point = { f.point with caller := some (.member w.atSite) } := by
        simp [g, Machine.statementFrame, SourcePt.atSite, member]
      rw [same]
      exact ⟨rfl, rfl, phase, .inr ⟨w.atSite, rfl, has⟩, rfl⟩
  obtain ⟨name, pos, two, member, homes⟩ := parts
  refine ⟨name, pos, two, ?_⟩
  have atBody : code.base.source.fn? g.point.fn = some fn := by rw [name]; exact body
  have atInfo : posInfo fn g.point.pos = some pi := by rw [pos]; exact info
  have row := headerLocations g.act (noHeaderLaunch member two) member atBody two
    (by rw [name, pos]; exact loop) atInfo
  simpa only [homes, pos] using row

#print axioms statementHeader

/-- The actual node determines the table, the two endpoint accesses and
the preparation kinds. No row comparison on the original store is used. -/
theorem headerAtFrame {T K : Type} [DecidableEq T] {R : Realized (Started SiteCode) SourcePt T}
    {m b q : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {k : InOrder.Kept}
    {fn : SourceFn} {pi : PosInfo} {c : Ctx T} {a : AState T} {node : Node T}
    {x : SourceTypes T} {fns : Prog T K} {site : SourcePt → Option (String × Nat)}
    {n j : Nat} {kw : KeyWidths} {widths : List Nat}
    {u : StrandReach} {rest : Held → Held → Row SourcePt}
    (typed : SourceTyped x R.code.code R.tc R.pr R.prog R.nodeOf.node fns site)
    (point : R.nodeOf f.point = some (n,j)) (found : nodeAt? R.tc R.prog R.pr n j = some (c,a,node))
    (checks : StatementAttempts R m st f c a node)
    (role : f.point.caller = none ∨
      ∃ w, f.point.caller = some (.member w) ∧ R.code.code.hasMember w = true)
    (body : R.code.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : R.code.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (plain : st.reach.redirect = [])
    (run : RunningFrame R.code R.env m s st f)
    (outside : f.point.inside = none → ∀ y ∈ m.running, ∀ x,
      f.act ≠ y.2.base ∧ f.act ≠ y.2.home y.1 x)
    (apart : m.running.Pairwise fun a b => a.2.ApartFrom a.1 b)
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
  have mapped := headerPlacesAtTop run plain outside apart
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
