module

public import Whitefoot.ConcurrencyProof.MemberAccumulates
public import Whitefoot.SafetyProof.FirstOperands
public import Whitefoot.SafetyProof.MemberArguments

/-! # The first row of a member that marks a cell

A member's copy of a marked cell holds nothing until the member marks it. The
statement that gives the cell its constant has a row that writes the constant
and reads nothing. So the empty copy is never read there, and what the row
writes is the site's own mark. Both follow from the source statement and the
launch, with no premise on what the row does. -/

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

/-- An assignment of a constant moves no part of a binding. -/
theorem constantStays {prm : RowParams} {src : Source} {scope : List (String × String)} {s e : Tree}
    {x : String} {v : Owned} (assigns : wholeSet? s = some (x, e)) (constant : constant? prm src e = some v) :
    partMove? scope s = none := by
  obtain ⟨prod, _, _, _, _, found⟩ := Varied.wholeSet_some assigns
  have whole : ∀ a ∈ operandsOf e, movedPart? a = none := by
    unfold constant? at constant
    split at constant
    · rename_i t kids
      intro a mem
      simp only [operandsOf, kids, List.mem_singleton] at mem
      subst mem
      rfl
    · rename_i ck kids
      split at constant
      · rename_i args
        intro a mem
        simp [operandsOf, kids, args] at mem
      · cases constant
    · cases constant
  have one : rowExprs s = [e] := by simp [rowExprs, prod, found]
  have ended : endedOwners scope s = [] := by
    have none_ : ((operandsOf e).drop (updateOperands s)).filterMap movedPart? = [] :=
      List.filterMap_eq_nil_iff.mpr fun a mem => whole a (List.mem_of_mem_drop mem)
    unfold endedOwners
    rw [one, List.flatMap_cons, List.flatMap_nil, List.append_nil, none_] <;> rfl
  simp [partMove?, ended]

/-- The source assignment a member's marking statement is. -/
theorem markPoint {code : SiteCode} {u : MemberAt} {pt : SourcePt} {fn : SourceFn}
    {outer : List SoloMember} {m : SoloMember} {root : String} {v : Owned}
    (plain : code.siteAt pt = none) (role : pt.caller = some (.member u)) (member : code.hasMember u = true)
    (zero : pt.phase = 0) (found : code.base.source.fn? pt.fn = some fn)
    (assigned : ((MemberCtx.of code.base.params code.base.source fn outer m).stmt? pt.pos).bind
      ((MemberCtx.of code.base.params code.base.source fn outer m).markAt pt.pos) = some (root, v)) :
    ∃ pi name e, Varied.SetPoint code u pt fn pi name e ∧ pi.scope.lookup name = some root ∧
      constant? code.base.params code.base.source e = some v := by
  obtain ⟨n, stmt, mark⟩ := Option.bind_eq_some_iff.mp assigned
  unfold MemberCtx.markAt at mark
  obtain ⟨⟨name, e⟩, assigns, named⟩ := Option.bind_eq_some_iff.mp mark
  obtain ⟨r, scope, typed⟩ := Option.bind_eq_some_iff.mp named
  obtain ⟨_, _, value⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, constant, pair⟩ := Option.map_eq_some_iff.mp value
  cases pair
  have constant : constant? code.base.params code.base.source e = some v := constant
  have scope : (scopeAt fn pt.pos).lookup name = some root := scope
  have there : (stmtAt fn.body pt.pos).map (·.stmt) = some n := stmt
  obtain ⟨s, stands, rfl⟩ := Option.map_eq_some_iff.mp there
  obtain ⟨pi, info, same, names⟩ : ∃ pi, posInfo fn pt.pos = some pi ∧ pi.stmt = s.stmt ∧
      pi.scope = scopeAt fn pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have assigns : wholeSet? pi.stmt = some (name, e) := by
    rw [same]
    exact assigns
  exact ⟨pi, name, e, ⟨plain, role, member, zero, found, info, assigns, constantStays assigns constant⟩,
    by rw [names]; exact scope, constant⟩

/-- The cuts of a row that is one write: before it, and after it. -/
theorem writeCuts {r : StrandReach} {p : Place} {v : Held} {last row : Row SourcePt} {s t : Store}
    {events : List RowEvent}
    (ends : (∃ why, last = .outside why) ∨ ∃ ctl, last = .finish ctl)
    (path : RowPrefix r (.write p v last) s row t events) :
    (row = .write p v last ∧ t = s ∧ events = []) ∨
      (row = last ∧ t.get? (p.redirectBy r.redirect) = some v) := by
  induction path with
  | entry => exact .inl ⟨rfl, rfl, rfl⟩
  | step _ move ih =>
    rcases ih with ⟨before, _, _⟩ | ⟨after, _⟩
    · rw [before] at move
      cases move with
      | write at_ _ put =>
        subst at_
        exact .inr ⟨rfl, StateProof.get?_put_self put⟩
    · rw [after] at move
      rcases ends with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at move <;> cases move

/-- The first row of a member of a run that marks a cell, at every cut. Before
its one access the copy is empty and the row is about to write the site's
mark. After it the copy holds the mark. The row never reads the copy. -/
theorem statementMarkRow {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (run : site.form = .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {member : MemberAt} (inside : f.point.inside = some member)
    (nested : code.code.siteAt f.point = none)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.code.base.params code.code.base.source fn site.outer
                  (.statement site.first f.point.pos)
                (c.stmt? f.point.pos).bind (c.markAt f.point.pos) = some (x.root, w))
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events) :
    (∃ why, row = .outside why) ∨ ∃ last,
      ((∃ why, last = .outside why) ∨ ∃ ctl, last = .finish ctl ∧ Varied.Transfers ctl) ∧
      ((row = .write (Place.binding (member.home f.act x.root) x.root) (.owned v) last ∧
          t = (ms (j+1)).store ∧ events = [] ∧ t.get? (copyPlace (y,0) i) = none) ∨
        (row = last ∧ t.get? (copyPlace (y,0) i) = some (.owned v))) := by
  have atFirst : RowPrefix child.reach (Code.rowAt code.code f.point f.act) (ms (j+1)).store row t events := path
  obtain ⟨selected, here⟩ := statementSolo L batch lookup top atSite run found
  obtain ⟨same, zero, role⟩ : f.point.fn = site.fn ∧ f.point.phase = 0 ∧
      f.point.caller = some (.member member) := by
    obtain ⟨actual, _, _, _, _, group | loop⟩ := indexedEntry L batch lookup top atSite
    · obtain ⟨pos, _, _, _, made⟩ := group
      obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := RowReasons.siteMember_entry made
      · cases inside.symm.trans (congrArg SourcePt.inside entry)
      · have under : pos.isPrefixOf pos = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
        have entry : f.point = (runMember site.fn actual g.point.inside g.act pos pi
          (g.point.refs.map (·.1))).next { fn := site.fn, pos } := entry
        have own := (congrArg SourcePt.inside entry).symm.trans inside
        rw [DescribeProof.MemberStacks.next_inside] at own
        rw [Option.some.inj own] at entry
        have region : member.region = pos := (congrArg MemberAt.region (Option.some.inj own)).symm
        have name : member.fn = site.fn := (congrArg MemberAt.fn (Option.some.inj own)).symm
        rw [entry]
        simp [MemberAt.next, region, under, name]
    · exact (loop.1 run).elim
  cases active : code.code.hasMember member with
  | false =>
    have stops : ∃ why, (Code.rowAt code.code f.point f.act : Row SourcePt) = .outside why := by
      show ∃ why, code.code.rowAt f.point f.act = .outside why
      simp [SiteCode.rowAt, nested, role, active, sourceRowOf, sourceRowWith]
    obtain ⟨why, stops⟩ := stops
    rw [stops] at atFirst
    exact .inl ⟨why, (outsidePrefix atFirst).1⟩
  | true =>
    have solo := List.mem_of_getElem? selected
    have value := (markingAt (act := f.act) atSite same found solo here listed how assigned).1
    subst w
    obtain ⟨_, _, _, point, scope, constant⟩ :=
      markPoint nested role active zero (by rw [same]; exact found) assigned
    obtain ⟨last, begins, ends⟩ := point.marksRow (act := f.act) scope constant
      (marksAt atSite same found solo here listed assigned)
    have home : member.place f.act (.binding f.act x.root) =
        Place.binding (member.home f.act x.root) x.root := by simp [MemberAt.place, Place.binding]
    rw [begins, home] at atFirst
    have hit : (Place.binding (member.home f.act x.root) x.root).redirectBy child.reach.redirect =
        copyPlace (y,0) i := by
      obtain ⟨n, stmt, mark⟩ := Option.bind_eq_some_iff.mp assigned
      unfold MemberCtx.markAt at mark
      obtain ⟨⟨name, _⟩, _, named⟩ := Option.bind_eq_some_iff.mp mark
      obtain ⟨r, visible, typed⟩ := Option.bind_eq_some_iff.mp named
      obtain ⟨_, _, given⟩ := Option.bind_eq_some_iff.mp typed
      obtain ⟨_, _, pair⟩ := Option.map_eq_some_iff.mp given
      cases pair
      obtain ⟨seen, shared⟩ := statementCellName L batch lookup top atSite run found inside visible plain
      exact (launchedCellHome L batch lookup top atSite inside listed seen shared).2
    have cuts := writeCuts (ends.imp_right fun ⟨ctl, eq, _⟩ => ⟨ctl, eq⟩) atFirst
    rw [hit] at cuts
    refine .inr ⟨last, ends, ?_⟩
    rcases cuts with ⟨before, store, empty⟩ | after
    · refine .inl ⟨before, store, empty, ?_⟩
      rw [before] at path
      rw [store]
      exact (statementMark L batch lookup top atSite run found inside listed plain how assigned path).2.2.1
    · exact .inr after

#print axioms constantStays
#print axioms statementMarkRow
end Kernel.MemberEntry
