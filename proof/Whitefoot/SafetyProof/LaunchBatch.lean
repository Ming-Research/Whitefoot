module

public import Whitefoot.SafetyProof.LaunchResources
public import Whitefoot.CallProof.MemberRedirect
public import Whitefoot.OwnProofs.StrandLocal

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {P C : Type} [Code C P] {c : C} {env : Env} {u b : Machine P}
  {st : Strand P} {g : Frame P} {fs : List (Frame P)} {es : Launch.Entries P}
  {cs : List Cell} {q : P}

structure Prior (m : Machine P) : Prop where
  plain : StorePlain m.store
  live : StoredHandlesLive m
  counted : HandlesCountedIn m

/-- The entire batch, including siblings that have not yet taken a step. -/
structure Batch (u b : Machine P) (st : Strand P) (g : Frame P) (es : Launch.Entries P)
    (cs : List Cell) (q : P) : Prop where
  installed : Launch.Installed u b g.origin true es (Launch.copies cs) u.store
  parent : b.strand? st.id = some { Launch.tick st with
    mode := .joining (Launch.column (Launch.childId g.origin) (u.counts g.origin).started es) cs q }
  children : ∀ i e, es[i]? = some e →
    let d := (u.counts g.origin).started + i
    u.strand? (g.origin ++ [d]) = none ∧
    b.strand? (g.origin ++ [d]) = some (Launch.childStrand st.id g.origin cs st.reach d e)
  bindings : ∀ i e, es[i]? = some e → ∀ name,
    let a : ActId := (g.origin ++ [(u.counts g.origin).started + i], 0)
    b.store.root? (.binding a name) = (bindArgs {} a (e.2 ++ Launch.copies cs)).root? (.binding a name)
  copies : ∀ i e, es[i]? = some e → ∀ j cl, cs[j]? = some cl →
    b.store.root? (copyPlace (g.origin ++ [(u.counts g.origin).started + i], 0) j).root = cl.initialCopy
  objects : b.objects = u.objects
  running : b.ended = none
  stored : ∀ o, (storeHandles b.store).count o = (storeHandles u.store).count o
  held : ∀ o, handlesHeld b o = handlesHeld u o
  resources : Prior b

theorem batchOfRow (reach : Reaches c env (Machine.start c) u)
    (row : Launch.Running c env u st g fs u.store [] (.overlap es cs q))
    (choice : env.overlap g.origin (u.counts g.origin).sites = true)
    (step : stepBy c env u st.id = some b)
    (prior : Prior u) (extra : ∀ x ∈ Launch.copies cs, CleanArgs x)
    (args : ∀ e ∈ es, ∀ x ∈ e.2, x.1.startsWith copyPrefix = false ∧ CleanArgs x) :
    Batch u b st g es cs q := by
  have ok := Launch.reachedValid reach
  have left := Launch.takenExact row choice step
  have present := List.mem_of_find?_eq_some row.lookup
  have parent := left.parentAt present rfl
  obtain ⟨installed, _, children⟩ := Launch.takenLaunch ok row choice step parent rfl
  have fresh := fun {z} hz => (Launch.takenChildren ok row choice step parent rfl (z := z) hz).1
  have empty : ∀ i, (u.counts g.origin).started ≤ i → ∀ name,
      u.store.root? (.binding (g.origin ++ [i], 0) name) = none := by
    intro i le name
    cases h : u.store.root? (.binding (g.origin ++ [i], 0) name) with
    | none => rfl
    | some v => exact (row.apart ok (ok.roots _ _ (StrandLocal.mem_of_root? h)) le name rfl).elim
  let base := Launch.prepare u st.id g.origin u.store []
  let site := ((u.afterRow st.id u.store []).counts g.origin).sites
  let out := (startMembers base st.id g.origin site cs st.reach 0 es).1
  have start : (base.counts g.origin).started = (u.counts g.origin).started :=
    by
      have same := congrArg Counts.started (Launch.preparedCount u st.id g.origin u.store [])
      exact same
  have store : base.store = u.store := Machine.afterRow_store u st.id u.store []
  have unchanged : base.objects = u.objects ∧ base.ended = u.ended := by
    unfold base Launch.prepare Launch.incrementSite Machine.afterRow
    unfold Machine.emit
    split <;> exact ⟨rfl, rfl⟩
  have eq : b.store = out.store ∧ b.objects = out.objects ∧ b.ended = out.ended := by
    rw [Launch.takenCommit row choice step]
    exact ⟨rfl, rfl, rfl⟩
  have before : ∀ i, (base.counts g.origin).started ≤ i → ∀ name,
      base.store.root? (.binding (g.origin ++ [i], 0) name) = none := by
    rw [start, store]
    exact empty
  have saved (o : ObjId) := batchStore st.id g.origin site cs st.reach extra o es base 0
    (fun e he x hx => (args e he x hx).2) (by rw [store]; exact prior.plain)
    (by rw [store]; exact (reachableWellFormed C P c env u reach).2.1) before
  have sample := saved ([], 0)
  have objects := eq.2.1.trans (sample.2.2.1.trans unchanged.1)
  have running := eq.2.2.trans (sample.2.2.2.trans (unchanged.2.trans row.live))
  have stored (o : ObjId) : (storeHandles b.store).count o = (storeHandles u.store).count o := by
    rw [eq.1]
    exact (saved o).2.1.trans (by rw [store])
  have held (o : ObjId) : handlesHeld b o = handlesHeld u o := by
    rw [BesideObjects.held_open running, BesideObjects.held_open row.live, stored, left.strands]
    have nd := strandIds_nodup (reach.tail (s := .strand st.id) step)
    rw [left.strands] at nd
    refine congrArg (_ + ·) (batchHands (cs := cs) (q := q) (es := es) (z := g.origin)
      (d := (u.counts g.origin).started) present row.mode ?_ o nd)
    intro t ht hin
    obtain ⟨j, _, _, name⟩ := Launch.columnMem hin
    have used := (ok.strands t ht).1
    rw [name] at used
    exact Launch.Used.fresh (m := u) (o := g.origin) (Nat.le_add_right _ j) used
  refine ⟨installed, parent, ?_, ?_, ?_, objects, running, stored, held,
    ⟨by rw [eq.1]; exact sample.1, ?_, ?_⟩⟩
  · intro i e he
    exact ⟨fresh (List.mem_of_getElem? (Launch.columnAt (Launch.childId g.origin) _ he)), children i e he⟩
  · intro i e he name
    obtain ⟨v, batch, _, _, same⟩ := left.batch
    have h := batch.args i e he name
    dsimp only at h
    have got := h (before _ (Nat.le_add_right _ _) _)
    dsimp only
    rw [same, ← start]
    exact got
  · intro i e he j cl hj
    rw [eq.1, ← start]
    exact Launch.startedCopy base st.id g.origin site cs st.reach 0 es he
      (fun x hx => (args e (List.mem_of_getElem? he) x hx).1) (before _ (Nat.le_add_right _ _)) hj
  · intro x hx o ho
    have pos : 0 < (storeHandles b.store).count o :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨x, hx, ho⟩)
    rw [stored] at pos
    obtain ⟨a, ha, has⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
    unfold Machine.obj?
    rw [objects]
    exact prior.live a ha o has
  · intro o ob found live
    rw [held]
    unfold Machine.obj? at found
    rw [objects] at found
    exact prior.counted o ob found live

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem refNoWork {h : Held} (ref : h.targets.isSome = true) : h.releaseWork = false := by
  cases h <;> first | rfl | simp [Held.targets] at ref

theorem argNoWork {prm : RowParams} {src : Source} {s : SourceSite} {pt : SourcePt}
    {act : ActId} {es : Launch.Entries SourcePt} (made : s.Launches prm src pt act es)
    (e : SourcePt × Launch.Args) (mem : e ∈ es) (x : String × Held) (hx : x ∈ e.2) :
    x.2.releaseWork = false := by
  obtain ⟨f, _, made⟩ := made
  cases form : s.form with
  | run =>
    simp only [form] at made
    obtain ⟨_, _, h⟩ := SourceCopies.mapM_ok_mem made e mem
    exact refNoWork (siteMember_refs (SourcePt.refs_isRef _) h x hx)
  | loop | certified =>
    simp only [form] at made
    obtain ⟨pi, _, each⟩ := made
    obtain ⟨_, eq⟩ := each e mem
    rw [eq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
    · exact refNoWork (pt.refs_isRef x hx)

private theorem refFree {h : Held} (ref : h.targets.isSome = true) : h.handleList = [] :=
  HandleCount.no_held_handles (refNoWork ref)

private theorem argFree {prm : RowParams} {src : Source} {s : SourceSite} {pt : SourcePt}
    {act : ActId} {es : Launch.Entries SourcePt} (made : s.Launches prm src pt act es)
    (e : SourcePt × Launch.Args) (mem : e ∈ es) (x : String × Held) (hx : x ∈ e.2) :
    x.2.handleList = [] :=
  HandleCount.no_held_handles (argNoWork made e mem x hx)

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
  {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

structure SourceBatch (code : Started SiteCode) (u b : Machine SourcePt) (st : Strand SourcePt)
    (g : Frame SourcePt) (es : Launch.Entries SourcePt) (cs : List Cell) (q : SourcePt) : Prop where
  source : ∃ site, code.code.siteAt g.point = some site ∧
    site.Launches code.code.base.params code.code.base.source g.point g.act es ∧
    cs = site.launchCells code.code.base.params code.code.base.source g.point g.act ∧
    (Code.rowAt code.code g.point g.act : Row SourcePt) = .finish (.overlap es cs q)
  batch : Batch u b st g es cs q
  initial : ∀ cl ∈ cs, cl.initialCopy = cl.family.initialCopy
  names : ∀ z, CopyNamesApart code b z

theorem sourceBatch (L : MemberLaunch code env ms p j st g es cs q y k)
    (names : ReaderNames code.code.base.params code.code.base.source) (prior : Prior (ms j)) :
    SourceBatch code (ms j) (ms (j+1)) st g es cs q := by
  obtain ⟨fs, store, evs, ready⟩ := L.running
  have row := ready.row
  have src := SiteCode.launch_row (c := code.code) row
  obtain ⟨site, here, made, cells, finish⟩ := src
  change execRow st.reach (Code.rowAt code.code g.point g.act) (ms j).store [] = _ at row
  rw [finish] at row
  change RowResult.ok (ms j).store [] (.overlap es cs q) = _ at row
  cases row
  have initial (cl : Cell) (mem : cl ∈ cs) : cl.initialCopy = cl.family.initialCopy := by
    rw [Cell.initialCopy, (L.binding_cell mem).2]
  have extra : ∀ x ∈ Launch.copies cs, CleanArgs x := by
    intro x hx
    obtain ⟨⟨i, cl⟩, listed, h⟩ := List.mem_filterMap.mp hx
    change cl.initialCopy.map (fun v => (copyName i, v)) = some x at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have mem := (List.of_mem_zip listed).2
    have safe : cl.family.MakesNoHandle := by
      rw [cells] at mem
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp mem
      exact SourceCellHandles.cell hx
    rw [initial cl mem] at hv
    cases eq : cl.family with
    | mark _ => rw [eq] at hv; cases hv
    | op identity _ =>
      rw [eq] at hv safe
      cases hv
      exact ⟨owned_plain _, safe.1⟩
  have check := (SiteCode.rowAt_plain (c := code.code) names g.point g.act).checked
    _ _ _ _ _ prior.plain (by simp) ready.row
  have args : ∀ e ∈ es, ∀ x ∈ e.2, x.1.startsWith copyPrefix = false ∧ CleanArgs x := by
    intro e he x hx
    have outside := check.2.2.2.1
    simp only [Control.outsideCopies, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at outside
    refine ⟨outside.2 e he x hx, check.2.2.2.2.2 _ ?_, argFree made e he x hx⟩
    exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have batch := batchOfRow L.begins.begins.running.1 ready L.choice L.begins.begins.step prior extra args
  refine ⟨⟨site, here, made, cells, finish⟩, batch, initial, ?_⟩
  intro z t f _ _ _ _ _ _ _ _ success
  exact ((SiteCode.rowAt_plain (c := code.code) names f.point f.act).checked
    _ _ _ _ _ batch.resources.plain (by simp) success).1

end Kernel.MemberEntry
