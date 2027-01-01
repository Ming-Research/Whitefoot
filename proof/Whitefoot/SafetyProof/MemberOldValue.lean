module

public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.SafetyProof.MemberOperands
public import Whitefoot.CellStatements

@[expose] public section


namespace Kernel.MemberEntry

/-- A forbidden use of a saved value adds a read with onlyOld false,
even if the use no longer mentions the original binding. -/
private theorem noMisuse (x : MemberCtx) (bindings : x.through = false)
    (distinct : x.cells.Nodup) {i : Nat} (listed : i < x.cells.length)
    (all : ∀ a ∈ x.view.accesses, a.use.cell? = some i → a.use.accumulates = true)
    (p : SPos) (here : p ∈ x.member.positions x.f) (t : Tree) (stmt : x.stmt? p = some t) :
    x.misuses p t i = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have mem : x.otherRead x.cells[i] ∈ x.view.accesses := by
    refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, here, ?_⟩))
    rw [MemberCtx.statementAccesses, stmt]
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(x.cells[i], i),
      List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem listed), bad⟩, rfl⟩))))
  have least : x.cells.findIdx? (· == x.cells[i]) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨listed, beq_self_eq_true _, fun j lt => ?_⟩
    intro same
    exact List.pairwise_iff_getElem.mp distinct j i _ listed lt (beq_iff_eq.mp same)
  have cell : x.cellOf (x.cellPlace x.cells[i]) = some i := by
    unfold MemberCtx.cellOf MemberCtx.cellPlace MemberCtx.cellRoot
    simp only [bindings, Bool.false_eq_true, ite_false]
    exact least
  have use : (x.otherRead x.cells[i]).use = .cellRead i false := by
    show ((x.cellOf (x.cellPlace x.cells[i])).map fun j => MemberCtx.otherUse j Use.read).getD Use.read = _
    rw [cell]
    rfl
  have yes := all _ mem (by rw [use]; rfl)
  rw [use] at yes
  cases yes

theorem oldRead {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    {i : Nat} (listed : i < (s.cells prm src).length)
    {p : SPos} (here : p ∈ m.positions f) {a : FootAccess SitePlace} {old : Bool}
    (read : a ∈ (s.ctx prm src f m).statementAccesses p) (use : a.use = .cellRead i old) :
    old = true ∧ ∀ q ∈ m.positions f, ∀ t, (s.ctx prm src f m).stmt? q = some t →
      (s.ctx prm src f m).misuses q t i = false := by
  have all := sitesOf_accumulates site fn member listed
  have ok := all a (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, here, read⟩))) (by rw [use]; rfl)
  rw [use] at ok
  exact ⟨ok, noMisuse (s.ctx prm src f m) rfl (s.cells_distinct prm src)
    (by show i < ((s.cells prm src).map (·.root)).length; rw [List.length_map]; exact listed) all⟩

#print axioms oldRead

open CallProof

/-- The first matching copy is the cell of the statement's read. A
loop uses its single static view for every dynamic member number. -/
theorem firstOld {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {dest : Place} {next : Held → Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) s events)
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)
    {i : Nat} {identity : Owned} {combine : Owned → Owned → Owned}
    (cell : cs[i]? = some ⟨dest,.op identity combine,none⟩)
    (hit : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i))
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (derived : site ∈ sitesOf code.code.base.params code.code.base.source)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    {read : FootAccess SitePlace} {old : Bool}
    (told : read ∈ code.code.tells (site.ctx code.code.base.params code.code.base.source fn m) f.point)
    (kind : read.use = .cellRead i old) :
    s.get? (child.reached dest) = some (.owned identity) ∧
    ({kind := .read, place := child.reached dest} : Access).admitted child.reach.holding = true ∧
    old = true ∧ ∀ pos ∈ m.positions fn, ∀ t,
      (site.ctx code.code.base.params code.code.base.source fn m).stmt? pos = some t →
      (site.ctx code.code.base.params code.code.base.source fn m).misuses pos t i = false := by
  obtain ⟨n,cl,atCell,_,dst,_,_,get⟩ := firstHit L batch lookup path dest kept hit
  have eq : i = n := Segments.copyRoot_inj (congrArg Place.root dst)
  subst n
  have cellEq := Option.some.inj (atCell.symm.trans cell)
  subst cl
  have below : (dest : CellPlaces).below dest = some [] := by
    simp [CellPlaces.below, ov_covers_refl]
  rw [below] at get
  refine ⟨get, firstAdmission L lookup ⟨.read,dest,false,false,[]⟩ ?_, ?_⟩
  · intro miss
    exact absurd (miss.symm.trans hit) (by simp)
  · obtain ⟨actual,here,_,cells,_⟩ := batch.source
    have same := Option.some.inj (here.symm.trans atSite)
    subst actual
    have listed := (List.getElem?_eq_some_iff.mp cell).1
    rw [cells, SourceSite.launchCells, List.length_map] at listed
    have point := (firstFrame (f := f) L batch lookup (by rw [top]; rfl)).1
    rw [point] at told
    obtain ⟨pos,position,readAt,_⟩ := SiteCode.tells_accesses told
    exact oldRead derived found (List.mem_of_getElem? member) listed position readAt kind

#print axioms firstOld

end Kernel.MemberEntry

namespace Kernel.MemberEntry

variable {c : MemberCtx} {i : Nat} {p : SPos} {σ : HeldState}

/-- Invert the two operand orders of the recognized operation. -/
private theorem rowOperands {e : Tree} {r : MemberCtx.RowOver} (found : c.rowOver? i σ p e = some r) :
    c.atomHolds i σ p r.value = some .old ∧ c.independent i σ p r.operand = true := by
  unfold MemberCtx.rowOver? at found
  obtain ⟨⟨op,l,h⟩,_,result⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at result
  split at result
  · split at result
    · contradiction
    · split at result
      · rename_i test
        cases result
        exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1, (Bool.and_eq_true_iff.mp test).2⟩
      · split at result
        · rename_i test
          cases result
          exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1, (Bool.and_eq_true_iff.mp test).2⟩
        · contradiction
  · contradiction

theorem oldExpression {t e : Tree} {r : SRoot}
    (checked : c.misuses p t i = false) (state : c.stateAt i p = some σ)
    (assign : c.assigned? p t = some (r,e)) (depends : c.independent i σ p e = false)
    (compound : ∀ ks, e.kids ≠ [.node "atom" ks]) :
    ∃ row, c.rowOver? i σ p e = some row ∧ c.atomHolds i σ p row.value = some .old ∧
      c.independent i σ p row.operand = true := by
  cases found : c.rowOver? i σ p e with
  | some row => exact ⟨row, rfl, rowOperands found⟩
  | none =>
    have missing : c.valueAt i σ p e = none := by
      unfold MemberCtx.valueAt
      rw [ite_eq_right (by simp [depends])]
      split
      · rename_i ks eq
        exact absurd eq (compound ks)
      · rw [found]; rfl
    simp [MemberCtx.misuses, state, assign, missing] at checked

private theorem spoiled {x : String}
    (other : ∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e)) :
    ∀ v, (x,v) ∈ c.after i true p σ → v = .varied := by
  intro v
  have base : ∀ l : HeldState, (∀ a ∈ l, a.2 = .varied) →
      ∀ filter : String × CellValue → Bool, (x,v) ∈ l.filter filter → v = .varied :=
    fun _ all _ mem => all _ (List.mem_filter.mp mem).1
  have all : ∀ a ∈ σ.spoil, a.2 = .varied := by
    intro a mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  simp only [MemberCtx.after, ite_true]
  split
  · rename_i y e assigned
    have ne : x ≠ y := by rintro rfl; exact other e assigned
    split
    · unfold HeldState.put
      split
      · exact fun mem => base _ all _ (List.mem_filter.mp mem).1
      · intro mem
        rcases List.mem_cons.mp mem with eq | rest
        · exact absurd (Prod.mk.inj eq).1 ne
        · exact base _ all _ (List.mem_filter.mp rest).1
    · exact base _ all _
  · exact base _ all _

theorem spoiledAtNext {q : SPos} {states : HeldStates} {x : String} {edge : Option (SPos × Nat)}
    (checked : c.holdsAlong i states = true) (atP : states.lookup p = some σ)
    (written : c.writesCell i p = true) (temp : x ∈ c.kept)
    (other : ∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e))
    (go : edge ∈ c.goesTo p) (arrive : c.reaches edge = some (some q)) :
    ∃ τ, states.lookup q = some τ ∧ τ.held x ≠ .old ∧ ∀ how, τ.held x ≠ .result how := by
  unfold MemberCtx.holdsAlong at checked
  have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (p,σ) (DescribeProof.Opening.mem_of_lookup atP)
  simp only [atP, bne_self_eq_false, Bool.false_or] at step
  have next := List.all_eq_true.mp step edge go
  simp only [arrive, Option.bind_some, written] at next
  obtain ⟨τ,found,kept⟩ := (Option.any_eq_true _ _).mp next
  refine ⟨τ,found,?_⟩
  have status := List.all_eq_true.mp kept x temp
  simp only [Bool.or_eq_true, beq_iff_eq] at status
  rcases status with eq | eq
  · rw [eq, HeldState.held]
    cases read : (c.after i true p σ).lookup x with
    | none => simp
    | some v =>
      have bad := spoiled (i := i) (σ := σ) other v (DescribeProof.Opening.mem_of_lookup read)
      simp [bad]
  · simp [eq]

#print axioms oldExpression
#print axioms spoiledAtNext

end Kernel.MemberEntry

namespace Kernel.MemberEntry

variable {c : MemberCtx} {i : Nat} {p : SPos} {t e : Tree} {x : String}

/-- Without a taking use of this very cell, the original unclassified
read survives every pass over the statement's accesses. -/
private theorem stillPlain {a : FootAccess SitePlace} (kind : a.use = .cellRead i false)
    (xs : List MemberCtx.Accumulation)
    (absent : ∀ b ∈ xs, i = b.cell → b.taken ≠ true)
    {l : List (FootAccess SitePlace)} (mem : a ∈ l) :
    a ∈ xs.foldl (fun acc b => acc.map b.tell) l := by
  induction xs generalizing l with
  | nil => exact mem
  | cons b bs ih =>
    apply ih (fun d hd => absent d (List.mem_cons_of_mem _ hd))
    refine List.mem_map.mpr ⟨a, mem, ?_⟩
    have no : ¬ (i == b.cell && b.taken) = true := by
      intro yes
      obtain ⟨same, taken⟩ := Bool.and_eq_true_iff.mp yes
      exact absent b (by simp) (beq_iff_eq.mp same) taken
    simp only [MemberCtx.Accumulation.tell, kind, ite_eq_right no]

private theorem savedTaken (save : c.assigned? p t = some (.binding x,e))
    (other : c.isCell (.binding x) ≠ some i)
    {b : MemberCtx.Accumulation} (mem : b ∈ c.accumulates p t)
    (same : i = b.cell) (taken : b.taken = true) :
    x ∈ c.kept ∧ c.valueTaken i p = true ∧
      ∃ σ, c.stateAt i p = some σ ∧
        (c.valueAt i σ p e = some .old ∨ ∃ how, c.valueAt i σ p e = some (.result how)) := by
  obtain ⟨j, _, found⟩ := List.mem_filterMap.mp mem
  unfold MemberCtx.accumulatesCell at found
  obtain ⟨σ, state, found⟩ := Option.bind_eq_some_iff.mp found
  simp only [save, Option.bind_some] at found
  split at found
  · rename_i target
    have eq : b.cell = j := by
      split at found
      · contradiction
      · split at found
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
          rfl
        · cases found
          rfl
        · contradiction
    exact absurd ((beq_iff_eq.mp target).trans (congrArg some (same.trans eq).symm)) other
  · cases value : c.valueAt j σ p e with
    | none => simp [value] at found
    | some v =>
      cases v with
      | clean | varied => simp [value] at found
      | old | result =>
        simp only [value] at found
        split at found
        · rename_i kept
          cases found
          change i = j at same
          subst i
          refine ⟨List.contains_iff_mem.mp kept, taken, σ, state, ?_⟩
          simp [value]
        · contradiction

/-- A raw read cannot disappear unless this same cell's classification
takes it. Recover the operand test before any subsequent execution. -/
theorem temporaryUse (here : p ∈ c.member.positions c.f) (stmt : c.stmt? p = some t)
    (save : c.assigned? p t = some (.binding x,e)) (other : c.isCell (.binding x) ≠ some i)
    {a : FootAccess SitePlace} (read : a ∈ c.plainAccesses p t) (kind : a.use = .cellRead i false)
    (all : ∀ b ∈ c.view.accesses, b.use.cell? = some i → b.use.accumulates = true) :
    x ∈ c.kept ∧ c.valueTaken i p = true ∧
      ∃ σ, c.stateAt i p = some σ ∧ c.independent i σ p e = false ∧
        (c.valueAt i σ p e = some .old ∨ ∃ how, c.valueAt i σ p e = some (.result how)) ∧
        ((∃ ks, e.kids = [.node "atom" ks]) ∨
          ∃ row, c.rowOver? i σ p e = some row ∧ c.atomHolds i σ p row.value = some .old ∧
            c.independent i σ p row.operand = true) := by
  have has : ∃ b ∈ c.accumulates p t, i = b.cell ∧ b.taken = true := by
    apply Classical.byContradiction
    intro no
    have mem : a ∈ c.view.accesses := by
      refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, here, ?_⟩))
      rw [MemberCtx.statementAccesses, stmt]
      exact List.mem_append.mpr (.inl (stillPlain kind _ (fun b hb eq yes =>
        no ⟨b, hb, eq, yes⟩) read))
    have ok := all a mem (by rw [kind]; rfl)
    rw [kind] at ok
    cases ok
  obtain ⟨b, mem, same, yes⟩ := has
  obtain ⟨kept, taken, σ, state, value⟩ := savedTaken save other mem same yes
  have depends : c.independent i σ p e = false := by
    apply Bool.eq_false_iff.mpr
    intro clean
    simp [MemberCtx.valueAt, clean] at value
  refine ⟨kept, taken, σ, state, depends, value, ?_⟩
  by_cases atom : ∃ ks, e.kids = [.node "atom" ks]
  · exact .inl atom
  right
  cases found : c.rowOver? i σ p e with
  | some row => exact ⟨row, rfl, rowOperands found⟩
  | none =>
    have missing : c.valueAt i σ p e = none := by
      unfold MemberCtx.valueAt
      rw [ite_eq_right (by simp [depends])]
      split
      · rename_i ks eq
        exact absurd ⟨ks, eq⟩ atom
      · rw [found]; rfl
    simp [missing] at value

#print axioms temporaryUse

/-- Preserve the entire origin, including the crossing of an iteration
edge. A common taking statement must account for every alternative at p. -/
theorem temporaryOrigins (here : p ∈ c.member.positions c.f) (stmt : c.stmt? p = some t)
    (save : c.assigned? p t = some (.binding x,e)) (other : c.isCell (.binding x) ≠ some i)
    {a : FootAccess SitePlace} (read : a ∈ c.plainAccesses p t) (kind : a.use = .cellRead i false)
    (all : ∀ b ∈ c.view.accesses, b.use.cell? = some i → b.use.accumulates = true) :
    ∃ analysis origins, c.writes[i]? = some analysis ∧
      analysis.get.origins.lookup (p,0) = some origins ∧
      ((p,0) ∈ analysis.get.takenLater ∨
        ∃ q ∈ analysis.get.takes, ∃ there, analysis.get.origins.lookup q = some there ∧
          ∀ origin ∈ origins, origin ∈ there) := by
  obtain ⟨_, taken, _⟩ := temporaryUse here stmt save other read kind all
  unfold MemberCtx.valueTaken at taken
  obtain ⟨analysis, lookup, atRead⟩ := (Option.any_eq_true _ _).mp taken
  obtain ⟨origins, found, proof⟩ := (Option.any_eq_true _ _).mp atRead
  refine ⟨analysis, origins, lookup, found, ?_⟩
  rcases Bool.or_eq_true_iff.mp proof with later | common
  · exact .inl (List.contains_iff_mem.mp later)
  · obtain ⟨q, take, matchAt⟩ := List.any_eq_true.mp common
    obtain ⟨there, atWrite, covered⟩ := (Option.any_eq_true _ _).mp matchAt
    exact .inr ⟨q, take, there, atWrite, fun o h =>
      List.contains_iff_mem.mp (List.all_eq_true.mp covered o h)⟩

#print axioms temporaryOrigins

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

/-- Classification can change the old-value flag, but preserves the
cell number, place, ownership and definition fields of this read. -/
private theorem classifyRead (xs : List MemberCtx.Accumulation)
    {a : FootAccess SitePlace} {i : Nat} {old : Bool} {l : List (FootAccess SitePlace)}
    (mem : {a with use := .cellRead i old} ∈ l) :
    ∃ flag, {a with use := .cellRead i flag} ∈ xs.foldl (fun acc b => acc.map b.tell) l := by
  induction xs generalizing old l with
  | nil => exact ⟨old, mem⟩
  | cons b bs ih =>
    have next := List.mem_map_of_mem (f := b.tell) mem
    simp only [MemberCtx.Accumulation.tell] at next
    split at next
    · exact ih (old := true) next
    · exact ih (old := old) next

/-- Follow the raw read through classification at the actual first
statement. No future access or completed save is required. -/
theorem firstSavedRead {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {dest : Place} {next : Held → Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) s events)
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)
    {i : Nat} {identity : Owned} {combine : Owned → Owned → Owned}
    (cell : cs[i]? = some ⟨dest,.op identity combine,none⟩)
    (hit : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i))
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (derived : site ∈ sitesOf code.code.base.params code.code.base.source)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    (ordinary : code.code.launching? f.point = none) (here : f.point.pos ∈ m.positions fn)
    {t e : Tree} {x : String} {a : FootAccess SitePlace}
    (stmt : (site.ctx code.code.base.params code.code.base.source fn m).stmt? f.point.pos = some t)
    (save : (site.ctx code.code.base.params code.code.base.source fn m).assigned? f.point.pos t =
      some (.binding x,e))
    (other : (site.ctx code.code.base.params code.code.base.source fn m).isCell (.binding x) ≠ some i)
    (read : a ∈ (site.ctx code.code.base.params code.code.base.source fn m).plainAccesses f.point.pos t)
    (kind : a.use = .cellRead i false) :
    let c := site.ctx code.code.base.params code.code.base.source fn m
    s.get? (child.reached dest) = some (.owned identity) ∧
    ({kind := .read, place := child.reached dest} : Access).admitted child.reach.holding = true ∧
    {a with use := .cellRead i true} ∈ code.code.tells c f.point ∧
    x ∈ c.kept ∧ c.valueTaken i f.point.pos = true ∧
    ∀ pos ∈ m.positions fn, ∀ n, c.stmt? pos = some n → c.misuses pos n i = false :=
by
  let c := site.ctx code.code.base.params code.code.base.source fn m
  have raw : {a with use := .cellRead i false} ∈ c.plainAccesses f.point.pos t := by
    rw [← kind]
    exact read
  obtain ⟨flag, classified⟩ := classifyRead (a := a) (c.accumulates f.point.pos t) raw
  have told : {a with use := .cellRead i flag} ∈ code.code.tells c f.point := by
    have inside : (c.member.positions c.f).contains f.point.pos = true :=
      List.contains_iff_mem.mpr here
    have atStmt : c.stmt? f.point.pos = some t := stmt
    simp only [SiteCode.tells, ordinary, inside, ite_true, MemberCtx.statementAccesses, atStmt]
    exact List.mem_append.mpr (.inl classified)
  obtain ⟨value, admitted, yes, uses⟩ :=
    firstOld L batch lookup top path kept cell hit atSite derived found member told
      (old := flag) rfl
  subst flag
  obtain ⟨actual, hereSite, _, cells, _⟩ := batch.source
  have same := Option.some.inj (hereSite.symm.trans atSite)
  subst actual
  have listed := (List.getElem?_eq_some_iff.mp cell).1
  rw [cells, SourceSite.launchCells, List.length_map] at listed
  have all := sitesOf_accumulates derived found (List.mem_of_getElem? member) listed
  obtain ⟨saved, taken, _⟩ := temporaryUse (c := c) here stmt save other read kind all
  exact ⟨value, admitted, told, saved, taken, uses⟩

#print axioms firstSavedRead

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem launchIndex {prm : RowParams} {src : Source} {site : SourceSite}
    {pt : SourcePt} {act : ActId} {i n : Nat} {a b : Cell}
    (left : (site.launchCells prm src pt act)[i]? = some a)
    (right : (site.launchCells prm src pt act)[n]? = some b)
    (same : a.cell.root = b.cell.root) : i = n := by
  unfold SourceSite.launchCells at left right
  rw [List.getElem?_map] at left right
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp right
  have names : x.root = y.root := (Root.binding.inj same).2
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  refine (List.Nodup.getElem?_inj (by simpa using lt)
    (site.cells_distinct prm src)).mp ?_
  simp only [List.getElem?_map, hx, hy, Option.map_some, names]

private theorem coveredRoot {c : CellPlaces} {d : Place} (hit : c.covers d = true) :
    d.root = c.root := by
  obtain ⟨_, _, part, over⟩ := (CellPlaces.covers_iff _ _).mp hit
  exact (ov_covers_iff.mp over).1.trans part.root

/-- A covered field must hit this particular source cell. Even if the
starter already had redirects, the new copy comes first. -/
theorem indexedHit {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child)
    {i : Nat} {cl : Cell} (cell : cs[i]? = some cl)
    {dest : Place} (covered : cl.places.covers dest = true) :
    (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some (cl.places,copyPlace (y,0) i) ∧
    (child.reached dest).root = (copyPlace (y,0) i).root ∧
    ∀ n, n ≠ i → (child.reached dest).root ≠ (copyPlace (y,0) n).root :=
by
  have hit : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some (cl.places,copyPlace (y,0) i) := by
    cases found : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) with
    | none =>
      obtain ⟨dst, mem⟩ := JoinProtection.layerMaps (z := y) (List.mem_of_getElem? cell)
      exact absurd covered (List.find?_eq_none.mp found (cl.places,dst) mem)
    | some pair =>
      have reaches := List.find?_some found
      obtain ⟨n, hn, eq⟩ := (JoinProtection.inLayer (z := y) (cells := cs)).mp
        (List.mem_of_find?_eq_some found)
      subst pair
      change cs[n].places.covers dest = true at reaches
      have same : cl.cell.root = cs[n].cell.root :=
        (coveredRoot covered).symm.trans (coveredRoot reaches)
      have unique : ∀ (a b : Cell) (u v : Nat), cs[u]? = some a → cs[v]? = some b →
          a.cell.root = b.cell.root → u = v := by
        obtain ⟨site, _, _, listed, _⟩ := batch.source
        rw [listed]
        exact fun _ _ _ _ => launchIndex
      have ni := unique _ _ i n cell (List.getElem?_eq_getElem hn) same
      subst i
      have equal := Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans cell)
      subst cl
      rfl
  obtain ⟨actual, look, _, _, _, _, route⟩ := childAccess L
  have eq := Option.some.inj (look.symm.trans lookup)
  subst actual
  have addr := route dest
  rw [hit] at addr
  have root : (child.reached dest).root = (copyPlace (y,0) i).root := by rw [addr]
  exact ⟨hit, root, fun n ne wrong => ne (Segments.copyRoot_inj (wrong.symm.trans root))⟩

#print axioms indexedHit

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    {i : Nat} {x : SiteCell}
    (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)

include L batch lookup atSite listed

/-- A whole source cell has no suffix after redirection, even when the
starter names the binding in an enclosing activation. -/
theorem sourceCopy :
    let dest := Place.binding (homeIn g.point.inside g.act x.root) x.root
    cs[i]? = some ⟨dest,x.family,none⟩ ∧
    (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i) ∧
    child.reached dest = copyPlace (y,0) i := by
  let dest := Place.binding (homeIn g.point.inside g.act x.root) x.root
  have cell : cs[i]? = some ⟨dest,x.family,none⟩ := by
    obtain ⟨actual, here, _, cells, _⟩ := batch.source
    have same := Option.some.inj (here.symm.trans atSite)
    subst actual
    rw [cells, SourceSite.launchCells, List.getElem?_map, listed] <;> rfl
  have covered : (dest : CellPlaces).covers dest = true := by
    rw [CellPlaces.covers_place, ov_covers_refl]
  have hit := (indexedHit L batch lookup cell (dest := dest) covered).1
  refine ⟨cell, hit, ?_⟩
  obtain ⟨actual, look, _, _, _, _, route⟩ := childAccess L
  have eq := Option.some.inj (look.symm.trans lookup)
  subst actual
  have addr := route dest
  rw [hit] at addr
  have below : (dest : CellPlaces).below dest = some [] := by
    simp [CellPlaces.below, ov_covers_refl]
  change child.reached dest =
    ⟨(copyPlace (y,0) i).root, (copyPlace (y,0) i).path ++
      ((dest : CellPlaces).below dest).getD []⟩ at addr
  rw [below] at addr
  exact addr

/-- Read the marking family from the source. The prefix can have
already written the copy, so only its birth store must be vacant. -/
theorem sourceMark (top : child.frames = [f]) {v : Owned} (how : x.how = .mark v)
    {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write (Place.binding (homeIn g.point.inside g.act x.root) x.root) (.owned v) next) s events) :
    (ms (j+1)).store.get? (copyPlace (y,0) i) = none ∧
    ({kind := .write, place := copyPlace (y,0) i} : Access).defined s child.reach.writeHolding = true ∧
    s.takesAt (copyPlace (y,0) i) v = true := by
  have family := SourceSite.cells_family (List.mem_of_getElem? listed)
  rw [how] at family
  have eq : Family.mark v = x.family := Option.some.inj family
  obtain ⟨cell, _, hit⟩ := sourceCopy L batch lookup atSite listed
  rw [← eq] at cell
  have head : child.frames.head? = some f := congrArg List.head? top
  have result := firstMark L batch lookup head path cell hit
  rw [hit] at result
  exact result

#print axioms sourceCopy
#print axioms sourceMark

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem marksOnly {prm : RowParams} {src : Source} {serves : Serves}
    {ms : List MemberCtx} {r : String} {v : Owned}
    (h : cellHow prm src serves ms r = some (.mark v))
    {c : MemberCtx} (member : c ∈ ms.map (·.withCells [r])) :
    (∀ a ∈ c.view.accesses, a.use.cell? = some 0 →
      ∃ key clean, a.use = .markWrite 0 key clean) ∧
    ∀ w ∈ c.marksOf r, w = v := by
  unfold cellHow at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  · split at h
    · rename_i first rest eq
      split at h
      · rename_i checked
        cases h
        obtain ⟨only, agree⟩ := (Bool.and_eq_true _ _).mp checked
        constructor
        · intro a mem cell
          have ok := List.all_eq_true.mp only a.use
            (List.mem_flatMap.mpr ⟨c, member, List.mem_map.mpr ⟨a, mem, rfl⟩⟩)
          generalize a.use = u at ok cell ⊢
          cases u with
          | read | write | consume => cases cell
          | opWrite _ _ _ _ | cellRead _ _ | callWrite _ _ _ => cases ok
          | markWrite n key clean =>
            have same : n = 0 := Option.some.inj cell
            subst n
            exact ⟨key, clean, rfl⟩
        · intro w mem
          have all : w ∈ (ms.map (·.withCells [r])).flatMap (·.marksOf r) :=
            List.mem_flatMap.mpr ⟨c, member, mem⟩
          rw [eq] at all
          rcases List.mem_cons.mp all with same | later
          · exact same
          · exact beq_iff_eq.mp (List.all_eq_true.mp agree w later)
      · cases h
    · cases h
  · cases h

/-- The index in the launch list selects a source declaration. Its
classification checks that binding alone, so its use number there is zero. -/
theorem singletonMark {prm : RowParams} {src : Source} {site : SourceSite} {fn : SourceFn}
    (found : src.fn? site.fn = some fn) {m : SoloMember} (member : m ∈ site.solo)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x)
    {v : Owned} (how : x.how = .mark v) :
    let c := (MemberCtx.of prm src fn site.outer m).withCells [x.root]
    (∀ a ∈ c.view.accesses, a.use.cell? = some 0 →
      ∃ key clean, a.use = .markWrite 0 key clean) ∧
    ∀ w ∈ c.marksOf x.root, w = v := by
  have mem := List.mem_of_getElem? listed
  rw [SourceSite.cells, found] at mem
  change x ∈ cellsOf prm src fn site.outer site.serves site.solo at mem
  unfold cellsOf at mem
  dsimp only at mem
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, atCell, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact marksOnly (atCell.trans (congrArg some how))
    (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, member, rfl⟩, rfl⟩)

#print axioms singletonMark

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A statement of a site's member that gives one of the site's cells a
constant marks the cell in the site's own code. -/
theorem marksAt {code : SiteCode} {g pt : SourcePt} {site : SourceSite}
    (atSite : code.siteAt g = some site) (same : pt.fn = site.fn)
    {fn : SourceFn} (found : code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : m ∈ site.solo) (here : pt.pos ∈ m.positions fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.base.params code.base.source)[i]? = some x)
    {w : Owned}
    (assigned : let c := MemberCtx.of code.base.params code.base.source fn site.outer m
                (c.stmt? pt.pos).bind (c.markAt pt.pos) = some (x.root, w)) :
    code.marks pt.fn pt.pos = true := by
  let c := MemberCtx.of code.base.params code.base.source fn site.outer m
  have atPoint : (c.stmt? pt.pos).bind (c.markAt pt.pos) = some (x.root, w) := assigned
  rw [same, SiteCode.marks, found]
  refine List.any_eq_true.mpr ⟨site, List.mem_of_find?_eq_some atSite,
    Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, ?_⟩⟩
  refine List.any_eq_true.mpr ⟨m, member,
    Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp here).2, ?_⟩⟩
  change ((c.stmt? pt.pos).bind (c.markAt pt.pos)).any
    (fun (r, _) => (site.cells code.base.params code.base.source).any (·.root == r)) = true
  rw [atPoint]
  exact List.any_eq_true.mpr ⟨x, List.mem_of_getElem? listed, beq_self_eq_true _⟩

/-- The same statement witness determines both the constant written to
the member copy and the displaced-value choice of the marking row. -/
theorem markingAt {code : SiteCode} {g pt : SourcePt} {act : ActId} {site : SourceSite}
    (atSite : code.siteAt g = some site) (same : pt.fn = site.fn)
    {fn : SourceFn} (found : code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : m ∈ site.solo) (here : pt.pos ∈ m.positions fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.base.params code.base.source)[i]? = some x)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.base.params code.base.source fn site.outer m
                (c.stmt? pt.pos).bind (c.markAt pt.pos) = some (x.root, w)) :
    w = v ∧ code.marking.base.params.displaced code.base.source pt act = some .vacant := by
  let c := MemberCtx.of code.base.params code.base.source fn site.outer m
  have atPoint : (c.stmt? pt.pos).bind (c.markAt pt.pos) = some (x.root, w) := assigned
  constructor
  · apply (singletonMark found member listed how).2 w
    apply List.mem_filterMap.mpr
    refine ⟨pt.pos, here, ?_⟩
    change ((c.stmt? pt.pos).bind (c.markAt pt.pos)).bind
      (fun (r, val) => if r == x.root then some val else none) = some w
    simp [atPoint]
  · simp [SiteCode.marking, marksAt atSite same found member here listed assigned]

#print axioms markingAt

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem nextFunction (w : MemberAt) (pos : SPos) (phase : Nat) :
    (w.next {fn := w.fn, pos, phase}).fn = w.fn := by
  unfold MemberAt.next
  split <;> rfl

/-- The value comes from the statement at the selected frame. Neither
the copy number in the redirect nor a displaced read is an input. -/
theorem indexedMark {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    (here : f.point.pos ∈ m.positions fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.code.base.params code.code.base.source fn site.outer m
                (c.stmt? f.point.pos).bind (c.markAt f.point.pos) = some (x.root, w))
    {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write (Place.binding (homeIn g.point.inside g.act x.root) x.root) (.owned w) next) s events) :
    let dest := Place.binding (homeIn g.point.inside g.act x.root) x.root
    w = v ∧ code.code.marking.base.params.displaced code.code.base.source f.point f.act = some .vacant ∧
    (ms (j+1)).store.get? (child.reached dest) = none ∧
    ({kind := .write, place := child.reached dest} : Access).defined s child.writes = true ∧
    s.takesAt (child.reached dest) w = true := by
  have same : f.point.fn = site.fn := by
    obtain ⟨actual, _, _, _, _, run | loop⟩ := indexedEntry L batch lookup top atSite
    · obtain ⟨pos, _, _, _, made⟩ := run
      obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := RowReasons.siteMember_entry made
      · exact congrArg SourcePt.fn entry
      · exact (congrArg SourcePt.fn entry).trans (nextFunction
          (runMember site.fn actual g.point.inside g.act pos pi (g.point.refs.map (·.1))) pos 0)
    · obtain ⟨_, _, pi, pos, phase, _, _, _, _, _, _, _, _, _, entry, _⟩ := loop
      exact (congrArg SourcePt.fn entry).trans (nextFunction
        (loopMember site.fn actual g.point.inside g.act site.first pi (g.point.refs.map (·.1))) pos phase)
  obtain ⟨eq, displaced⟩ := markingAt (act := f.act) atSite same found
    (List.mem_of_getElem? member) here listed how assigned
  subst w
  refine ⟨rfl, displaced, ?_⟩
  obtain ⟨_, _, hit⟩ := sourceCopy L batch lookup atSite listed
  rw [hit]
  exact sourceMark L batch lookup atSite listed top how path

#print axioms indexedMark

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A scope exit filters by name. Even if the table contains duplicate
names, filtering cannot uncover a different value of the same name. -/
private theorem heldFilter (keep : String → Bool) (x : String) (σ : HeldState) :
    HeldState.held (σ.filter (fun a => keep a.1)) x = if keep x then σ.held x else .clean := by
  induction σ with
  | nil => simp [HeldState.held]
  | cons a rest ih =>
    obtain ⟨y,v⟩ := a
    by_cases same : x = y
    · subst y
      cases test : keep x with
      | false => simpa [test] using ih
      | true => simp [test, HeldState.held, List.lookup]
    · have skip : ∀ l : HeldState, HeldState.held ((y,v) :: l) x = l.held x :=
        fun _ => congrArg (fun o : Option CellValue => o.getD .clean) (RelSubst.lookup_cons_ne same)
      rw [skip rest, List.filter_cons]
      split
      · rw [skip]; exact ih
      · exact ih

private theorem staleStep {c : MemberCtx} {i : Nat} {states : HeldStates} {x : String}
    (checked : c.holdsAlong i states = true) (temp : x ∈ c.kept)
    {p q : SPos}
    (start : ∃ σ, states.lookup p = some σ ∧ σ.held x ≠ .old ∧ ∀ how, σ.held x ≠ .result how)
    (step : (∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e)) ∧
      ∃ t ∈ c.goesTo p, c.reaches t = some (some q)) :
    ∃ τ, states.lookup q = some τ ∧ τ.held x ≠ .old ∧ ∀ how, τ.held x ≠ .result how := by
  obtain ⟨σ, atP, old, result⟩ := start
  obtain ⟨other, edge, go, arrive⟩ := step
  cases written : c.writesCell i p with
  | true => exact spoiledAtNext checked atP written temp other go arrive
  | false =>
    have unchanged : (c.after i false p σ).held x =
        HeldState.held (σ.filter fun a => !(declaredBy c.f p).contains a.1) x := by
      simp only [MemberCtx.after, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i y e assigned
        have ne : x ≠ y := by rintro rfl; exact other e assigned
        split
        · unfold HeldState.put
          split
          · unfold HeldState.held
            rw [RelSubst.lookup_filter_ne ne]
          · unfold HeldState.held
            rw [RelSubst.lookup_cons_ne ne, RelSubst.lookup_filter_ne ne]
        · rfl
      · rfl
    unfold MemberCtx.holdsAlong at checked
    have fromP := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (p,σ)
      (DescribeProof.Opening.mem_of_lookup atP)
    simp only [atP, bne_self_eq_false, Bool.false_or] at fromP
    have next := List.all_eq_true.mp fromP edge go
    simp only [arrive, Option.bind_some, written] at next
    obtain ⟨τ,found,kept⟩ := (Option.any_eq_true _ _).mp next
    refine ⟨τ,found,?_⟩
    have status := List.all_eq_true.mp kept x temp
    simp only [Bool.or_eq_true, beq_iff_eq] at status
    rcases status with eq | eq
    · rw [eq, unchanged, heldFilter (fun y => !(declaredBy c.f p).contains y)]
      split
      · exact ⟨old, result⟩
      · simp
    · simp [eq]

/-- A checked path can revisit a position. Starting with a write to
the cell, no successor can recover the old value or its result through
the same temporary without a new assignment to it. -/
theorem spoiledAlong {c : MemberCtx} {i : Nat} {p q r : SPos} {states : HeldStates} {σ : HeldState}
    {x : String} {edge : Option (SPos × Nat)}
    (checked : c.holdsAlong i states = true) (atP : states.lookup p = some σ)
    (written : c.writesCell i p = true) (temp : x ∈ c.kept)
    (other : ∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e))
    (go : edge ∈ c.goesTo p) (arrive : c.reaches edge = some (some q))
    (later : Relation.TransGen (fun a b =>
      (∀ e, (c.stmt? a).bind (c.assigned? a) ≠ some (.binding x,e)) ∧
      ∃ t ∈ c.goesTo a, c.reaches t = some (some b)) q r) :
    ∃ τ, states.lookup r = some τ ∧ τ.held x ≠ .old ∧ ∀ how, τ.held x ≠ .result how := by
  have initial := spoiledAtNext checked atP written temp other go arrive
  induction later with
  | single step => exact staleStep checked temp initial step
  | tail _ step ih => exact staleStep checked temp ih step

#print axioms spoiledAlong

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- Follow one saved binding across a control edge, either keeping its
name or copying the whole binding through an assignment or initializer.
A direct read of the cell itself starts a different provenance. -/
def SavedEdge (c : MemberCtx) (i : Nat) (a b : SPos × String) : Prop :=
  b.2 ∈ c.kept ∧ (∃ t ∈ c.goesTo a.1, c.reaches t = some (some b.1)) ∧
    ((a.2 = b.2 ∧ ∀ e, (c.stmt? a.1).bind (c.assigned? a.1) ≠ some (.binding b.2,e)) ∨
     ∃ e ks, (c.stmt? a.1).bind (c.assigned? a.1) = some (.binding b.2,e) ∧
       e.kids = [.node "atom" [.node "place" ks]] ∧
       c.wholeAt a.1 (.node "place" ks) = some (.binding a.2) ∧
       c.isCell (.binding a.2) ≠ some i)

private theorem heldPut (σ : HeldState) (y : String) (v : CellValue) :
    (σ.put y v).held y = v := by
  unfold HeldState.put HeldState.held
  split
  · rename_i clean
    rw [RelSubst.lookup_filter_self, beq_iff_eq.mp clean]
    rfl
  · simp [List.lookup]

private theorem staleTransfer {c : MemberCtx} {i : Nat} {states : HeldStates}
    (checked : c.holdsAlong i states = true) {a b : SPos × String}
    (step : SavedEdge c i a b)
    (start : ∃ σ, states.lookup a.1 = some σ ∧ σ.held a.2 ≠ .old ∧ ∀ how, σ.held a.2 ≠ .result how) :
    ∃ τ, states.lookup b.1 = some τ ∧ τ.held b.2 ≠ .old ∧ ∀ how, τ.held b.2 ≠ .result how := by
  obtain ⟨temp, route, same | copy⟩ := step
  · rw [same.1] at start
    exact staleStep checked temp start ⟨same.2, route⟩
  obtain ⟨σ, atP, old, result⟩ := start
  obtain ⟨edge, go, arrive⟩ := route
  obtain ⟨e, ks, assigned, atom, whole, other⟩ := copy
  have put : (c.after i (c.writesCell i a.1) a.1 σ).held b.2 =
      (c.valueAt i σ a.1 e).getD .varied := by
    have kept := List.contains_iff_mem.mpr temp
    simp only [MemberCtx.after, assigned, kept, ite_true, heldPut]
  unfold MemberCtx.holdsAlong at checked
  have fromP := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (a.1,σ)
    (DescribeProof.Opening.mem_of_lookup atP)
  simp only [atP, bne_self_eq_false, Bool.false_or] at fromP
  have next := List.all_eq_true.mp fromP edge go
  simp only [arrive, Option.bind_some] at next
  obtain ⟨τ,found,kept⟩ := (Option.any_eq_true _ _).mp next
  refine ⟨τ,found,?_⟩
  have status := List.all_eq_true.mp kept b.2 temp
  simp only [Bool.or_eq_true, beq_iff_eq] at status
  rcases status with eq | eq
  · rw [eq, put]
    cases clean : c.independent i σ a.1 e with
    | true => simp [MemberCtx.valueAt, clean]
    | false =>
      have value : c.valueAt i σ a.1 e = some (σ.held a.2) := by
        rw [MemberCtx.valueAt, ite_eq_right (by simp [clean]), atom]
        change c.atomHolds i σ a.1 (.node "atom" [.node "place" ks]) = _
        simp [MemberCtx.atomHolds, Tree.kids, whole, MemberCtx.heldBy, other]
      rw [value]
      exact ⟨old, result⟩
  · simp [eq]

/-- A sequence of whole-binding copies and unchanged bindings cannot
supply an old value or operation result after its provenance was lost. -/
theorem staleTransfers {c : MemberCtx} {i : Nat} {states : HeldStates}
    (checked : c.holdsAlong i states = true) {a b : SPos × String}
    (path : Relation.TransGen (SavedEdge c i) a b)
    (start : ∃ σ, states.lookup a.1 = some σ ∧ σ.held a.2 ≠ .old ∧ ∀ how, σ.held a.2 ≠ .result how) :
    ∃ τ, states.lookup b.1 = some τ ∧ τ.held b.2 ≠ .old ∧ ∀ how, τ.held b.2 ≠ .result how := by
  induction path with
  | single step => exact staleTransfer checked step start
  | tail _ step ih => exact staleTransfer checked step ih

#print axioms staleTransfers

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A function call cannot be the binary operation over the old value.
The evaluated children exclude passed references, which are checked
separately by the substituted call row. -/
theorem functionInputsClean {c : MemberCtx} {i : Nat} {p : SPos} {σ : HeldState}
    {n : Tree} {r : SRoot} {ck : List Tree} {fn x : String} {arg : Tree}
    (checked : c.misuses p n i = false) (state : c.stateAt i p = some σ)
    (assign : c.assigned? p n = some (r, .node "expr" [.node "call" ck]))
    (call : resolveCall c.prm c.src (.node "call" ck) = .function fn)
    (evaluated : arg ∈ c.evaluatedKids p ck) (named : x ∈ c.namedIn p arg) :
    σ.held x = .clean := by
  cases clean : c.independent i σ p (.node "expr" [.node "call" ck]) with
  | false =>
    obtain ⟨row, found, _⟩ := oldExpression checked state assign clean
      (by intro ks; simp [Tree.kids])
    simp [MemberCtx.rowOver?, binaryRow?, Tree.kids, call] at found
  | true =>
    simp only [MemberCtx.independent, call] at clean
    have names := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp clean arg evaluated)).1
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names x named)).1

#print axioms functionInputsClean

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- Use the declared parameter's actual at this call, including the
entry flag used for its offsets. Preserve the callee and parameter on
the access that makes the caller's analysis spoil previous values. -/
theorem passedCellWrite {c : MemberCtx} {i : Nat} {p : SPos}
    {name : String} {entry : Bool} {g : SourceFn}
    {ck : List Tree} {n d a : Tree} {e : EffectEntry} {target : ResolvedPlace} {fuel : Nat}
    (stmt : c.stmt? p = some n)
    (inside : c.treeAccesses p (fuel + 1) entry (.node "call" ck) ⊆ c.plainAccesses p n)
    (call : resolveCall c.prm c.src (.node "call" ck) = .function name)
    (fn : c.src.fn? name = some g) (decl : c.src.fnDecl? name = some d)
    (effect : e ∈ rowEntries d) (write : e.writes = true) (whole : e.below = false)
    (arg : (namedArgs g ck).lookup e.param = some a) (passed : c.passes p a = true)
    (referred : some target ∈ c.referredPlaces p entry a) (cell : c.cellOf target = some i) :
    { c.access p .write target with use := .callWrite i name e.param } ∈ c.plainAccesses p n ∧
    c.writesCell i p = true := by
  let access := { c.access p .write target with use := .callWrite i name e.param }
  have row : access ∈ c.calleeRow p entry name (namedArgs g ck) := by
    rw [MemberCtx.calleeRow, decl]
    refine List.mem_flatMap.mpr ⟨e, effect, ?_⟩
    refine List.mem_map.mpr ⟨some target, ?_, ?_⟩
    · simpa [whole, arg] using referred
    · simp [cell, write, arg, passed, access]
  have plain : access ∈ c.plainAccesses p n := by
    apply inside
    rw [MemberCtx.treeAccesses.eq_def]
    simp [isProofNode, call, fn, row]
  refine ⟨plain, ?_⟩
  rw [MemberCtx.writesCell, stmt]
  exact List.any_eq_true.mpr ⟨access, plain, by simp [access, Use.writes, Use.cell?]⟩

#print axioms passedCellWrite

end Kernel.MemberEntry
