module

public import Whitefoot.OwnProofs.FormedFit
public import Whitefoot.RelProofs
public import Whitefoot.ConcurrencyProof.JoinCopies
public import Whitefoot.SafetyProof.SourceValues
public import Whitefoot.SafetyProof.MemberFirstRow
public import Whitefoot.SafetyProof.MemberBinder

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
  {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  {w : Witness R} {run : RunTo (R.started src start received) env ms p}
  {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}

/-- Recover the selected child and its inherited rights before specializing
to a counted launch. The saved endpoints determine the only possible counter
at every cut where that binding has not been replaced or consumed. -/
theorem firstIteration (values : BirthValues w src start received run L)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q) :
    ∃ child : Strand SourcePt, ∃ f : Frame SourcePt,
      (ms (j+1)).strand? y = some child ∧ child.frames.head? = some f ∧
      f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧
      child.reach.holding = st.reach.holding ∧ child.writes = st.reach.writeHolding ∧
      ∀ site, (R.code src).siteAt g.point = some site → site.form ≠ .run →
        ∃ fn pi lo hi refs inside,
          (R.code src).base.source.fn? site.fn = some fn ∧ posInfo fn site.first = some pi ∧
          g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
          lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2^64 ∧
          ∀ h counter, DescribeProof.RootTypes.Counts fn site.first h → h.counted = some counter →
            let root := Root.binding f.act counter.root
            ∀ row s events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
              (ms (j+1)).store row s events →
              (∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) →
              ∀ z, s.root? root = some (.owned (.int 64 false z)) ↔ z = lo + k.index := by
  obtain ⟨child, look, _, holding, writes, _, _⟩ := childAccess L
  have eq := Option.some.inj (look.symm.trans values.child)
  subst child
  let f := Launch.childFrame g.origin (((ms j).counts g.origin).started + k.index) (es[k.index]'L.index)
  obtain ⟨point, act⟩ := firstFrame (f := f) L batch values.child rfl
  refine ⟨_, f, values.child, rfl, point, act, holding, writes, ?_⟩
  intro site atSite loop
  obtain ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,get,bounds⟩ := values.iteration site atSite loop
  refine ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,?_⟩
  intro h counter counts counted
  dsimp only
  intro row s events path kept z
  rw [untouchedRoot path kept]
  change (ms (j+1)).store.root? (.binding f.act counter.root) = _ ↔ _
  rw [act, countedRoot counts counted pos, get]
  simp [eq_comm]

#print axioms firstIteration

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof StateProof StateProof.HeaderBinder

private theorem startsGrow {code : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    (path : Reaches code env m n) (inv : FrameStep.Inv m) (o : StrandId) :
    (m.counts o).started ≤ (n.counts o).started := by
  induction path with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ step _ ih =>
    have rel := FrameStep.stepAt_rel inv step
    exact Nat.le_trans (rel.grow o).2 (ih rel.now)

/-- A root can have left the store by the launch. Each prior activation
was issued before this child, even when the roots are from different turns. -/
theorem freshFromHistory {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (run : RunTo code env ms p) (L : MemberLaunch code env ms p j st g es cs q y k)
    {σ : StateSetting} {s : State σ} {a : ArrivalAt σ} {name : String}
    (past : ∀ r ∈ s.roots, ∀ d, a.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) :
    FreshPlacement s a (.binding (y,0) name) := by
  intro r mem d placed
  apply ov_overlaps_of_root
  intro equal
  obtain ⟨i, le, present⟩ := past r mem d placed
  rw [equal] at present
  change (ms i).store.acts.contains (y,0) = true at present
  have bound := Nat.le_of_lt L.begins.lt
  have reached := run.started (Nat.le_trans le bound)
  have used : Launch.Used (ms i) y :=
    (Launch.reachedValid reached).acts _ (List.contains_iff_mem.mp present)
  have grow := startsGrow (run.reaches le bound)
    (FrameStep.inv_reaches reached (FrameStep.inv_start code)) g.origin
  rw [L.id] at used
  exact Launch.Used.fresh (m := ms i) (o := g.origin)
    (Nat.le_trans grow (Nat.le_add_right _ k.index)) used

#print axioms freshFromHistory

section
variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {witness : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {σ : StateSetting} (hl : StateLaws σ) {s T : State σ}
    {a : ArrivalAt σ} {w : SValuation} {b : Counted} {lo hi : String}
    {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (added : BinderAdded s b (σ.int 64 false) terms (BinderFact b terms lo hi ordered) T)
    (fresh : s.has b.value = false) (val : ∀ x, b.value ≠ entryVerName x)
    (ver : ∀ x, b.ver ≠ entryVerName x) (localRoot : ∀ e ∈ s.known, e.1 ≠ b.root)
    (noEntry : s.has (entryVerName b.root) = false) {l u : SVal}
    (low : (⟨lo, .val l, σ.int 64 false⟩ : SNode σ) ∈ s.nodes) (high : (⟨hi, .val u, σ.int 64 false⟩ : SNode σ) ∈ s.nodes)
    {lower upper : Int}
    (lv : contentIn (evalAll σ w s) lo = some (.owned (.int 64 false lower)))
    (uv : contentIn (evalAll σ w s) hi = some (.owned (.int 64 false upper)))
    (prior : CoversUnder σ s a w) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    {h : HeaderInfo} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)

include values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
  lv uv prior free counts counter

/-- Extend the entering logical store at the fresh member binding only.
The physical birth supplies the value and the bounds. Other observations,
including those through formal captures, stay in the entering model. -/
theorem placedBinder
    (apart : FreshPlacement s a (.binding (y,0) b.root))
    (typed : ∀ z : Int, 0 ≤ z → z < 2^64 → typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true)
    {refs inside} (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside)) :
    ∃ model : ArrivalAt σ,
      (b.root, b.ver) ∈ T.roots ∧
      model.place b.root = some (.binding (y,0) b.root) ∧
      model.store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
      (ms (j+1)).store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
      (∀ x, x ≠ b.root → model.place x = a.place x) ∧
      (∀ r, r ≠ Root.binding (y,0) b.root → model.store.root? r = a.store.root? r) ∧
      ReadsKept s (evalAll σ w s) a model (fun _ => false) ∧
      CoversUnder σ T model (({w with place := model.place} : SValuation).supply
        [(b.value, some (.owned (.int 64 false (lower + k.index))))]) := by
  obtain ⟨fn', pi, l', u', _, _, lookup, pos, launch, get, _, below, zero, bound⟩ :=
    values.iteration site atSite loop
  have fnEq := Option.some.inj (lookup.symm.trans found)
  subst fn'
  have rangeEq := (SiteCaller.launch.inj (Option.some.inj (launch.symm.trans caller))).1
  obtain ⟨ll, uu⟩ := Prod.mk.inj (Option.some.inj rangeEq)
  subst l'
  subst u'
  rw [← countedRoot counts counter pos] at get
  let value : Held := .owned (.int 64 false (lower + k.index))
  let root := Root.binding (y,0) b.root
  let model : ArrivalAt σ := { a with
    store := a.store.setRoot root (some value)
    place := fun x => if x = b.root then some (.binding (y,0) b.root) else a.place x }
  have home : model.place b.root = some (.binding (y,0) b.root) := by simp [model]
  have installed : model.store.root? root = some value :=
    Store.root?_setRoot_self a.store root (some value)
  have reads : ∀ except, ReadsKept s (evalAll σ w s) a model except :=
    readsKept_fresh (a' := model) (h := some value) prior apart rfl
  have constants : ConstantsKept σ.toRelSetting a.store model.store := by
    intro x _ _ _
    exact (Store.root?_setRoot_other a.store (r := root) (r' := .constant x)
      (some value) (by simp [root])).symm
  refine ⟨model, ?_, home, installed, get, (fun x ne => by simp [model, ne]), ?_, reads _, ?_⟩
  · rw [added.roots]
    exact List.mem_cons_self
  · intro r ne
    exact Store.root?_setRoot_other a.store (some value) ne
  exact independentBinder (child := model) (k := k.index) hl hw hw' added fresh val ver localRoot
    noEntry low high lv uv prior free rfl rfl (fun x ne => by simp [model, ne])
    constants (reads _) home installed (typed _ zero bound) below

theorem launchedBinder
    (apart : FreshPlacement s a (.binding (y,0) b.root))
    (typed : ∀ z : Int, 0 ≤ z → z < 2^64 → typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true)
    {refs inside} (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside)) :
    ∃ model : ArrivalAt σ,
      model.place b.root = some (.binding (y,0) b.root) ∧
      model.store.root? (.binding (y,0) b.root) = (ms (j+1)).store.root? (.binding (y,0) b.root) ∧
      ReadsKept s (evalAll σ w s) a model (fun _ => false) ∧
      CoversUnder σ T model (({w with place := model.place} : SValuation).supply
        [(b.value, some (.owned (.int 64 false (lower + k.index))))]) := by
  obtain ⟨model, _, home, installed, get, _, _, reads, covers⟩ :=
    placedBinder values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
      lv uv prior free counts counter apart typed caller
  exact ⟨model, home, installed.trans get.symm, reads, covers⟩

/-- Existing root activations belong to issued origins. The child at
the selected index was still unissued in the starter's store. -/
theorem indexedBinder
    (live : ∀ r ∈ s.roots, ∀ d, a.place r.1 = some d → (ms j).store.rootExists d.root = true)
    (typed : ∀ z : Int, 0 ≤ z → z < 2^64 → typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true)
    {refs inside} (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside)) :
    ∃ model : ArrivalAt σ,
      (b.root, b.ver) ∈ T.roots ∧
      model.place b.root = some (.binding (y,0) b.root) ∧
      model.store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
      (ms (j+1)).store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
      (∀ x, x ≠ b.root → model.place x = a.place x) ∧
      (∀ r, r ≠ Root.binding (y,0) b.root → model.store.root? r = a.store.root? r) ∧
      ReadsKept s (evalAll σ w s) a model (fun _ => false) ∧
      CoversUnder σ T model (({w with place := model.place} : SValuation).supply
        [(b.value, some (.owned (.int 64 false (lower + k.index))))]) := by
  have apart : FreshPlacement s a (.binding (y,0) b.root) :=
    freshFromHistory run L fun r mem d placed => ⟨j, Nat.le_refl _, live r mem d placed⟩
  exact placedBinder values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
      lv uv prior free counts counter apart typed caller

end

#print axioms placedBinder
#print axioms indexedBinder
#print axioms launchedBinder

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  (L : MemberLaunch code env ms p j st g es cs q y k)
  (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
  (lookup : (ms (j+1)).strand? y = some child)
  {row : Row SourcePt} {s : Store} {events : List RowEvent}
  (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
  (dest : Place)
  (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)

include L batch lookup path kept in
theorem firstHit {c : CellPlaces} {dst : Place}
    (hit : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = some (c,dst)) :
    ∃ i cl, cs[i]? = some cl ∧ c = cl.places ∧ dst = copyPlace (y,0) i ∧
      (child.reached dest).root = dst.root ∧
      (∀ n, (child.reached dest).root = (copyPlace (y,0) n).root → n = i) ∧
      s.get? (child.reached dest) = StorePut.descend cl.family.initialCopy ((c.below dest).getD []) := by
  have copies : ∀ i cl, cs[i]? = some cl →
      (ms (j+1)).store.root? (copyPlace (y,0) i).root = cl.initialCopy := by
    intro i cl found
    rw [L.id]
    exact batch.batch.copies k.index _ (List.getElem?_eq_getElem L.index) i cl found
  obtain ⟨i,cl,found,cell,number,initial⟩ := copyHit L copies dest c dst hit
  obtain ⟨other,atChild,_,_,_,_,route⟩ := childAccess L
  have same := Option.some.inj (atChild.symm.trans lookup)
  subst other
  have addr := route dest
  rw [hit] at addr
  have root : (child.reached dest).root = dst.root := by rw [addr]
  refine ⟨i,cl,found,cell,number,root,?_,?_⟩
  · intro n eq
    exact Segments.copyRoot_inj (eq.symm.trans (root.trans (congrArg Place.root number)))
  · have value : (ms (j+1)).store.get? dst = cl.family.initialCopy := by
      subst dst
      exact initial
    rw [keptSince .entry path (Nat.zero_le _) _ kept, addr, StorePut.get?_append, value]

include L lookup path kept in
theorem firstMiss (miss : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = none)
    (live : (ms j).store.rootExists (st.reached dest).root = true) :
    child.reached dest = st.reached dest ∧
    s.get? (child.reached dest) = (ms j).store.get? (st.reached dest) := by
  obtain ⟨other,atChild,addr,initial⟩ := copyMiss L dest miss live
  have same := Option.some.inj (atChild.symm.trans lookup)
  subst other
  exact ⟨addr, (keptSince .entry path (Nat.zero_le _) _ kept).trans initial⟩

include L lookup in
/-- A hit reaches a private binding. Only a miss needs the starter's
permission, for the same kind of access and with both flags intact. -/
theorem firstAdmission (access : Access)
    (allowed : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers access.place) = none →
      ({access with place := st.reached access.place} : Access).admitted
        (if access.kind == .read then st.reach.holding else st.writes) = true) :
    ({access with place := child.reached access.place} : Access).admitted
      (if access.kind == .read then child.reach.holding else child.writes) = true := by
  obtain ⟨other,found,_,holding,writes,_,route⟩ := childAccess L
  have same := Option.some.inj (found.symm.trans lookup)
  subst other
  have addr := route access.place
  cases hit : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers access.place) with
  | none =>
    rw [hit] at addr
    rw [addr, holding, writes]
    exact allowed hit
  | some pair =>
    obtain ⟨cell,dst⟩ := pair
    rw [hit] at addr
    have mem := List.mem_of_find?_eq_some hit
    unfold newCopies at mem
    obtain ⟨⟨i,cl⟩,_,eq⟩ := List.mem_map.mp mem
    have number : copyPlace (y,0) i = dst := (Prod.mk.inj eq).2
    rw [addr, ← number]
    rfl

#print axioms firstAdmission
#print axioms firstHit
#print axioms firstMiss

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- The earlier write grants write access at this root. The new parent
determines both slot existence and the absence of a keyed-entry check. -/
theorem slotAfterWrite {child : Strand SourcePt} {start next rest : Row SourcePt}
    {x dest : Place} {hp : Bool} {tag i : Nat} {parts : Parts} {v : Owned}
    {initial s t u : Store} {pre added events : List RowEvent} {a : Access}
    (before : RowPrefix child.reach start initial (.write x (.owned (.agg hp tag parts)) next) s pre)
    (edit : RowAdvance child.reach (.write x (.owned (.agg hp tag parts)) next) s a added next t)
    (later : RowPrefix child.reach start initial (.write dest (.owned v) rest) u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false)
    (slot : child.reached dest = a.place.below [i]) (bound : i < parts.length) :
    ({kind := .write, place := child.reached dest} : Access).defined u child.writes = true ∧
    u.takesAt (child.reached dest) v = true := by
  have parent : u.get? a.place = some (.owned (.agg hp tag parts)) := by
    simpa only [List.append_nil, StorePut.descend] using
      afterWrite before edit later lt [] (by simpa only [List.append_nil] using apart)
  have allowed : s.rootExists a.place.root = true ∧
      ({kind := .write, place := a.place.below [i]} : Access).admitted child.writes = true := by
    cases edit with
    | write eq defined _ =>
      have live : s.placeExists a.place = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp defined).1).1
      have permit := (Bool.and_eq_true_iff.mp defined).2
      rw [eq] at permit ⊢
      rw [eq] at live
      exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1, permit⟩
  have root : u.rootExists a.place.root = true := by
    rw [rootAtCut later, ← rootAtCut before]
    exact allowed.1
  have existsAt := FormedFit.child_exists (rel_placeExists_of_root root parent).1 parent bound
  rw [slot]
  constructor
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨existsAt, rfl⟩, allowed.2⟩
  · simp [Store.takesAt, Store.selectsEntry, Place.below, parent, keyedRead]

#print axioms slotAfterWrite

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem wordAfterPut {s t : Store} {o : ObjId} {p : Place} {v : Held}
    (present : (s.root? (.word o)).isSome = true) (put : s.put p (some v) = some t) :
    (t.root? (.word o)).isSome = true := by
  by_cases same : Root.word o = p.root
  · rw [same]
    have get := StateProof.get?_put_self put
    cases h : t.root? p.root with
    | some => rfl
    | none =>
      cases pathEq : p.path <;> simp [Store.get?, pathEq, h] at get
  · rw [ReplayKeep.put_root_other put same]
    exact present

/-- Consumption cannot be admitted at a word. An earlier claim can
replace it, so retain presence without identifying the old value. -/
theorem wordAtCut {P : Type} {r : StrandReach} {start row : Row P}
    {s t : Store} {events : List RowEvent} {o : ObjId}
    (path : RowPrefix r start s row t events) (present : (s.root? (.word o)).isSome = true) :
    (t.root? (.word o)).isSome = true := by
  induction path with
  | entry => exact present
  | @step _ _ _ a _ _ _ _ move ih =>
    cases move with
    | read => exact ih
    | consume ha hd _ put =>
      have off : Root.word o ≠ a.place.root := by
        intro eq
        have permit := (Bool.and_eq_true_iff.mp hd).2
        have kind : a.kind = .consume := by rw [ha]
        simp [Access.admitted, ← eq, kind] at permit
      subst a
      rw [ReplayKeep.put_root_other put off]
      exact ih
    | write _ _ put => exact wordAfterPut ih put
    | @claim _ _ _ _ _ _ value _ _ _ _ _ put =>
      cases value with
      | none => cases Option.some.inj put; exact ih
      | some v => exact wordAfterPut ih put

theorem claimWord {child : Strand SourcePt} {start : Row SourcePt}
    {birth t : Store} {dest : Place} {o : ObjId} {events : List RowEvent}
    {update : Held → Option Held} {next : Held → Row SourcePt}
    (path : RowPrefix child.reach start birth (.claim dest update next) t events)
    (word : child.reached dest = ⟨.word o, []⟩)
    (present : (birth.root? (.word o)).isSome = true) :
    ({kind := .write, place := child.reached dest, claim := true} : Access).admitted child.writes = true ∧
    ∃ old, t.get? (child.reached dest) = some old ∧
      ∀ v, update old = some v → match v with
        | .owned w => t.takesAt (child.reached dest) w = true
        | .ref .. | .range .. => (child.reached dest).path = [] := by
  obtain ⟨old, get⟩ := Option.isSome_iff_exists.mp (wordAtCut path present)
  rw [word]
  refine ⟨rfl, old, get, ?_⟩
  intro v _
  cases v <;> rfl

#print axioms wordAtCut
#print axioms claimWord

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

/-- The word of each cell a handle names is there, where the stack of the
strand `st` gives the handle its type (`WordsThere`, of one strand). -/
def StarterWords {R : Reader} (w : Witness R) (src : SourceProgram) (u : Machine SourcePt)
    (st : Strand SourcePt) : Prop :=
  ∀ (q : Place) (o : ObjId) (t : R.BodyTy), u.store.get? q = some (.owned (.handle o)) →
    RowEdit.addressTy (R.cells src) u.store
      (stackRootTy (R.bodies src) w.nodeOf (readFrames w.nodeOf st.frames) u.store) q = some t →
    (R.cells src).namesWord t = true → (u.store.root? (.word o)).isSome = true

/-- Use the starter's typed handle before launch. The child's row may
already have claimed the word, even when the next access is a read. -/
theorem launchedWord {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st child : Strand SourcePt}
    {g f : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {y : StrandId} {k : MemberKey} (w : Witness R)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (words : StarterWords w src (ms j) st)
    {place : Place} {o : ObjId} {ty : R.BodyTy}
    (handle : (ms j).store.get? place = some (.owned (.handle o)))
    (address : RowEdit.addressTy (R.cells src) (ms j).store
      (stackRootTy (R.bodies src) w.nodeOf (readFrames w.nodeOf st.frames) (ms j).store) place = some ty)
    (names : (R.cells src).namesWord ty = true)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store row t events) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧ ∃ h, t.get? ⟨.word o, []⟩ = some h := by
  obtain ⟨_, _, _, ready⟩ := L.running
  have present := words place o ty handle address names
  have same : (ms j).store.root? (.word o) = (ms (j+1)).store.root? (.word o) := by
    have agree := batch.batch.installed.agrees ⟨.word o, []⟩ (by
      intro _ _ _ eq
      cases eq)
    exact agree.2 _ (ov_covers_refl _)
  rw [same] at present
  obtain ⟨point, act⟩ := firstFrame (f := f) L batch lookup (by rw [top]; rfl)
  exact ⟨point, act, Option.isSome_iff_exists.mp (wordAtCut path present)⟩

#print axioms launchedWord

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem joiningBindings {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches code env (Machine.start code) m) :
    ∀ s x, m.strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next →
      ∀ cl ∈ cells, ∃ act name, cl.cell.root = .binding act name := by
  refine reaches_invariant (fun u : Machine SourcePt =>
    ∀ s x, u.strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next →
      ∀ cl ∈ cells, ∃ act name, cl.cell.root = .binding act name) ?_ ?_ reach
  · intro s x look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  intro a b src past ih step s x look ids cells next mode cl mem
  rcases SerialJoins.records past step look with
    same | ⟨y, _, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
  · exact ih s x same ids cells next mode cl mem
  · rcases entered ids cells next mode with ⟨_, eq⟩ |
      ⟨active, idle, _, _, f, fs, store, evs, ctl, frames, row, how⟩
    · exact ih s y old ids cells next (eq.symm.trans mode) cl mem
    rcases how with ⟨rfl, _⟩ | ⟨entries, rfl, _⟩
    · cases mem
    have site : AtSite code.code a y f entries cells next :=
      ⟨Lineage.lookupSelf old, idle, active, ⟨fs, frames⟩, store, evs, row⟩
    exact (SiteCode.binding_cell site mem).1
  · exact (never ids cells next mode).elim
  · rw [run] at mode
    cases mode

/-- A nested launch adds binding cells before its inherited redirects.
The invariant concerns the sources of redirects, even after a join. -/
private theorem redirectBindings {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches code env (Machine.start code) m) :
    ∀ z ∈ m.strands, ∀ e ∈ z.redirect, ∃ act name, e.1.root = .binding act name := by
  refine reaches_invariant (fun u : Machine SourcePt =>
    ∀ z ∈ u.strands, ∀ e ∈ z.redirect, ∃ act name, e.1.root = .binding act name) ?_ ?_ reach
  · intro z hz e he
    cases List.mem_singleton.mp hz
    cases he
  intro a b src past ih step z hz e he
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, now, fol, all⟩ | same
  · have prior := ih x (List.mem_of_find?_eq_some get) e
    rcases all z hz with was | rfl | born
    · exact ih z was e he
    · rw [fol.same.redirect] at he
      exact prior he
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · rw [empty] at he
      cases he
    rw [shape, ReplayPlaces.redirectOf, fol.same.redirect] at he
    rcases List.mem_append.mp he with added | inherited
    · obtain ⟨i, hi, rfl⟩ := (JoinProtection.inLayer (z := z.id) (cells := cells)).mp added
      exact joiningBindings (past.tail step) _ X now ids cells next mode _ (List.getElem_mem hi)
    · exact prior inherited
  · rw [same] at hz
    exact ih z hz e he

theorem wordReached {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {child : Strand SourcePt} {y : StrandId} (reach : Reaches code env (Machine.start code) m)
    (lookup : m.strand? y = some child) (o : ObjId) :
    child.reached ⟨.word o, []⟩ = ⟨.word o, []⟩ := by
  unfold Strand.reached Place.redirectBy
  split
  · rename_i cell copy found
    have mem := List.mem_of_find?_eq_some found
    rw [ReplayPlaces.redirectOf] at mem
    obtain ⟨act, name, eq⟩ := redirectBindings reach child (List.mem_of_find?_eq_some lookup) _ mem
    have hit := List.find?_some found
    change cell.covers ⟨.word o, []⟩ = true at hit
    obtain ⟨_, _, part, over⟩ := (CellPlaces.covers_iff _ _).mp hit
    have bad : Root.word o = .binding act name := (ov_covers_iff.mp over).1.trans (part.root.trans eq)
    cases bad
  · rfl

/-- The supplied claim names the word directly. Recover the operands at
the actual cut without an extra hypothesis about the child's redirects. -/
theorem launchedClaim {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st child : Strand SourcePt}
    {g f : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {y : StrandId} {k : MemberKey} (w : Witness R)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (words : StarterWords w src (ms j) st)
    {place : Place} {o : ObjId} {ty : R.BodyTy}
    (handle : (ms j).store.get? place = some (.owned (.handle o)))
    (address : RowEdit.addressTy (R.cells src) (ms j).store
      (stackRootTy (R.bodies src) w.nodeOf (readFrames w.nodeOf st.frames) (ms j).store) place = some ty)
    (names : (R.cells src).namesWord ty = true)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {update : Held → Option Held} {next : Held → Row SourcePt}
    {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.claim ⟨.word o, []⟩ update next) t events) :
    let dest := child.reached ⟨.word o, []⟩
    ({kind := .write, place := dest, claim := true} : Access).admitted child.writes = true ∧
    ∃ old, t.get? dest = some old ∧
      ∀ v, update old = some v → match v with
        | .owned value => t.takesAt dest value = true
        | .ref .. | .range .. => dest.path = [] := by
  have reached := L.begins.begins.running.1.tail (s := .strand st.id) L.begins.begins.step
  have word := wordReached reached lookup o
  obtain ⟨_, _, h, get⟩ := launchedWord w L batch words handle address names lookup top .entry
  exact claimWord path word (Option.isSome_iff_exists.mpr ⟨h, get⟩)

#print axioms wordReached
#print axioms launchedClaim

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem loopEntry {prm : RowParams} {src : Source} {site : SourceSite}
    {fn : SourceFn} {pt : SourcePt} {act : ActId} {es : Entries} {cs : List Cell} {q : SourcePt}
    (found : src.fn? site.fn = some fn) (loop : site.form ≠ .run)
    (launched : siteRow prm src site pt act = .finish (.overlap es cs q))
    (i : Nat) (index : i < es.length) :
    ∃ pi pos phase passed lo hi refs inside,
      posInfo fn site.first = some pi ∧
      enterWith fn.body site.first 0 = some ((pos,phase),passed) ∧
      pt.caller = some (.launch (some (lo,hi)) refs inside) ∧
      i < (hi - lo).toNat ∧
      let w := loopMember site.fn fn pt.inside act site.first pi (pt.refs.map (·.1))
      es[i].1 = w.next {fn := site.fn, pos, phase} ∧
      es[i].2 = (loopBinder pi.stmt site.first, Held.owned (.int 64 false (lo + i))) ::
        (w.inputs ++ pt.refs) := by
  cases form : site.form with
  | run => exact absurd form loop
  | loop | certified =>
    simp only [siteRow, found, form] at launched
    split at launched
    · rename_i pi first passed lo hi refs inside info into saved
      obtain ⟨pos,phase⟩ := first
      cases launched
      exact ⟨pi,pos,phase,passed,lo,hi,refs,inside,info,into,saved,by simpa using index,by simp⟩
    · cases launched

/-- The same index selects a statement's source position and its frame.
Loop iterations share a static member but receive different bindings. -/
theorem indexedEntry {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) :
    ∃ fn m, code.code.base.source.fn? site.fn = some fn ∧
      site.solo[if site.form == .run then k.index else 0]? = some m ∧
      f.act = (y,0) ∧
      ((∃ pos, site.form = .run ∧ m = .statement site.first pos ∧
        site.positions[k.index]? = some pos ∧
        siteMember code.code.base.params code.code.base.source site fn g.point.inside g.act
          g.point.refs pos = .ok (f.point, (es[k.index]'L.index).2)) ∨
       (site.form ≠ .run ∧ m = .iteration site.first ∧
        ∃ pi pos phase passed lo hi refs inside,
          posInfo fn site.first = some pi ∧
          enterWith fn.body site.first 0 = some ((pos,phase),passed) ∧
          g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
          k.index < (hi - lo).toNat ∧
          let w := loopMember site.fn fn g.point.inside g.act site.first pi (g.point.refs.map (·.1))
          f.point = w.next {fn := site.fn, pos, phase} ∧
          (es[k.index]'L.index).2 = (loopBinder pi.stmt site.first, Held.owned (.int 64 false (lo + k.index))) ::
            (w.inputs ++ g.point.refs))) :=
by
  obtain ⟨point, act⟩ := firstFrame (f := f) L batch lookup (by rw [top]; rfl)
  by_cases form : site.form = .run
  · obtain ⟨fn, pos, found, atPos, made⟩ := runAt L atSite form
    refine ⟨fn, .statement site.first pos, found, ?_, act, .inl ⟨pos, form, rfl, atPos, ?_⟩⟩
    · simp [SourceSite.solo, form, atPos]
    · rw [point]
      exact made
  · obtain ⟨s, here, ⟨fn, found, _⟩, _, row⟩ := sourceLaunchRow L
    have eq := Option.some.inj (here.symm.trans atSite)
    subst s
    refine ⟨fn, .iteration site.first, found, ?_, act, .inr ⟨form, rfl, ?_⟩⟩
    · cases kind : site.form with
      | run => exact absurd kind form
      | loop | certified => simp [SourceSite.solo, kind]
    · rw [point]
      exact loopEntry found form row k.index L.index

#print axioms indexedEntry

end Kernel.MemberEntry
