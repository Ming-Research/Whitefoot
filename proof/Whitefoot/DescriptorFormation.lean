module

public import Whitefoot.StateTypes
public import Whitefoot.CoverCheck
public import Whitefoot.StateProof.Basics
public import Whitefoot.TypeProof.Segments
public import Whitefoot.StateSource
public import Whitefoot.TypingWalk
public import Whitefoot.DescriptorShape

/-! # Formation of ordinary descriptor borrows [REF-4] -/

@[expose] public section


namespace Kernel.DescriptorFormation

variable {T Q : Type} {tc : TypeCells T} {s : Store} {p : Place} {t : T}
  {get : String → Option Held} {x : String} {i n h c lo hi : Nat} {keys : List Place}

theorem word (small : i < 2^64) : selectorWord (.owned (.int 64 false i)) = some i := by
  simp [selectorWord]; omega

theorem bounds {ps : Parts} {flag : Bool} {tag : Nat}
    (first : ps.get? i = some (some (.int 64 false lo)))
    (last : ps.get? (i+1) = some (some (.int 64 false hi)))
    (order : lo ≤ hi) (small : hi < 2^64) :
    RunSelector.segment.extent i (.owned (.agg flag tag ps)) = some (lo,hi) := by
  have low := word (Nat.lt_of_le_of_lt order small)
  have high := word small
  unfold RunSelector.extent
  refine Option.bind_eq_some_iff.2 ⟨.int 64 false lo, by rw [first]; rfl, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨lo, low, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨.int 64 false hi, by rw [last]; rfl, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨hi, high, ?_⟩
  simp [guard, order]

theorem missing {ps : Parts} {flag : Bool} {tag : Nat}
    (past : ps.get? (i+1) = none) :
    RunSelector.segment.extent i (.owned (.agg flag tag ps)) = none := by
  cases e : (ps.get? i).join with
  | none => simp [RunSelector.extent, e]
  | some v => simp [RunSelector.extent, e, past]

open L3

private theorem adjacent : ∀ (ns : List Nat) (i n : Nat), ns[i]? = some n →
    (boundariesOf ns)[i]? = some (ns.take i).sum ∧
    (boundariesOf ns)[i+1]? = some ((ns.take i).sum + n) ∧ (ns.take i).sum + n ≤ ns.sum
  | [], _, _, h => by cases h
  | m :: ns, 0, n, h => by
    cases h
    obtain ⟨tail,e⟩ := boundaries_cons ns
    simp [boundariesOf,e]
  | m :: ns, i+1, n, h => by
    obtain ⟨a,b,le⟩ := adjacent ns i n h
    simp [boundariesOf,List.getElem?_map,a,b,List.take_succ_cons,Nat.add_assoc,le]

/-- For every constructed table, including repeated boundaries and
the past-the-end index, the two machine words give exactly the
interval used by the state cells. -/
theorem constructed (ns : List Nat) (fill : Owned) (i : Nat) (small : ns.sum < 2^64) :
    ((segmentsMake ns fill).at? [Layout.bounds]).bind
      (fun v => RunSelector.segment.extent i (.owned v)) =
      checkedExtent segmentsLengths (segmentsMake ns fill) i := by
  rw [make_bounds,checked_make]
  cases e : ns[i]? with
  | none =>
    have past := List.getElem?_eq_none_iff.1 e
    rw [extent_none ns i past]
    apply missing (i := i) (flag := false) (tag := 0)
    rw [StateProof.get?_ofList]
    apply List.getElem?_eq_none
    have len : (boundariesOf ns).length = ns.length + 1 := by
      clear e past small
      induction ns with
      | nil => rfl
      | cons m ns ih => simp [boundariesOf,ih]
    rw [List.length_map,len]
    omega
  | some n =>
    obtain ⟨a,b,le⟩ := adjacent ns i n e
    rw [extent_get ns i n e]
    apply bounds (i := i) (flag := false) (tag := 0)
    · rw [StateProof.get?_ofList,List.getElem?_map,a]; rfl
    · rw [StateProof.get?_ofList,List.getElem?_map,b]; rfl
    · omega
    · exact Nat.lt_of_le_of_lt le small

theorem all (small : c < 2^64) :
    RunSelector.all.extent 0 (.owned (.int 64 false c)) = some (0,c) := by
  simp [RunSelector.extent, word small]

theorem page {size : Nat} (small : n < 2^64) :
    (RunSelector.page size).extent i (.owned (.int 64 false n)) =
      if 0 < size ∧ i * size < n then some (i * size,min ((i+1)*size) n) else none := by
  by_cases ok : 0 < size ∧ i * size < n <;> simp [RunSelector.extent, word small, ok, guard]

/-- A proved index bound rules out the missing-extent branch for a
constructed table. This includes a last segment of length zero. -/
theorem segment_present (ns : List Nat) (fill : Owned) (small : ns.sum < 2^64) (inside : i < ns.length) :
    ((segmentsMake ns fill).at? [Layout.bounds]).bind
      (fun v => RunSelector.segment.extent i (.owned v)) =
        some ((ns.take i).sum, (ns.take i).sum + ns[i]) := by
  rw [constructed ns fill i small, checked_make, extent_get ns i ns[i] (List.getElem?_eq_getElem inside)]

theorem page_present {size : Nat} (small : n < 2^64) (positive : 0 < size) (inside : i * size < n) :
    (RunSelector.page size).extent i (.owned (.int 64 false n)) =
      some (i * size, min ((i+1)*size) n) := by
  rw [page small, ite_eq_left ⟨positive,inside⟩]

theorem read {d : DescriptorBorrow} {q : KeyedPlace} {idx : Held}
    (ok : selectorWord idx = some i) (k : Held → Row Q) :
    withDescriptor d q idx k =
      .read (q.place.below [d.selector.word]) fun v =>
        match d.selector.extent i v with
        | none => .outside "a run past the elements of the run it is taken of"
        | some (l,u) => withRun (some d.sub) q.borrowed (.owned (.int 64 false l))
            (.owned (.int 64 false u)) k := by
  simp only [withDescriptor, ok]
  rfl

theorem slots {sub : Subscript} {q : KeyedPlace} (order : lo ≤ hi) (k : Held → Row Q) :
    withRun (some sub) q.borrowed (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) k =
      let select := fun a b => k (.range (q.place.run.advance lo) (slotPlaces sub q.place a b (offsets lo hi)) q.keys)
      if sub.reads then
        .read (q.place.below [Layout.head]) fun
          | .owned (.int 64 false a) =>
            .read (q.place.below [Layout.cap]) fun
              | .owned (.int 64 false b) => select a.toNat b.toNat
              | _ => .outside "a capacity that is no u64"
          | _ => .outside "a head that is no u64"
      else select 0 0 := by
  simp only [withRun, KeyedPlace.borrowed, Int.toNat_natCast, ite_eq_right (Nat.not_lt.mpr order)]
  rfl

theorem ordered (sub : Subscript) (p : Place) (h c lo hi : Nat) :
    let es := slotPlaces sub p h c (offsets lo hi)
    es.length = hi - lo ∧ ∀ j < hi - lo,
      es[j]? = some (p.below (Layout.slotPath (sub.slot h c (lo+j)))) := by
  simp [slotPlaces, offsets, Nat.add_comm]
  intro j hj
  exact ⟨j,by simp [hj],rfl⟩

theorem segment_selection {v : Owned} (seg : tc.segmented t = true)
    (atIndex : offsetIn get x = some i) (value : s.get? p = some (.owned v))
    (metadata : descriptor s p = some (n,h,c)) (selected : tc.segmentExtent t v i = some (lo,hi)) :
    selectionAt tc s p t get (.segment x) keys =
      some (.range (p.run.advance lo) (slotPlaces (tc.subscript t) p h c (offsets lo hi)) keys) := by
  simp [selectionAt, selectorPlaces, seg, atIndex, selStep, value, metadata, selected, guard]

theorem all_selection (seg : tc.segmented t = true) (metadata : descriptor s p = some (n,h,c)) :
    selectionAt tc s p t get .all keys =
      some (.range p.run (slotPlaces (tc.subscript t) p h c (offsets 0 c)) keys) := by
  simp [selectionAt, selectorPlaces, seg, selStep, metadata, guard]

theorem page_selection (atIndex : offsetIn get x = some i) (metadata : descriptor s p = some (n,h,c))
    (ok : 0 < tc.pageSize t ∧ i * tc.pageSize t < n) :
    selectionAt tc s p t get (.page x) keys =
      some (.range (p.run.advance (i * tc.pageSize t)) (slotPlaces (tc.subscript t) p h c
        (offsets (i * tc.pageSize t) (min ((i+1)*tc.pageSize t) n))) keys) := by
  simp [selectionAt, selectorPlaces, atIndex, selStep, metadata, ok.1, ok.2, guard]

theorem initialized {σ : StateSetting} {ty : σ.Ty} {es : List Place} {sel : RunSelector}
    (checked : captureTyped σ ty (sel.capture x).mode? s p (.range p.run es keys) = true) :
    ∃ el, σ.element ty = some el ∧ ∀ q ∈ es, ∃ w, ownedAt s q = some w ∧ typedHeld σ (.owned w) el = true := by
  simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at checked
  obtain ⟨el,e,each⟩ := checked.2
  exact ⟨el,e,fun q mem => (each q mem).2⟩

theorem contiguous (sel : RunSelector) (i : String) :
    (sel.capture i).mode? = some .contiguous := by cases sel <;> rfl

/-- The state checks the cell element type even if the selected list
is empty. It also checks the exact captured value and the length term. -/
theorem checked {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {name root : String} {path : SPath} {ty : σ.Ty} {sel : RunSelector} {extent : Term}
    (valid : rangeAt σ st v a name root path ty (sel.capture x) extent = true) :
    ∃ tc ver t target cell el b ks run len,
      σ.rangeCells = some tc ∧ st.rootVer root = some ver ∧
      ((st.tyOf ver).bind fun u => pathTy σ u (path.canonical st.canon)) = some t ∧
      σ.referent ty = some target ∧ tc.elem t = some cell ∧ σ.element target = some el ∧
      σ.sameTy cell el = true ∧
      selectionAt tc a.store b t (contentIn (evalAll σ v st)) (sel.capture (st.canon x)) ks = some run ∧
      v.own name = some run ∧ captureTyped σ target (some .contiguous) a.store b run = true ∧
      derefStep run .len = some (.inr len) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) extent =
        some (Int.ofNat len) := by
  have eq : (sel.capture x).canonical st.canon = sel.capture (st.canon x) := by cases sel <;> rfl
  unfold rangeAt at valid
  dsimp only [Id.run, pure, bind] at valid
  rw [eq] at valid
  split at valid <;> try (cases valid; done)
  rename_i tc cells
  split at valid <;> try (cases valid; done)
  rename_i target ref
  split at valid <;> try (cases valid; done)
  rename_i el elem
  split at valid <;> try (cases valid; done)
  rename_i ver version
  split at valid <;> try (cases valid; done)
  rename_i t baseTy
  split at valid <;> try (cases valid; done)
  rename_i cell cellTy
  split at valid <;> try (cases valid; done)
  split at valid <;> try (cases valid; done)
  split at valid <;> try (cases valid; done)
  rename_i source _
  split at valid <;> try (cases valid; done)
  rename_i b _
  split at valid <;> try (cases valid; done)
  rename_i run selected
  split at valid <;> try (cases valid; done)
  rename_i len length
  simp only [Bool.and_eq_true, beq_iff_eq, contiguous] at valid
  exact ⟨tc,ver,t,target,cell,el,b,source.selectors,run,len,cells,version,baseTy,ref,cellTy,elem,
    valid.1.1.1,selected,sameHeld_eq valid.1.2,valid.1.1.2,length,valid.2⟩

/-- Formation combines the source kind with the state capture. The
ordinary state check alone only compares element types. -/
def descriptorAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (name root : String) (path : SPath) (ty : σ.Ty) (sel : RunSelector) (index : String) (extent : Term) : Bool :=
  (σ.referent ty).any (contiguousTarget σ) &&
    rangeAt σ st v a name root path ty (sel.capture index) extent

theorem kind {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {name root : String} {path : SPath} {ty : σ.Ty} {sel : RunSelector} {extent : Term}
    (valid : descriptorAt σ st v a name root path ty sel x extent = true) :
    ∃ target tc, σ.referent ty = some target ∧ σ.rangeCells = some tc ∧ tc.run target = true ∧
      tc.rangeKind target = some .contiguous ∧
      rangeAt σ st v a name root path ty (sel.capture x) extent = true := by
  obtain ⟨typed, capture⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨target, ref, view⟩ := (Option.any_eq_true _ _).mp typed
  obtain ⟨tc, cells, both⟩ := (Option.any_eq_true _ _).mp view
  obtain ⟨run, k⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨target, tc, ref, cells, run, eq_of_beq k, capture⟩

/-- In a reading of a parameter, the place equation independently
gives the slot type for a segment and the run type for a page. Both
agree with the expression by the source borrow equation. -/
theorem parameter_descriptor {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (types : TypesRead src prm sp) {f : SourceFn} (hf : f ∈ src.fns) {sig : EntrySig σ} (he : sp.entry f = some sig)
    {b : String} {ty : σ.Ty} {byRef : Bool} (hb : (b, ty, byRef) ∈ sig.params) {pos : SPos} {ks : List Tree}
    (hx : (pos, placeExpr (.node "place" ks)) ∈ typedExprs f) (hm : measured? prm src (.node "place" ks) = none)
    (he' : entriesBorrow? (prm.key src) (.node "place" ks) = none) {held : Bool} {path : SPath}
    (hp : placeParts f pos (.node "place" ks) = some (b, held, path))
    {e : Tree} {bt : σ.Ty} {d : DescriptorBorrow} (mem : (pos,e) ∈ typedExprs f)
    (bor : borrowedOutright e = some (.node "place" ks))
    (desc : descriptorBorrow? (prm.storage src) (.node "place" ks) = some d)
    (typed : sp.exprTy f pos e = some bt) :
    ∃ pageTy target el, PageTypes (σ := σ) pageTy ∧ σ.referent bt = some target ∧
      contiguousTarget σ target = true ∧ σ.element target = some el ∧
      reachedTy pageTy (some ty) held path = some (match d.selector with | .page _ => target | _ => el) := by
  obtain ⟨pageTy,pages,t,reached,stored⟩ := types.parameter_place hf he hb hx hm he' hp
  obtain ⟨target,ref,view⟩ := types.borrows f hf _ mem _ _ bor typed
  unfold BorrowTarget at view
  rw [desc] at view
  obtain ⟨kind,el,same,place⟩ := view
  exact ⟨pageTy,target,el,pages,ref,kind,same,reached.trans (stored.symm.trans place)⟩

/-- The type component is discharged by the source borrow equation. -/
theorem of_borrow {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {name root : String} {path : SPath} {ty : σ.Ty} {extent : Term} {d : DescriptorBorrow}
    {src : Source} {prm : RowParams} {sp : SourceStateParams σ} (types : TypesRead src prm sp)
    {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} {e p : Tree} (mem : (pos,e) ∈ typedExprs f)
    (borrow : borrowedOutright e = some p) (desc : descriptorBorrow? (prm.storage src) p = some d)
    (typed : sp.exprTy f pos e = some ty)
    (valid : rangeAt σ st v a name root path ty (d.selector.capture x) extent = true) :
    descriptorAt σ st v a name root path ty d.selector x extent = true := by
  obtain ⟨target, ref, view⟩ := types.borrows f hf _ mem p ty borrow typed
  change BorrowTarget prm sp src f pos p target at view
  unfold BorrowTarget at view
  rw [desc] at view
  exact Bool.and_eq_true_iff.mpr ⟨(Option.any_eq_true _ _).mpr ⟨target,ref,view.1⟩,valid⟩

theorem tape [DecidableEq T] (tc : TypeCells T) (d : DescriptorBorrow) (rest : Tape T) :
    let w := some (Kind.value tc.word)
    let first := match d.selector with | .segment => none | _ => w
    Walk.run (Walk.descriptor tc d) (first :: if d.sub.reads then w :: w :: rest else rest) =
      .ok (.run false, rest) := by
  have step (why : String) (xs : Tape T) (o : Nat) :
      (ExceptT.run (Walk.word tc why)).run ⟨some (.value tc.word) :: xs,o,[]⟩ =
        (.ok (),⟨xs,o+1,[]⟩) := by
    change (ExceptT.run (if Kind.value tc.word = Kind.value tc.word then pure ()
      else Walk.outside why : Walk T Unit)).run ⟨xs,o+1,[]⟩ = _
    rw [ite_eq_left rfl]
    rfl
  have skip (xs : Tape T) :
      (ExceptT.run (Walk.skip : Walk T Unit)).run ⟨none :: xs,0,[]⟩ =
        (.ok (),⟨xs,1,[]⟩) := rfl
  have runBind {A B : Type} (w : Walk T A) (k : A → Walk T B) (s : WalkState T) :
      (ExceptT.run (w >>= k)).run s =
        match (ExceptT.run w).run s with
        | (.ok a, t) => (ExceptT.run (k a)).run t
        | (.error why, t) => (.error why, t) := by
    simp only [ExceptT.run_bind, StateT.run_bind]
    cases (ExceptT.run w).run s with
    | mk res t => cases res <;> rfl
  cases e : d.selector <;> cases r : d.sub.reads <;>
    simp only [Walk.run, Walk.descriptor, e, Walk.slot, r, runBind,
      skip, step, Bool.false_eq_true, ↓reduceIte] <;> rfl

end Kernel.DescriptorFormation
