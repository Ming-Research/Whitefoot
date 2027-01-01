module

public import Whitefoot.DescribeProof.ClauseReads.RootsLive
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.WaysKept.Arguments
public import Whitefoot.OwnProofs.CreationTrail
public import Whitefoot.OwnProofs.RowTyped
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.OwnProofs.StartStep
public import Whitefoot.ViewsProof.Arguments

/-!
# The places an activation begins with (#2136)

`enters`: each place a reference parameter begins with is one that steps of the
types lead to, or a word of such a place where the row writes nothing through the
parameter (`ArgumentsLed`).

An activation is the program's first, whose arguments the entry's realization types
in the store the execution starts with, or a row called or started it
(`first_origin`), or replaced another activation by it. A call's row is checked
against chapter 7's node, which types what each reference parameter gets in the store
the row leaves (`rowCallArguments`), and so is a transfer's (`tailValues`), whose
pending releases keep what the arguments select (`clearing_bound`); a
started function has no reference parameter (`StartArgs.own`). Each time the
place is typed from the root of another activation or of an object (`row_gave`), and
binding the arguments changes no such root, so the steps lead there in the store the
activation reads first (`arguments_hold`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace WaysKept

open _root_.Kernel.DescribeProof.Formed

/-! ## The types of the roots -/

section Roots

variable {σ : StateSetting} {Ty P : Type} {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty}
  {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}

/-- The setting has a type for each root chapter 7 types. -/
theorem root_typed (types : PlaceTypes σ tc ownType placeTy prog nodeOf) {frames : List (Frame P)} {store : Store}
    {r : Root} {s : Ty} (h : stackRootTy prog nodeOf frames store r = some s) : ∃ u, placeTy u = some s := by
  cases r with
  | binding a x =>
    simp only [stackRootTy] at h
    split at h
    · split at h
      · rename_i t declared
        cases h
        obtain ⟨b, body, decl⟩ := Option.bind_eq_some_iff.1 declared
        obtain ⟨⟨k, _⟩, _, body⟩ := Option.bind_eq_some_iff.1 body
        exact types.bindings b (List.mem_of_getElem? (show prog[k]? = some b from body)) x _ decl
      · cases h
    · simp only [NodeMap.callerTy] at h
      split at h
      · exact types.caller x s h
      · cases h
  | state o =>
    simp only [stackRootTy] at h
    obtain ⟨g, _, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨b, body, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨k, _⟩, _, body⟩ := Option.bind_eq_some_iff.1 body
    obtain ⟨x, found, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i t decl
      cases h
      exact types.atomics b (List.mem_of_getElem? (show prog[k]? = some b from body)) x
        (List.mem_of_find?_eq_some found) _ decl
    · cases h
  | constant x =>
    simp only [stackRootTy] at h
    obtain ⟨b, mem, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.1 h
    exact types.constants b mem c (List.mem_of_find?_eq_some found)
  | word _ => cases h
  | frozen _ => cases h

/-- One place type map suffices for the stack and for the frozen
declarations actually recorded on this path to the call. -/
theorem roots_with_frozen {C : Type} [Code C P] [DecidableEq Ty] {run : SeqRun C P Ty}
    {m : Machine P} {H : List (ObjId × ObjKind × Ty)} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (types : PlaceTypes σ tc ownType placeTy run.prog run.nodeOf)
    (real : run.RealizesOn on over) (past : ∀ u, run.StrictlyBefore m u → on u)
    (trail : HandleTypes.Trail run m H)
    (initial : ∀ o t, StartedWith run.code run.nodeOf o (.frozen, t) → ∃ u, placeTy u = some t)
    (created : ∀ before s o t, HandleTypes.Creates run before s o (.frozen, t) → ∃ u, placeTy u = some t)
    (frames : List (Frame P)) (store : Store) :
    ∀ r t, HandleTypes.withFrozen (stackRootTy run.prog run.nodeOf frames store) H r = some t →
      ∃ u, placeTy u = some t := by
  intro r t lookup
  have ordinary : ∀ q, stackRootTy run.prog run.nodeOf frames store q = some t → ∃ u, placeTy u = some t :=
    fun _ h => root_typed types h
  cases r with
  | frozen o =>
    have mem := (trail.frozen_type real (stackRootTy run.prog run.nodeOf frames store) o t past).mp lookup
    rcases trail.declaration o (.frozen, t) mem with start | ⟨before, _, s, made, _, _⟩
    · exact initial o t start
    · exact created before s o t made
  | binding a x => exact ordinary (.binding a x) lookup
  | state o => exact ordinary (.state o) lookup
  | constant x => exact ordinary (.constant x) lookup
  | word o => exact ordinary (.word o) lookup

/-- A call uses one history for all its arguments. The source at each
operand cut supplies the exact root type, including for the base of an
empty range. Only the ordinary part of the map comes from the final stack. -/
theorem call_selections {C : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {H : List (ObjId × ObjKind × Ty)} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (real : d.R.RealizesOn on over) (past : ∀ u, d.R.StrictlyBefore d.m u → on u)
    (trail : HandleTypes.Trail d.R d.m H)
    (count : StrandCount.Count d.R (fun _ => 0) d.m (some H))
    (rows : d.R.RowsKeepHandleTypesAt d.m) (plain : literalsWithoutHandles d.R.prog = true)
    {entry resume : P} {bindings : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry bindings dests resume)
    {fa : Nat} {cb : Body Ty} (enter : d.R.nodeOf entry = some (fa, 0)) (body : d.R.prog[fa]? = some cb) :
    ∀ x t v, (x, t, BindMode.ref) ∈ cb.params → (x, v) ∈ bindings →
      ∃ z, v.sel? = some z ∧ argSelection d.R.tc d.store
        (HandleTypes.withFrozen (d.R.rootTy d.st.frames d.store) H) cb x t z = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, f, e, ws, _, _, point, last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  have eq : f = fa := (Prod.mk.inj (Option.some.inj (point.symm.trans enter))).1
  subst f
  obtain ⟨⟨_, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨_, before, prior, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast last
  have kept : HandleTypes.Kept d.toRowRun := by
    unfold HandleTypes.Kept
    rw [d.toRowWhole.snapshot_eq]
    exact rows _ _ _ _ _ _ _ _ _ _ _ d.running d.point d.toRowWhole.nodeAtNode d.toRowWhole.ran
  have quiet : evWrites d.widths d.context (d.captures d.node.evs.dropLast).input d.snapshot
      (RowEvent.accesses d.events) d.node.evs.dropLast.length (d.captures d.node.evs.dropLast).accesses e = [] := by
    cases e <;> first | rfl | cases callee
  let base := d.R.rootTy d.st.frames d.store
  let T := HandleTypes.withFrozen base H
  have history : ∀ o t, (o, ObjKind.frozen, t) ∈ H → T (.frozen o) = some t :=
    fun o t => (trail.frozen_type real base o t past).mpr
  intro x t v param mem
  obtain ⟨n, atParam⟩ := List.mem_iff_getElem?.mp param
  obtain ⟨v', mem', i, p, rfl, actual, declared, arg, _⟩ := call.atParam bind atParam
  have same := Option.some.inj ((bind.lookup mem').symm.trans (bind.lookup mem))
  subst v'
  obtain ⟨now, z, snapshot, source, placed⟩ := d.toRowWhole.referenceSource last callee body actual atParam
  have eval := call.evaluation (d := d) last callee cut i snapshot
    (rt := d.typesIn now (d.captures d.node.evs.dropLast) p) fun _ => d.toRowRun.typesIn_of
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  have sel := ((call.origin actual declared arg).replay (d := d) cut eval law source arg).1
  refine ⟨z, sel, ?_⟩
  cases side : z.storage.root.isFrozen with
  | false =>
    obtain ⟨z', sel', checked, _⟩ :=
      call.argumentPlaced (d := d) last callee body cut good shared facts actual atParam declared arg
    have equal : z' = z := Option.some.inj (sel'.symm.trans sel)
    subst z'
    have agree : T z.storage.root = base z.storage.root := by
      cases hr : z.storage.root <;> first | rfl | simp [hr, Root.isFrozen] at side
    unfold argSelection
    rw [RowEdit.selectionTyped_root agree, RowEdit.selectionPlaced_root agree]
    simpa only [argPlaced, side, Bool.false_or] using checked
  | true =>
    have typed := count.typed H rfl
    have sound := HandleTypes.argument_sound (d := d) (callBeginsNothing (d := d) last callee)
      plain count.registry typed (fun o u w a b => trail.once real o u w a b past) kept
      (StructuralRow.split_last last) cut quiet eval.first
    obtain ⟨located, _⟩ := HandleTypes.argument_frozen (d := d) typed sound history placed side eval.last
    cases writes : cb.writesParam x with
    | false => exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by simp [writes], located⟩))
    | true =>
      refine Bool.or_eq_true_iff.mpr (.inl ?_)
      cases z with
      | elems b es => rwa [selectionPlaced_elems] at located
      | one q =>
        rcases selectionPlaced_one.mp located with addr | ⟨_, _⟩
        · exact beq_iff_eq.mpr addr
        -- Only the descriptor alternative remains. The current row comparison
        -- lists a place for every write through a single reference.
        obtain ⟨r, member, hit⟩ := List.any_eq_true.mp writes
        obtain ⟨name, cat⟩ := Bool.and_eq_true_iff.mp hit
        have name : r.path.param = x := beq_iff_eq.mp name
        have physical : q.below r.path.below ∈ heldRowPlaces r.path (some v) := by
          cases v with
          | ref a ks =>
            cases sel
            rw [heldRowPlaces_ref]
            exact List.mem_singleton_self _
          | _ => cases sel
        have outside := d.calleeWriteUnfrozen last callee body member (beq_iff_eq.mp cat)
          (i := i) (p := p) (v := v) ⟨⟨t, by rw [name]; exact atParam, declared⟩, actual, arg⟩ physical
        exact absurd side (by change q.root.isFrozen = false at outside; exact Bool.eq_false_iff.mp outside)

open Classical in
/-- A type of the setting for each root chapter 7 types. -/
noncomputable def rootType (placeTy : σ.Ty → Option Ty) (rt : Root → Option Ty) (r : Root) : Option σ.Ty :=
  if h : ∃ u s, rt r = some s ∧ placeTy u = some s then some h.choose else none

theorem rootType_match {rt : Root → Option Ty} (typed : ∀ r s, rt r = some s → ∃ u, placeTy u = some s) :
    RootsMatch placeTy rt (rootType placeTy rt) := by
  intro r s h
  obtain ⟨u, hu⟩ := typed r s h
  have ex : ∃ u s, rt r = some s ∧ placeTy u = some s := ⟨u, s, h, hu⟩
  refine ⟨ex.choose, ?_, ?_⟩
  · unfold rootType
    split
    · rfl
    · rename_i no
      exact absurd ex no
  · obtain ⟨s', h', hu'⟩ := ex.choose_spec
    rw [h] at h'
    cases h'
    exact hu'

theorem rootType_none {rt : Root → Option Ty} {r : Root} (h : rt r = none) : rootType placeTy rt r = none := by
  unfold rootType
  split
  · rename_i ex
    obtain ⟨_, _, some_, _⟩ := ex
    rw [h] at some_
    cases some_
  · rfl

/-- The type of each root of the store an activation begins with: a parameter's own,
and those of the store its arguments are typed in. -/
def beginType (sig : EntrySig σ) (act : ActId) (T : Root → Option σ.Ty) : Root → Option σ.Ty
  | .binding a x => if a = act then (sig.params.find? (·.1 == x)).map (·.2.1) else T (.binding a x)
  | r => T r

theorem find_param {α : Type} : ∀ {l : List (String × α)}, (l.map (·.1)).Nodup → ∀ {x : String} {v : α}, (x, v) ∈ l →
    l.find? (·.1 == x) = some (x, v)
  | [], _, _, _, mem => by cases mem
  | (y, w) :: rest, nodup, x, v, mem => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.1 mem with same | mem
    · cases same
      simp
    · have ne : (y == x) = false := by
        refine beq_eq_false_iff_ne.2 fun eq => nodup.1 ?_
        rw [show (y, w).1 = x from eq]
        exact List.mem_map.2 ⟨_, mem, rfl⟩
      rw [List.find?_cons]
      simp only [ne]
      exact find_param nodup.2 mem

end Roots

/-! ## Steps in another store -/

section Lift

variable {σ : StateSetting} {T T' : Root → Option σ.Ty} {s t : Store}

/-- Steps lead to a place in each store that has what the first has below the roots
typed there. -/
theorem led_lift (roots : ∀ r ty, T r = some ty → T' r = some ty ∧ ∀ path, t.get? ⟨r, path⟩ = s.get? ⟨r, path⟩)
    {p : Place} {el : σ.Ty} (led : PlaceLed σ T s p el) : PlaceLed σ T' t p el := by
  obtain ⟨ty, root, leads⟩ := led
  obtain ⟨same, get⟩ := roots _ _ root
  have tags : tagsAt t ⟨p.root, []⟩ = tagsAt s ⟨p.root, []⟩ := by
    funext r
    have at_ : t.get? ((⟨p.root, []⟩ : Place).below r) = s.get? ((⟨p.root, []⟩ : Place).below r) := get _
    simp only [tagsAt, tagAt, ownedAt, at_]
  exact ⟨ty, same, by rw [tags]; exact leads⟩

theorem word_lift (roots : ∀ r ty, T r = some ty → T' r = some ty ∧ ∀ path, t.get? ⟨r, path⟩ = s.get? ⟨r, path⟩)
    {p : Place} (word : PlaceWord σ T s p) : PlaceWord σ T' t p := by
  obtain ⟨d, el, w, z, led, there, is, eq⟩ := word
  have at_ : t.get? d = s.get? d := by
    obtain ⟨ty, root, _⟩ := led
    exact (roots _ _ root).2 d.path
  refine ⟨d, el, w, z, led_lift roots led, ?_, is, eq⟩
  rw [← there]
  simp only [ownedAt, at_]

end Lift

/-! ## The arguments in the store the activation reads first -/

section Begin

variable {σ : StateSetting} {Ty P : Type} [DecidableEq Ty] {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty}
  {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {rt : Root → Option Ty} {b : Body Ty}

/-- A place a call may pass is below a root that has a type. -/
theorem placed_rooted {st : Store} {x : String} {t : Ty} {q : Place} (placed : argSelection tc st rt b x t (.one q) = true) :
    (rt q.root).isSome = true := by
  cases h : rt q.root with
  | some _ => rfl
  | none => simp [argSelection, RowEdit.selectionTyped, RowEdit.selectionPlaced, RowEdit.wordPos, RowEdit.addressTy, h] at placed

/-- So is the place at which a selection starts. -/
theorem placed_anchored {st : Store} {x : String} {t : Ty} {z : Sel} (placed : argSelection tc st rt b x t z = true) :
    (rt (RowOperands.anchor z).root).isSome = true := by
  cases z with
  | one q => exact placed_rooted placed
  | elems base es =>
    show (rt base.root).isSome = true
    cases h : rt base.root with
    | some _ => rfl
    | none =>
      simp [argSelection, RowEdit.selectionTyped, RowEdit.selectionPlaced, RowEdit.storageAt, RowEdit.addressTy, h] at placed

/-- An argument is placed alike in two stores that hold the same below the
root its selection starts in. -/
theorem argSelection_congr {s u : Store} {x : String} {t : Ty} {z : Sel}
    (h : s.root? (RowOperands.anchor z).root = u.root? (RowOperands.anchor z).root) :
    argSelection tc s rt b x t z = argSelection tc u rt b x t z := by
  unfold argSelection
  rw [RowOperands.typed_congr h, RowOperands.placed_congr h]

/-- The history of frozen values adds nothing to the typing of a selection
outside them. -/
theorem argSelection_ordinary {s : Store} {H : List (ObjId × ObjKind × Ty)} {x : String} {t : Ty} {z : Sel}
    (side : z.storage.root.isFrozen = false) :
    argSelection tc s (HandleTypes.withFrozen rt H) b x t z = argSelection tc s rt b x t z := by
  have agree : HandleTypes.withFrozen rt H z.storage.root = rt z.storage.root := by
    cases hr : z.storage.root <;> first | rfl | simp [hr, Root.isFrozen] at side
  unfold argSelection
  rw [RowEdit.selectionTyped_root agree, RowEdit.selectionPlaced_root agree]

theorem _root_.Kernel.ArgumentsLocated.led {sig : EntrySig σ} {a : ArrivalAt σ} (h : ArgumentsLocated σ sig a) :
    ArgumentsLed σ sig a := by
  obtain ⟨⟨T, roots, given, _⟩, slots⟩ := h
  exact ⟨⟨T, roots, given⟩, slots⟩

/-- What each reference parameter begins with is led to, where a store that has the
same below every root but the new activation's types it (`argSelection`). -/
theorem arguments_located {sig : EntrySig σ} {a : ArrivalAt σ} {act : ActId} {s0 : Store}
    (types : PlaceTypes σ tc ownType placeTy prog nodeOf)
    (elements : ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → σ.element t = some u →
      ∃ v, ownType u = some v ∧ tc.elem s = some v)
    (words : ∀ ty, ownType ty = some tc.word → WordType σ ty)
    (typed : ∀ r s, rt r = some s → ∃ u, placeTy u = some s) (fresh : ∀ x, rt (.binding act x) = none)
    (same : ∀ q : Place, (∀ x, q.root ≠ .binding act x) → a.store.get? q = s0.get? q)
    (names : (sig.params.map (·.1)).Nodup)
    (bound : ∀ x ty isRef p, (x, ty, isRef) ∈ sig.params → a.place x = some p → p = Place.binding act x)
    (arrived : EntryArrival σ sig a)
    (passed : ∀ x tx ty held, (x, tx, true) ∈ sig.params → a.store.get? (Place.binding act x) = some held →
      σ.referent tx = some ty → ∃ t z, ownType ty = some t ∧ held.sel? = some z ∧
        argSelection tc s0 rt b x t z = true ∧ (b.writesParam x = false → ∀ row, (x, row) ∉ σ.rowWrites sig.fn)) :
    ArgumentsLocated σ sig a := by
  have roots := rootType_match typed
  have lifted : ∀ r ty, rootType placeTy rt r = some ty → beginType sig act (rootType placeTy rt) r = some ty ∧
      ∀ path, a.store.get? ⟨r, path⟩ = s0.get? ⟨r, path⟩ := by
    intro r ty h
    have ne : ∀ x, r ≠ .binding act x := by
      rintro x rfl
      rw [rootType_none (fresh x)] at h
      cases h
    refine ⟨?_, fun path => same ⟨r, path⟩ ne⟩
    cases r with
    | binding d y =>
      have other : d ≠ act := fun eq => ne y (by rw [eq])
      have here : beginType sig act (rootType placeTy rt) (.binding d y) = rootType placeTy rt (.binding d y) := by
        simp [beginType, other]
      exact here.trans h
    | _ => exact h
  refine ⟨⟨beginType sig act (rootType placeTy rt), fun x ty isRef p mem place => ?_,
    fun x tx p held ty mem place there referent u hu => ?_, ?_⟩, ?_⟩
  · obtain rfl := bound x ty isRef p mem place
    have here : beginType sig act (rootType placeTy rt) (.binding act x) =
        (sig.params.find? (·.1 == x)).map (·.2.1) := by
      simp [beginType]
    refine ⟨rfl, here.trans ?_⟩
    rw [find_param names mem]
    rfl
  · obtain rfl := bound x tx true p mem place
    obtain ⟨t, z, own, sel, placed, spared⟩ := passed x tx ty held mem there referent
    obtain ⟨p', held', place', there', -, -, refers⟩ := arrived.2.2.2.1 x tx true mem
    rw [place] at place'
    cases place'
    rw [there] at there'
    cases there'
    obtain ⟨-, q, rty, -, referent', captured⟩ := refers rfl
    rw [referent] at referent'
    cases referent'
    rw [arrived.2.1] at captured
    cases held with
    | owned _ => exact absurd sel (by simp [Held.sel?])
    | ref q' ks =>
      obtain rfl := List.mem_singleton.1 (show u ∈ [(q', ty)] from hu)
      obtain rfl : Sel.one q' = z := Option.some.inj sel
      simp only [captureTyped, Bool.and_eq_true] at captured
      obtain ⟨⟨-, eq⟩, any⟩ := captured
      obtain rfl := beq_iff_eq.1 eq
      obtain ⟨w, holds, -⟩ := (Option.any_eq_true _ _).1 any
      have root := placed_rooted placed
      have out : ∀ y, q.root ≠ .binding act y := fun y eq => by
        rw [eq, fresh] at root
        cases root
      have here : (ownedAt s0 q).isSome = true := by
        have at_ : ownedAt s0 q = ownedAt a.store q := by simp only [ownedAt, same q out]
        rw [at_, holds]
        rfl
      rcases argument_led types.steps words types.one roots own here placed with led | ⟨unwritten, word, type⟩
      · exact .inl (led_lift lifted led)
      · exact .inr ⟨spared unwritten, word_lift lifted word, type⟩
    | range base es ks =>
      obtain ⟨el, isEl, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨q, mem', rfl⟩ := List.mem_map.1 hu
      obtain rfl : Sel.elems base es = z := Option.some.inj sel
      exact .inl (led_lift lifted (arguments_led types.steps types.one roots
        (elements ty el t own (Option.mem_toList.1 isEl)) placed q mem'))
  · intro x tx p base es ks ty mem place there referent
    obtain rfl := bound x tx true p mem place
    obtain ⟨t, z, _, sel, placed, _⟩ := passed x tx ty (.range base es ks) mem there referent
    obtain rfl : Sel.elems base es = z := Option.some.inj sel
    obtain ⟨storage, shaped⟩ := Bool.and_eq_true_iff.mp (run_typed placed)
    obtain ⟨_, at_, _⟩ := (Option.any_eq_true _ _).mp storage
    obtain ⟨s, addr, open_⟩ := Option.bind_eq_some_iff.mp at_
    obtain ⟨u, uses, baseLed⟩ := addressTy_led types.steps roots addr
    refine ⟨u, led_lift lifted baseLed, ?_, fun tag path el step => ?_⟩
    · intro y mem
      unfold rangeHeldOk at shaped
      exact ⟨_, eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp shaped).1 y mem)⟩
    obtain ⟨_, _, _, (⟨_, _, no, _⟩ | ⟨k, pathEq, _⟩)⟩ := types.within u s tag path el uses step
    · simp [no] at open_
    · exact ⟨k, pathEq⟩
  · intro x tx p base es ks ty mem place there referent
    obtain rfl := bound x tx true p mem place
    obtain ⟨t, z, _, sel, placed, _⟩ := passed x tx ty (.range base es ks) mem there referent
    obtain rfl : Sel.elems base es = z := Option.some.inj sel
    exact elements_slots (types.steps.layout ty) (base := base) (es := es) (ks := []) (r := base.root)
      (Bool.and_eq_true_iff.1 (run_typed placed)).2

theorem arguments_hold {sig : EntrySig σ} {a : ArrivalAt σ} {act : ActId} {s0 : Store}
    (types : PlaceTypes σ tc ownType placeTy prog nodeOf)
    (elements : ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → σ.element t = some u →
      ∃ v, ownType u = some v ∧ tc.elem s = some v)
    (words : ∀ ty, ownType ty = some tc.word → WordType σ ty)
    (typed : ∀ r s, rt r = some s → ∃ u, placeTy u = some s) (fresh : ∀ x, rt (.binding act x) = none)
    (same : ∀ q : Place, (∀ x, q.root ≠ .binding act x) → a.store.get? q = s0.get? q)
    (names : (sig.params.map (·.1)).Nodup)
    (bound : ∀ x ty isRef p, (x, ty, isRef) ∈ sig.params → a.place x = some p → p = Place.binding act x)
    (arrived : EntryArrival σ sig a)
    (passed : ∀ x tx ty held, (x, tx, true) ∈ sig.params → a.store.get? (Place.binding act x) = some held →
      σ.referent tx = some ty → ∃ t z, ownType ty = some t ∧ held.sel? = some z ∧
        argSelection tc s0 rt b x t z = true ∧ (b.writesParam x = false → ∀ row, (x, row) ∉ σ.rowWrites sig.fn)) :
    ArgumentsLed σ sig a := by
  exact (arguments_located types elements words typed fresh same names bound arrived passed).led

end Begin

/-! ## The function of an entry -/

section Source

variable {R : Reader} {src : SourceProgram}

/-- A point of the code at which a function is entered has the signature of that
function. -/
theorem entry_function (reads : R.Reads src) {p : SPt} {sig : EntrySig (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) :
    ∃ g ∈ (R.source src).fns, p.fn = g.name ∧ (R.stateParams src).entry g = some sig := by
  obtain ⟨g, hg, named, mem⟩ := RootsLive.in_function reads into fun eq => by cases eq
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨own, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  refine ⟨g, hg, named, ?_⟩
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | edgeMem | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
    exact entry
  · exfalso
    unfold entryChain at mem
    obtain ⟨_, _, _, _, eq⟩ := passChain_kinds _ _ _ _ _ _ _ mem
    cases eq
  · cases eq
  · exfalso
    rcases edge_row entry edgeMem with ⟨_, _, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
      cases eq
  · exfalso
    obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds _ _ _ _ _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · exfalso
    rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
  · cases eq

/-- A transfer stays in its function. -/
theorem step_function (reads : R.Reads src) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) :
    q.fn = p.fn := by
  rcases symStep_listed reads step with ⟨i, mem, _, takes⟩ | ⟨ins, mem, takes⟩
  · rw [symbolic_table] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    have own := part_named R src reads hg _ mem
    obtain ⟨settled, table, _, _⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [table] at mem
    exact Eq.trans own ((incoming_named entry).1 i mem takes).symm
  · rw [symbolic_nexts] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨settled, _, _, nexts⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [nexts] at mem
    have from_ := (incoming_named entry).2 ins mem takes
    rw [buildFn_nexts _ _ _ g settled entry] at mem
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
    obtain ⟨header, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, at', _⟩ := headerPart_whole found
    have key : part.2.1.1 = q := congrArg Prod.fst eq
    rw [key.symm.trans at', from_]

theorem way_function (reads : R.Reads src) {passes : SPt → ArrivalAt (R.setting src) → Prop} {p r : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.StepWay src passes p a before r b after) : r.fn = p.fn := by
  induction way with
  | here => rfl
  | last _ _ _ _ _ _ step => exact step_function reads step
  | more _ _ _ _ _ _ _ _ _ step _ _ _ ih => exact ih.trans (step_function reads step)

variable {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}

/-- The body of a function has its signature's reference parameters, and its row
writes through each that the setting's row writes through. -/
theorem body_signature (h : SitePremises w permits src env start received) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    {k n : Nat} {b : Body R.BodyTy} {node : Node R.BodyTy} (body : (R.bodies src)[k]? = some b)
    (atNode : b.nodes[n]? = some node) (named : w.views.name k = g.name) :
    (∀ x tx, (x, tx, true) ∈ sig.params → ∃ t, (x, t, BindMode.ref) ∈ b.params) ∧
      ∀ x, b.writesParam x = false → ∀ row, (x, row) ∉ (R.setting src).rowWrites sig.fn := by
  letI := R.bodyTypes src
  have clauses := ViewsProof.clauses h.ownership.views.agree.program
  have functions := clauses.functions
  unfold functionsAgree at functions
  simp only [Bool.and_eq_true] at functions
  obtain ⟨F, found⟩ := Option.isSome_iff_exists.1
    (List.all_eq_true.1 functions.1.2 k (List.mem_range.2 (List.getElem?_eq_some_iff.1 body).1))
  have signature := ViewsProof.functionsAll_at clauses.signatures body found
  have rows := ViewsProof.functionsAll_at clauses.rows body found
  try dsimp only at signature rows
  have row : (R.nodeStates src (w.views.name k) (w.views.node k n)).sameRow F.boundary.row b.row = true :=
    List.all_eq_true.1 (Bool.and_eq_true_iff.mp rows).1 n (List.mem_range.2 (List.getElem?_eq_some_iff.1 atNode).1)
  have params : b.params = F.boundary.bodyParams :=
    of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 signature).1).2
  obtain ⟨tyOf, reading⟩ := h.callsRead
  have boundary : boundaryOf (R.functions src) g.name = some F.boundary := by
    unfold boundaryOf
    rw [← named, found]
    rfl
  obtain ⟨sig', entry', agree, _⟩ := stateCallsAgree h.reads reading hg boundary
  rw [entry] at entry'
  cases entry'
  constructor
  · intro x tx mem
    have listed : x ∈ F.boundary.params.map (·.name) := by
      rw [← agree.params]
      exact List.mem_map.2 ⟨_, mem, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 listed
    have mode : true = (p.mode != .owned) := agree.modes _ mem p hp rfl
    have plain : (p.mode == .owned) = false := by simpa [bne] using mode.symm
    refine ⟨p.type, ?_⟩
    rw [params]
    refine List.mem_map.2 ⟨p, hp, ?_⟩
    simp [plain]
  · intro x unwritten r mem
    obtain ⟨own, entry', fn, _⟩ := h.reads.entry g hg
    rw [entry] at entry'
    cases entry'
    rw [fn] at mem
    have listed : (x, r.rowTokens) ∈ ((R.setting src).rowWrites g.name).map fun w => (w.1, w.2.rowTokens) :=
      List.mem_map.2 ⟨_, mem, rfl⟩
    rw [agree.writes] at listed
    obtain ⟨e, he, eq⟩ := List.mem_map.1 listed
    unfold Boundary.rowEntries at he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    obtain ⟨hc, cat⟩ := List.mem_filter.1 hc
    have root : c.root = x := congrArg Prod.fst eq
    unfold OverlapAt.sameRow at row
    have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 row).1 c hc
    obtain ⟨y, hy, same⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 one).1
    unfold OverlapAt.sameEntry at same
    rw [Bool.and_eq_true, Bool.and_eq_true] at same
    have written : b.writesParam x = true := by
      refine List.any_eq_true.2 ⟨y, hy, ?_⟩
      show (y.path.param == x && y.cat == .writes) = true
      rw [Bool.and_eq_true]
      exact ⟨by rw [← root]; exact same.1.2, (eq_of_beq same.1.1).trans cat⟩
    rw [unwritten] at written
    cases written

/-! ## What the row passed -/

/-- A frame that executes a row next stands at a node of a body. -/
theorem ready_body (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    ∃ k n b node, w.nodeOf.node f.point = some (k, n) ∧ (R.bodies src)[k]? = some b ∧ b.nodes[n]? = some node := by
  obtain ⟨live, st, found, _, owes, mode, callers, frames⟩ := ready
  obtain ⟨k, n, point, real⟩ := realizes_at (h.reachedAt quiet free m reach).1.1
    (Realized.run_running.mpr <| show RunningFrame (R.started src start received) env m s st f from
      ⟨reach, live, found, owes, mode, callers, frames⟩)
  unfold stepRealizes at real
  cases at_ : nodeAt? (R.cells src) (R.bodies src) (R.answers src) k n with
  | none =>
    have missing : nodeAt? (w.realized src env start received).run.tc (w.realized src env start received).run.prog
        (w.realized src env start received).run.pr k n = none := at_
    rw [missing] at real
    exact absurd (show false = true from real) Bool.false_ne_true
  | some x =>
    obtain ⟨c, st0, node⟩ := x
    obtain ⟨b, body, _, atNode, _⟩ := nodeAt?_some at_
    exact ⟨k, n, b, node, point, body, atNode⟩

/-- The entry's caller has no root that an activation which is not its own has. -/
theorem caller_none (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env) {act : ActId}
    (other : ¬ FrameReach.Lends (R.started src start received) act) (x : String) :
    w.nodeOf.callerTy (.binding act x) = none := by
  simp only [NodeMap.callerTy]
  split
  · rename_i root
    cases typed : w.nodeOf.caller x with
    | none => rfl
    | some t =>
      obtain ⟨v, mem⟩ := (h.ownership.realizes free quiet).2.2.2.1.typed x t typed
      exact absurd ⟨root, List.ne_nil_of_mem mem⟩ other
  · rfl

/-- A reached call has one map for all the values it passes, independently
of whether its caller or callee reads frozen values. The pre-call history
types the frozen roots, and the caller's stack types the others. -/
theorem call_history (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env)
    {made : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {callers : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {args : List (String × Held)} {dests : List Place}
    (row : RanRow (R.started src start received) made s st g callers store events (.call entry args dests resume))
    {k n : Nat} {b : Body R.BodyTy} (point : w.nodeOf.node entry = some (k, n))
    (body : (R.bodies src)[k]? = some b) :
    ∃ H, HandleTypes.Trail (w.realized src env start received).run made H ∧
      (args.map Prod.fst).Nodup ∧
      ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∃ v z, (x, v) ∈ args ∧ v.sel? = some z ∧
        argSelection (R.cells src) store
          (HandleTypes.withFrozen (stackRootTy (R.bodies src) w.nodeOf st.frames store) H) b x t z = true := by
  have run : RunningFrame (R.started src start received) env made s st g := by
    obtain ⟨live, st', found', _, owes, mode, _, _⟩ := row.ready
    obtain rfl := Option.some.inj (found'.symm.trans row.found)
    exact ⟨reach, live, row.found, owes, mode, callers, row.frames⟩
  have res : (w.realized src env start received).result made st g =
      .ok store events (.call entry args dests resume) := row.ran
  have owned := h.reachedAt quiet free made reach
  obtain ⟨fn, j, b', node, a, out, at'⟩ := SharesKept.at_of_outside owned.1 (Realized.run_running.mpr run) res
  let d := SharesKept.contextOf owned.1 owned.2.2.1 (Realized.run_running.mpr run) row.frames res at'
  obtain ⟨_, fa, cb, _, _, enter, callee, _, distinct, _, refs⟩ := rowCallArguments d rfl
  have enter : w.nodeOf.node entry = some (fa, 0) := enter
  have callee : (R.bodies src)[fa]? = some cb := callee
  have same : fa = k := (Prod.mk.inj (Option.some.inj (enter.symm.trans point))).1
  subst same
  obtain rfl := Option.some.inj (callee.symm.trans body)
  obtain ⟨H, trail, count⟩ := h.creationCount quiet free reach row.ready.1
  have selections := call_selections d owned.1.1 (fun _ prior => Or.inl prior) trail count
    (Realized.run_rowsKeepHandleTypes (h.memberFree quiet) (h.ownership.types free) made)
    h.ownership.literals rfl enter callee
  refine ⟨H, trail, distinct, fun x t param => ?_⟩
  obtain ⟨v, _, mem, _⟩ := refs x t param
  obtain ⟨z, sel, valid⟩ := selections x t v param mem
  exact ⟨v, z, mem, sel, valid⟩

/-- A first arrival reads the store `s0` below every root but its own bindings. There
what each reference parameter was given is typed from the roots of the strand that
passed it, with the types those had in the store `typedIn` the passing row left. The
creations before that row type the frozen values a call passed; of a transfer the
whole premises say that it passes none. -/
theorem row_gave (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (passes : (∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events entry args rel},
        ¬ RanRow (R.started src start received) n s st f callers store events (.tail entry args rel)) ∨
      DescribePremises w permits src env start received)
    {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (first : R.lastPoint src prior s f = none)
    {k n : Nat} {b : Body R.BodyTy} (point : w.nodeOf.node f.point = some (k, n))
    (body : (R.bodies src)[k]? = some b) :
    ∃ (s0 typedIn : Store) (frames : List (Frame SourcePt)) (before : Machine SourcePt)
      (H : List (ObjId × ObjKind × R.BodyTy)),
      HandleTypes.Trail (w.realized src env start received).run before H ∧
      (∀ x, stackRootTy (R.bodies src) w.nodeOf frames typedIn (.binding f.act x) = none) ∧
      (∀ q : Place, (∀ x, q.root ≠ .binding f.act x) → m.store.get? q = s0.get? q) ∧
      ∀ x t held, (x, t, BindMode.ref) ∈ b.params → m.store.get? (Place.binding f.act x) = some held →
        ∃ z, held.sel? = some z ∧
          argPlaced (R.cells src) s0 (stackRootTy (R.bodies src) w.nodeOf frames typedIn) b x t z = true ∧
          (EntrySelections w src start received → argSelection (R.cells src) s0
            (HandleTypes.withFrozen (stackRootTy (R.bodies src) w.nodeOf frames typedIn) H) b x t z = true) := by
  have untyped : ∀ {act : ActId} {frames : List (Frame SourcePt)} {store : Store},
      ¬ FrameReach.Lends (R.started src start received) act → (∀ g ∈ frames, g.act ≠ act) →
      ∀ x, stackRootTy (R.bodies src) w.nodeOf frames store (.binding act x) = none := by
    intro act frames store other apart x
    have none_ : frames.find? (·.act == act) = none :=
      List.find?_eq_none.2 fun g hg => by simpa using apart g hg
    simp only [stackRootTy, none_]
    exact caller_none h quiet free other x
  cases prior with
  | nil =>
    obtain ⟨machine, -, frame⟩ := first_start ex ready
    subst machine frame
    have rest := h.ownership.realizes free quiet
    have entry : w.nodeOf.node (Code.entry (R.code src)) = some (0, 0) := rest.2.2.1.1
    have zero : k = 0 := by
      have same := point.symm.trans entry
      cases same
      rfl
    subst zero
    have given := rest.2.2.2.1.args b body
    have init := (h.reachedAt quiet free _ (.refl _)).1
    refine ⟨(Machine.start (R.started src start received)).store, (Machine.start (R.started src start received)).store,
      [], _, _,
      .start init.2.2.1.1, untyped (fun lent => lent.act_ne rfl) (fun g hg => by cases hg), fun _ _ => rfl,
      fun x t held param there => ?_⟩
    have mem : x ∈ (Code.entryStart (R.started src start received)).args.map Prod.fst := by
      rw [given.names]
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, param, rfl⟩)
    obtain ⟨⟨y, v⟩, arg, rfl⟩ := List.mem_map.1 mem
    have root := Machine.start_arg (c := R.started src start received) (record := true) arg
    have same : held = v := Option.some.inj (there.symm.trans root)
    subst same
    obtain ⟨z, sel, placed⟩ := given.selections _ t param held arg
    refine ⟨z, sel, placed, fun initial => ?_⟩
    obtain ⟨z', sel', typed⟩ := initial b body _ t held param arg
    cases Option.some.inj (sel.symm.trans sel')
    exact typed
  | cons made earlier =>
    have ex0 := (execution_tail ex).2
    have reach0 := newest_reached ex0
    have bounds := (PlaceFrame.reached reach0).2.2
    have owned := h.reachedAt quiet free made reach0
    have away : ∀ {store : Store} {act : ActId} {args : List (String × Held)}, m.store = bindArgs store act args →
        ∀ q : Place, (∀ x, q.root ≠ .binding act x) → m.store.get? q = store.get? q := by
      intro store act args stored q out
      rw [stored]
      exact FrameStep.get?_of_root (bindArgs_other store act args q.root out)
    rcases first_origin_of_unlaunched h quiet ex ready first with begun | ⟨y, _, path⟩
    case inr =>
      rcases passes with none_ | h
      · obtain ⟨n, later, s, st, f, callers, store, events, entry, args, rel, sub, ran⟩ := clearing_tail path
        exact (none_ n later sub ran).elim
      obtain ⟨from_, _, installed, st, g, callers, store, events, args, rel, _, before, row, _, fresh, bound, _, _, _,
        entered, _, selected, preserved, _⟩ := EntryRows.clearing_bound path (h.lands free ex) ex
      have runs := (h.lands free ex).earlier ex before
      have new : f.act ∉ from_.store.acts :=
        fun mem => fresh ((FrameStep.inv_reaches runs.reaches (FrameStep.inv_start _)).acts _ mem)
      obtain ⟨live, z, found, _, pending, mode, _⟩ := row.ready
      obtain rfl := Option.some.inj (row.found.symm.trans found)
      have run : (w.realized src env start received).run.Running from_ y.id st g :=
        ⟨⟨runs.source.2.2.1, rfl, Realized.run_calm⟩, live, row.found, pending, mode, callers, row.frames⟩
      have ran : (w.realized src env start received).run.result from_ st g =
          .ok store events (.tail f.point args rel) := row.ran
      have none_ := untyped (act := f.act) (frames := st.frames) (store := store)
        (fun lent => new (FrameReach.lends_reaches runs.reaches lent).2.1) (fun k hk eq => by
          have there := frameActivationsExist (Started SiteCode) SourcePt (R.started src start received) env from_ y.id st
            runs.reaches row.found k hk
          rw [eq] at there
          exact new there)
      obtain ⟨fn, b', enter, callee, values⟩ : ∃ fn b', w.nodeOf.node f.point = some (fn, 0) ∧
          (R.bodies src)[fn]? = some b' ∧ ∀ x t, (x, t, BindMode.ref) ∈ b'.params → ∃ v ts z, (x, v) ∈ args ∧
            v.targets = some ts ∧ v.sel? = some z ∧ argPlaced (R.cells src) store
              (stackRootTy (R.bodies src) w.nodeOf st.frames store) b' x t z = true := by
        obtain ⟨fn, j, b', node, a, left, at'⟩ := SharesKept.at_of runs.source run ran
        let d := SharesKept.contextOf runs.source runs.owned.2 run row.frames ran at'
        have ctl : d.ctl = .tail f.point args rel := rfl
        have free : ∀ x v, (Root.binding f.act x, v) ∉ store.roots := by
          intro x v old
          have none := entered.fresh x
          unfold Store.root? at none
          have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
          simp at no
        have bind := TailSteps.entry_bindings (d := d) ctl free
        refine ⟨fn, b', TailSteps.enters (d := d) ctl, at'.body, fun x t param => ?_⟩
        obtain ⟨v, mem, _, refers⟩ := entry_pair bind.names bind.copies param
        obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.mp refers
        obtain ⟨z, sel, placed⟩ := (d.tailValues rowBoundarySelected ctl).2 x t param v mem
        exact ⟨v, ts, z, mem, targets, sel, placed⟩
      have same : fn = k := (Prod.mk.inj (Option.some.inj (enter.symm.trans point))).1
      subst same
      obtain rfl := Option.some.inj (callee.symm.trans body)
      obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches runs.source.2.2.1
      refine ⟨m.store, store, st.frames, from_, H, trail, none_, fun _ _ => rfl, fun x t held param there => ?_⟩
      obtain ⟨v, ts, z, mem, targets, sel, placed⟩ := values x t param
      obtain rfl : held = v := Option.some.inj (there.symm.trans
        ((Store.get?_root _ _).trans (entered.placed _ _ mem)))
      have among : RowOperands.anchor z ∈ ts ++ held.support.places := by
        cases held with
        | owned => cases targets
        | ref q ks =>
          obtain rfl : Sel.one q = z := Option.some.inj sel
          obtain rfl : [q] = ts := Option.some.inj targets
          exact List.mem_append_left _ (List.mem_singleton_self q)
        | range base es ks =>
          obtain rfl : Sel.elems base es = z := Option.some.inj sel
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self base.toPlace))
      have side : z.storage.root.isFrozen = false := by
        have plain := (h.frozenUnread free m (newest_reached ex)).1.roots
          ((Store.get?_root _ _).symm.trans there) targets
        have same : z.storage = RowOperands.anchor z := by cases z <;> rfl
        rw [same]
        exact (List.mem_append.mp among).elim (plain.1 _) (plain.2 _)
      have checked : argSelection (R.cells src) store
          (stackRootTy (R.bodies src) w.nodeOf st.frames store) b' x t z = true := by
        simpa only [argPlaced, side, Bool.false_or] using placed
      have outside : ∀ y, (RowOperands.anchor z).root ≠ .binding f.act y := fun y eq => by
        have typed := placed_anchored checked
        rw [eq, none_ y] at typed
        cases typed
      have kept : m.store.root? (RowOperands.anchor z).root = store.root? (RowOperands.anchor z).root := by
        rw [(preserved ready.1).roots _
          (selected (h.frozenUnread free m (newest_reached ex)).1 x held ts mem targets _ among), bound.stored]
        exact bindArgs_other _ _ _ _ outside
      have now := (argSelection_congr kept).trans checked
      exact ⟨z, sel, Bool.or_eq_true_iff.mpr (.inr now), fun _ => (argSelection_ordinary side).trans now⟩
    cases begun with
    | @call _ st g callers store events entry resume args dests row stored valid =>
      have new : (g.origin, (made.counts g.origin).acts) ∉ made.store.acts :=
        fun mem => Nat.lt_irrefl _ (bounds.number _ mem)
      obtain ⟨H, trail, distinct, refs⟩ :=
        call_history h quiet free reach0 row point body
      refine ⟨store, store, st.frames, made, H, trail, untyped (fun lent => new (FrameReach.lends_reaches reach0 lent).2.1) (fun f hf eq => ?_),
        away stored, fun x t held param there => ?_⟩
      · have live := frameActivationsExist (Started SiteCode) SourcePt (R.started src start received) env made s st
          reach0 row.found f hf
        rw [show f.act = (g.origin, (made.counts g.origin).acts) from eq] at live
        exact new live
      · obtain ⟨v, z, mem, sel, placed⟩ := refs x t param
        have root : m.store.get? (Place.binding (g.origin, (made.counts g.origin).acts) x) = some v := by
          rw [stored]
          exact bindArgs_lookup store _ args distinct mem
        have same : held = v := Option.some.inj (there.symm.trans root)
        subst same
        refine ⟨z, sel, Bool.or_eq_true_iff.mpr ?_, fun _ => placed⟩
        cases side : z.storage.root.isFrozen with
        | true => exact .inl rfl
        | false =>
          exact .inr ((argSelection_ordinary side).symm.trans placed)
    | @start caller st g callers store events entry next args dest walk row stored valid =>
      have run : RunningFrame (R.started src start received) env made caller st g := by
        obtain ⟨live, st', found', _, owes, mode, _, _⟩ := row.ready
        obtain rfl := Option.some.inj (found'.symm.trans row.found)
        exact ⟨reach0, live, row.found, owes, mode, callers, row.frames⟩
      have res : (w.realized src env start received).result made st g =
          .ok store events (.start entry args dest next walk) := row.ran
      obtain ⟨fn, j, b', node, a, out, at'⟩ := SharesKept.at_of_outside owned.1 (Realized.run_running.mpr run) res
      obtain ⟨fa, cb, given⟩ := RowControl.start_args
        (SharesKept.contextOf owned.1 owned.2.2.1 (Realized.run_running.mpr run) row.frames res at') rfl
      have enter : w.nodeOf.node entry = some (fa, 0) := given.point
      have callee : (R.bodies src)[fa]? = some cb := given.body
      have point : w.nodeOf.node entry = some (k, n) := point
      have same : fa = k := (Prod.mk.inj (Option.some.inj (enter.symm.trans point))).1
      subst same
      obtain rfl := Option.some.inj (callee.symm.trans body)
      have new : (g.origin ++ [(made.counts g.origin).started], 0) ∉ made.store.acts :=
        fun mem => Nat.lt_irrefl _ (bounds.child _ _ mem)
      obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches owned.1.2.2.1
      refine ⟨store, store, [], made, H, trail, untyped (fun lent => new (FrameReach.lends_reaches reach0 lent).2.1) (fun f hf => by cases hf),
        away stored, fun x t held param there => ?_⟩
      have own : BindMode.ref = .own := given.own _ param
      cases own

/-! ## The activation -/

/-- The references an activation begins with refer to places that steps of the types
lead to. -/
theorem enters_located (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (passes : (∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events entry args rel},
        ¬ RanRow (R.started src start received) n s st f callers store events (.tail entry args rel)) ∨
      DescribePremises w permits src env start received)
    {s : StrandId} {act : ActId} {p : SPt}
    {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrived : EntryArrival (R.setting src) sig a)
    (begins : R.BeginsAt src s act (m :: prior) p a) : ArgumentsLocated (R.setting src) sig a := by
  obtain ⟨m', prior', f, last, to_, sub, ready, arrives, first, own, eq, way⟩ := begins
  have ex' := execution_suffix (m :: prior) m' prior' ex sub
  have reach := newest_reached ex'
  obtain ⟨g, hg, named, entry⟩ := entry_function h.reads into
  have fn : f.point.fn = g.name := (way_function h.reads way).trans named
  obtain ⟨k, n, b, node, point, body, atNode⟩ := ready_body h quiet free reach ready
  obtain ⟨placeTy, types, declarations⟩ := h.places
  obtain ⟨listed, spared⟩ := body_signature h hg entry body atNode ((h.callees.functions _ _ _ point).source g hg fn).symm
  obtain ⟨rootTy, pageTy, _, given, agree⟩ := h.bindings g hg f.point k n b fn point body
  have earlier : prior' <:+ prior := by
    refine List.suffix_of_suffix_length_le ((List.suffix_cons _ _).trans sub) (List.suffix_cons _ _) ?_
    exact Nat.le_of_succ_le_succ sub.length_le
  obtain ⟨s0, typedIn, frames, before, H, trail, fresh, same, passed⟩ := row_gave h quiet free ex'
    (passes.imp_left fun noTail n later within => noTail n later (within.trans earlier)) ready first point body
  obtain ⟨atEntry, place⟩ := EntryRows.first_places ex' arrives first
  have acts : f.readAct = f.act := ready_act_of_unlaunched h quiet reach ready
  obtain ⟨sig', entry', _, params, _⟩ := h.reads.entry g hg
  rw [entry] at entry'
  cases entry'
  have formed := EntryRows.entry_formed h.accepts h.reads hg entry
  have names : (sig.params.map (·.1)).Nodup := by
    unfold EntrySig.formed at formed
    simp only [Bool.and_eq_true] at formed
    exact (List.nodup_append.1 (of_decide_eq_true formed.1.1.1.1.2)).1
  have distinct := boundNames_nodup (h.ownership.realizes free quiet).2.1 (List.mem_of_getElem? body)
  have store : a.store = m'.store := by
    rw [eq]
    rfl
  have at_f : act = f.act := own.symm.trans acts
  subst at_f
  classical
  let base := stackRootTy (R.bodies src) w.nodeOf frames typedIn
  let rt := if FrozenArgument (R.setting src) sig f.act a then HandleTypes.withFrozen base H else base
  have images : ∀ r t, rt r = some t → ∃ u, placeTy u = some t := by
    unfold rt
    split
    · rename_i frozen
      obtain ⟨_, initial, created⟩ := declarations free quiet m' reach sig f.act a store frozen
      have priorRun := (h.reachedAt quiet free before (Realized.run_at.mp trail.reaches)).1
      exact roots_with_frozen types priorRun.1 (fun _ older => Or.inl older) trail initial created frames typedIn
    · exact fun _ _ typed => root_typed types typed
  have new : ∀ x, rt (.binding f.act x) = none := by
    intro x
    unfold rt
    split <;> exact fresh x
  refine arguments_located (rt := rt) (act := f.act) (s0 := s0) (b := b) types h.types.elements
    (fun _ => word_type types.within types.one types.word (CountRows.cells_lawful (h.reachedAt quiet free m' reach).1)
      h.typed)
    images new (fun q out => by rw [store]; exact same q out) names ?_ arrived ?_
  · intro x ty isRef q mem at_
    have plain := (h.reads.parameters g hg x (by rw [← params]; exact List.mem_map.2 ⟨_, mem, rfl⟩)).1
    rw [eq, place, EntryRows.parameter_place plain, acts] at at_
    exact (Option.some.inj at_).symm
  · intro x tx ty held mem there referent
    rw [store] at there
    obtain ⟨t, param⟩ := listed x tx mem
    obtain ⟨z, sel, placed, full⟩ := passed x t held param there
    have typed : rootTy x = some tx := by
      obtain ⟨t', one, two⟩ := given (some tx, rootTy x) (by
        unfold typeEquations
        rw [entry]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, mem, rfl⟩)))
      exact two.trans one.symm
    have ownTy := agree x tx t .ref typed (StructuralRow.param_decl distinct param)
    dsimp only at ownTy
    rw [referent] at ownTy
    refine ⟨t, z, ownTy, sel, ?_, spared x⟩
    unfold rt
    split
    · rename_i frozen
      exact full (declarations free quiet m' reach sig f.act a store frozen).1
    · rename_i ordinary
      have outside : z.storage.root.isFrozen = false := by
        cases root : z.storage.root.isFrozen with
        | false => rfl
        | true => exact (ordinary ⟨x, tx, held, z, mem, by rw [store]; exact there, sel, root⟩).elim
      simpa only [argPlaced, outside, Bool.false_or] using placed

theorem enters (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId} {p : SPt}
    {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrived : EntryArrival (R.setting src) sig a)
    (begins : R.BeginsAt src s act (m :: prior) p a) : ArgumentsLed (R.setting src) sig a := by
  exact (enters_located h.toSitePremises h.unlaunched free ex (.inr h) into arrived begins).led

end Source

end WaysKept
end DescribeProof
end Kernel
