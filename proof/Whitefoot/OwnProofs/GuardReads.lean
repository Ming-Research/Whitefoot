import Whitefoot.OwnProofs.OtherSteps
import Whitefoot.OwnProofs.PlaceReads
import Whitefoot.OwnProofs.RowPart
import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Each read of a waiting guard is defined (part L4)

An atomic statement's guard is evaluated once its strand owes nothing and no
other statement holds the object. An evaluation makes its reads one after
another in one store and writes nothing, so what the store holds at the start
holds at each read (`reads_of_attempts`). That store holds what the analysis
says at the statement's begin: the frame agrees with the state on entry to the
node, and the state the guard is judged in has one reference more, the
statement's binding, which names the object's state, of the type it declares
(`guardStateFit`). So each read of a guard's place is at a place that exists
and holds a value (`PlaceReads.resolved_there`, `PlaceReads.place_itself`).

The statement admits it too. The strand holds no object while it waits, so no
other reference of the frame selects a place of a state (`stateRootsHeld`), and
the statement's binding names the one object the evaluation is made for.
-/

namespace Kernel
namespace GuardReads

open PlaceReads

/-- An evaluation whose attempts are each defined where they pass the check has
only defined reads. -/
theorem reads_of_attempts {holding : List ObjId} {s : Store} {check : Test → List Access → Bool}
    (each : ∀ p k acc, check (.read p k) acc = true →
      ({ kind := .read, place := p } : Access).defined s holding = true) :
    ∀ (t : Test) (acc : List Access), t.attemptsAll holding check s acc = true → t.ReadsDefined holding s := by
  intro t
  induction t with
  | read p k ih =>
    intro acc all
    have defined := each p k acc (by
      simp only [Test.attemptsAll, Bool.and_eq_true] at all
      exact all.1)
    have held : s.holds p = true := by
      have parts := defined
      unfold Access.defined at parts
      simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).1).2
    obtain ⟨h, get⟩ := Option.isSome_iff_exists.mp held
    cases root : p.root with
    | word w => exact .inl ⟨w, root⟩
    | _ =>
      simp only [Test.attemptsAll, root, defined, get, Bool.and_eq_true] at all
      exact .inr ⟨h, defined, get, ih h _ all.2⟩
  | result b => exact fun _ _ => True.intro
  | outside why => exact fun _ _ => True.intro

section Frame
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace : History}
  {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {a : AState Ty} {G : TargetMap} {releasing : List Place}

/-- A binding that holds a value exists. -/
theorem binding_exists (roots : RootsExist s) {x : String} (h : s.holds (Place.binding act x) = true) :
    s.placeExists (Place.binding act x) = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  have there : s.rootExists (.binding act x) = true :=
    roots _ v (ov_root?_mem (show s.root? (.binding act x) = some v from hv))
  simpa [Store.placeExists, Place.binding] using there

/-- A valid reference variable of a frame that agrees holds a selection whose
places exist and fit. -/
theorem holder_good (agree : frameAgrees tc val s trace rt b act [] releasing a = true)
    (shared : frameShared tc val s rt b act G a) {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) :
    ∃ v sel, s.root? (.binding act z.name) = some v ∧ v.sel? = some sel ∧ v.targets = some sel.places ∧
      ∀ d ∈ sel.places, s.placeExists d = true ∧ FormedFit.Good tc s rt [] d := by
  obtain ⟨v, ts, root, targets, _, exist, _, fits⟩ := holder_of_frameAgrees agree mem valid
  obtain ⟨⟨w, ⟨known, _, _, _, qualified, _⟩, _⟩, _⟩ := SharesKept.holder_of_frame shared mem valid
  have same : w.held = v := Option.some.inj (known.symm.trans root)
  rw [same] at qualified
  obtain ⟨t, sel, decl, selects, placed⟩ := qualified_placed qualified
  simp only [heldFits, decl, Bool.and_eq_true] at fits
  rw [selects] at fits
  obtain ⟨u, typed, each⟩ := RowFormedStep.placed_places placed
  obtain ⟨u', typed', fit⟩ := RowFormedStep.selFits_iff.mp fits.1
  obtain rfl := Option.some.inj (typed.symm.trans typed')
  have places := (RowFormedStep.held_parts selects).1
  obtain rfl := Option.some.inj (targets.symm.trans places)
  refine ⟨v, sel, root, selects, places, fun d hd => ?_⟩
  have there := List.all_eq_true.mp exist d hd
  exact ⟨there, good_of_placed (each d hd) there (fit d hd)⟩

end Frame

end GuardReads

open GuardReads in
/-- What a strand's frame has where it evaluates the guard of an atomic
statement: its node begins the statement and does nothing else, the frame
agrees with the state on entry to the node, and the statement's binding names
the state of the object, of the type it declares, which holds a value. -/
theorem GuardReads.waiting_at {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} (reach : R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o h seen next) (words : h.words[seen.length]? = none)
    (others : m.strands.any (fun x => x.id != st.id && x.holding.contains o) = false) (hf : st.frames = f :: callers) :
    ∃ fn j b node a G x p guard t, st.holding = [] ∧ R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      b.nodes[j]? = some node ∧ R.stateAt fn j = some a ∧ node.evs = [.atomicBegin x p guard] ∧
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true ∧
      frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G a ∧
      m.store.root? (.binding f.act x) = some (.ref ⟨.state o, []⟩ []) ∧ b.decl? x = some (t, .ref) ∧
      R.rootTy st.frames m.store (.state o) = some t ∧ holdsFitExcept R.tc m.store t ⟨.state o, []⟩ [] = true := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have top : f ∈ st.frames := by rw [hf]; exact List.mem_cons_self
  have agreed := allAgree_of_agreeing returnAgrees R m reach
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  -- the node the strand waits at begins the statement, and nothing else
  obtain ⟨free, wait⟩ : st.holding = [] ∧ Strands.AtomicWait R.prog R.nodeOf f next := by
    rcases shape.mode with hm' | ⟨_, _, _, _, _, hm', _⟩ | ⟨g, rest, o', h', seen', next', hf', hm', free, wait⟩ |
      ⟨_, _, _, _, _, _, _, hm'⟩
    · rw [hm] at hm'
      cases hm'
    · rw [hm] at hm'
      cases hm'
    · rw [hm] at hm'
      cases hm'
      rw [hf] at hf'
      cases hf'
      exact ⟨free, wait⟩
    · rw [hm] at hm'
      cases hm'
  have stack := agreed.agree.2 live s st hs
  rw [show st.awaited = [] by simp [Strand.awaited, hm], hf] at stack
  obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, _⟩ := stack
  rw [← hf] at agree
  obtain ⟨fn', j', b', node, point', body', atNode, _, x, p, guard, last⟩ := wait
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  obtain ⟨_, formed⟩ := StepShares.out_of reach body atNode state
  have only := StepShares.single_of formed last rfl
  obtain ⟨fn', j', b', a', G, point', body', state', shared⟩ := (agreed.share live s st hs f top).1
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [state] at state'
  obtain rfl := Option.some.inj state'
  -- its binding names the object's state, which fits the type it declares
  have begins : Pr.BeginAt R f x := ⟨fn, j, b, node, point, body, atNode, p, guard, last⟩
  have binder : x ∈ b.atomicBinders := by
    unfold Body.atomicBinders
    exact List.mem_flatMap.mpr ⟨node, List.mem_of_getElem? atNode,
      List.mem_filterMap.mpr ⟨.atomicBegin x p guard, by rw [only]; simp, rfl⟩⟩
  have saved := (Hold.hold_inv reach).wr st mem o h seen next f callers hm hf x begins
  obtain ⟨t, decl, stateTy⟩ := StepShares.binder_type reach mem hf point body binder saved
  have fit : holdsFitExcept R.tc m.store t ⟨.state o, []⟩ [] = true := by
    have fit := reach.known.contents.guardFit live st mem
    have statement : statementAt R.prog R.nodeOf f = some (b, x, p) := by
      simp [statementAt, point, body, atNode, last]
    unfold guardStateFit at fit
    simp only [hp, hm, words, Option.isSome_none, others, Bool.or_self, Bool.false_or, hf, List.head?_cons,
      Option.bind_some, statement, decl] at fit
    exact fit
  rw [hp] at agree
  exact ⟨fn, j, b, node, a, G, x, p, guard, t, free, point, body, atNode, state, only, agree, shared, saved, decl,
    stateTy, fit⟩

open GuardReads PlaceReads in
/-- SHARE-2, OWN-17 and REF-2: no evaluation of a waiting guard is stuck at a
read. -/
theorem guardReadsDefined : GuardReadsDefined := by
  intro C P Ty _ _ R m s st f callers o h seen next reach headers _ named live hs hp hm words others hf
  have top : f ∈ st.frames := by rw [hf]; exact List.mem_cons_self
  have law : LawfulCells R.tc := reach.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have roots : RootsExist m.store := (PlaceFrame.reached reach.2.2.1).2.1
  obtain ⟨fn, j, b, node, a, G, x, p, guard, t, free, point, body, atNode, state, only, agree, shared, saved, decl,
    stateTy, fit⟩ := waiting_at reach live hs hp hm words others hf
  obtain ⟨_, formed⟩ := StepShares.out_of reach body atNode state
  have input := Realized.ins_of_stateAt body state
  have present : m.store.placeExists ⟨.state o, []⟩ = true := by
    have held := fit
    unfold holdsFitExcept at held
    cases root : m.store.get? ⟨.state o, []⟩ with
    | none => simp [root, exemptUnder] at held
    | some v =>
      cases v with
      | owned v => exact RowFormedStep.value_exists roots root
      | ref => simp [root, exemptUnder] at held
      | range => simp [root, exemptUnder] at held
  -- what each reference variable the guard may read holds
  have holds : ∀ y, FirstEvent.Valid (a.bindRef x [.path ⟨.state x, []⟩]).holders y →
      ∃ v sel, m.store.root? (.binding f.act y) = some v ∧ v.sel? = some sel ∧ (∀ d ∈ sel.places,
        m.store.placeExists d = true ∧ Sound R.tc m.store (R.rootTy st.frames m.store) d) ∧
          ∀ d ∈ sel.reach, ExitFacts.stateHeld [o] d.root := by
    rintro y ⟨z, found, valid⟩
    have name : z.name = y := by simpa using List.find?_some found
    rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with old | new
    · have old : z ∈ a.holders := (List.mem_filter.mp old).1
      obtain ⟨v, sel, root, selects, places, good⟩ := holder_good agree shared old valid
      refine ⟨v, sel, name ▸ root, selects, fun d hd => ⟨(good d hd).1, fun _ => (good d hd).2⟩, fun d hd => ?_⟩
      have all := ((stateRootsHeld C P Ty R m s st reach live hs f top).2 fn j b a point body state).1 z old valid
        v sel.places root places
      have away : ExitFacts.stateHeld st.holding d.root := by
        cases sel with
        | one q => exact all.1 d hd
        | elems base es =>
          rcases ov_reach_elems.mp hd with inside | ⟨_, rfl⟩
          · exact all.1 d inside
          · refine all.2 base.toPlace ?_
            have based : v.base = some base := by
              cases v <;> simp only [Held.sel?, Option.some.injEq, Sel.elems.injEq, reduceCtorEq] at selects
              rw [Held.base, selects.1]
            simp [RefSupport.places, Held.support, based]
      rw [free] at away
      cases root : d.root with
      | state o' =>
        rw [root] at away
        cases away
      | _ => exact True.intro
    · rw [List.mem_singleton.mp new] at name
      obtain rfl : x = y := name
      refine ⟨_, _, saved, rfl, fun d hd => ?_, fun d hd => ?_⟩
      rotate_left
      · rw [List.mem_singleton.mp hd]
        exact List.mem_singleton_self o
      rw [List.mem_singleton.mp hd]
      refine ⟨present, root_good rfl fun u ty => ?_⟩
      obtain rfl := Option.some.inj (stateTy.symm.trans ty)
      exact ⟨present, fit⟩
  -- each live binding fits the type it declares
  have typed : ∀ y t, R.rootTy st.frames m.store (.binding f.act y) = some t → b.decl? y = some (t, .own) := by
    intro y t ty
    rw [hf] at ty
    exact decl_of_type point body ty
  have fits : liveFit R.tc m.store b f.act [] a = true := by
    unfold frameAgrees fitsIn at agree
    simp only [Bool.and_eq_true] at agree
    exact agree.1.1.1.1.1
  have owned : ∀ y ∈ a.live, b.isOwn y = true := by
    unfold nodeFormed at formed
    exact fun y hy => List.all_eq_true.mp (Bool.and_eq_true_iff.mp formed).2 y hy
  have there : ∀ y ∈ a.live, m.store.placeExists (Place.binding f.act y) = true ∧
      m.store.holds (Place.binding f.act y) = true := by
    intro y hy
    obtain ⟨t, decl⟩ := own_decl (owned y hy)
    have full := holds_of_holdsFitExcept_nil (live_fit fits hy decl)
    exact ⟨binding_exists roots full, full⟩
  -- so does each valid reference variable, which a map's key may be read through
  have readable : ∀ y, a.readable y = true → m.store.placeExists (Place.binding f.act y) = true ∧
      m.store.holds (Place.binding f.act y) = true := by
    intro y hy
    rcases Bool.or_eq_true_iff.mp hy with alive | valid
    · exact there y (List.contains_iff_mem.mp alive)
    · obtain ⟨z, found, ok⟩ := any_witness valid
      obtain ⟨v, _, root, _⟩ := holder_good agree shared (List.mem_of_find?_eq_some found)
        (Option.isNone_iff_eq_none.mp ok)
      have name : z.name = y := by simpa using List.find?_some found
      rw [name] at root
      have full : m.store.holds (Place.binding f.act y) = true := by
        simp [Store.holds, Store.get?, Place.binding, root]
      exact ⟨binding_exists roots full, full⟩
  -- what the program's form and the analysis give of the guard's places
  have clean : (accessRejection (ctxAt R.tc (R.pr fn) b j) a p).toList ++
      guard.filterMap (accessRejection (ctxAt R.tc (R.pr fn) b j) (a.bindRef x [.path ⟨.state x, []⟩])) = [] :=
    event_not_rejected reach.1.1
    (show nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) by
      simp [nodeAt?, body, input, atNode, ctxAt]) [] (.atomicBegin x p guard) [] only
  have checked := RowOwners.evs_check _ named body atNode input (pre := []) (post := []) only
  have begun := (callsTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? atNode)
    (show Ev.atomicBegin x p guard ∈ node.evs by rw [only]; exact List.mem_singleton_self _)).1
  have judged : ∀ q ∈ guard,
      Ground (ctxAt R.tc (R.pr fn) b j) m.store (R.rootTy st.frames m.store) f.act (boundSoFar f.act []) q ∧
      namesPart q = false ∧ stepsTyped R.tc b q = true ∧
      ((∃ y, q.root = .binding y) ∨ ∃ y, q.root = .constant y) ∧
      ∀ y, Through (ctxAt R.tc (R.pr fn) b j) q y →
        FirstEvent.Valid (a.bindRef x [.path ⟨.state x, []⟩]).holders y := by
    intro q hq
    have ok : accessRejection (ctxAt R.tc (R.pr fn) b j) (a.bindRef x [.path ⟨.state x, []⟩]) q = none :=
      List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2 q hq
    have ready := FirstEvent.access ok
    simp only [Bool.and_eq_true, List.all_eq_true] at checked
    obtain ⟨⟨named, captured⟩, _⟩ := checked
    have valid : ∀ y, Through (ctxAt R.tc (R.pr fn) b j) q y →
        FirstEvent.Valid (a.bindRef x [.path ⟨.state x, []⟩]).holders y := by
      rintro y (through | ⟨i, step, var, through⟩)
      · exact ready.1 y through
      · have key : ((ctxAt R.tc (R.pr fn) b j).body.keyVar? i).bind (fun k =>
            placeRejection (ctxAt R.tc (R.pr fn) b j) (a.bindRef x [.path ⟨.state x, []⟩]) (keyPlace k)) = none :=
          List.findSome?_eq_none_iff.mp (Option.or_eq_none_iff.mp ok).2 (.key i) step
        rw [var] at key
        have none_ : keyRejection (ctxAt R.tc (R.pr fn) b j) (a.bindRef x [.path ⟨.state x, []⟩]) (keyPlace y) =
            none := by
          unfold keyRejection
          rw [key_below through]
          rfl
        exact (FirstEvent.access (Option.or_eq_none_iff.mpr ⟨key, none_⟩)).1 y through
    refine ⟨{
      roots := roots
      own := fun y t _ ty => by
        show b.isOwn y = true
        simp [Body.isOwn, typed y t ty]
      root := fun y own => root_good rfl fun u ty => by
        have alive : y ∈ a.live := ready.2 y own
        exact ⟨(there y alive).1, live_fit fits alive (typed y u ty)⟩
      constant := fun y _ => root_good rfl fun u ty =>
        ⟨rfl, constantsHeld_fit (constantsHeld_reached reach.2.2.2.1 reach.2.2.1) ty⟩
      held := fun y through => by
        obtain ⟨v, _, root, _⟩ := holds y (ready.1 y through)
        have full : m.store.holds (Place.binding f.act y) = true := by
          simp [Store.holds, Store.get?, Place.binding, root]
        exact ⟨binding_exists roots full, full⟩
      selected := fun y through z hz d hd => by
        obtain ⟨v, sel, root, selects, good⟩ := holds y (ready.1 y through)
        have hz : (m.store.root? (.binding f.act y)).bind Held.sel? = some z := hz
        rw [root, Option.bind_some, selects] at hz
        obtain rfl := Option.some.inj hz
        exact (good.1 d hd).2
      keys := fun y key z hz d hd => by
        obtain ⟨v, sel, root, selects, good⟩ := holds y (valid y (.inr key))
        have hz : (m.store.root? (.binding f.act y)).bind Held.sel? = some z := hz
        rw [root, Option.bind_some, selects] at hz
        obtain rfl := Option.some.inj hz
        exact (good.1 d hd).1
      syms := fun e he i hi y hy => by
        have alive := captured i (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨q, List.mem_append_right _ hq, List.mem_flatMap.mpr ⟨e, he, hi⟩⟩))
        have hy : b.syms.find? (·.1 == i) = some y := hy
        rw [hy] at alive
        have alive : a.readable y.2 = true := alive
        exact readable y.2 alive }, ?_, ?_, ?_, valid⟩
    · cases parts : namesPart q with
      | false => rfl
      | true => simp [accessRejection, placeRejection, parts] at ok
    · simp only [evTyped, decl] at begun
      split at begun
      · simp only [Bool.and_eq_true, List.all_eq_true] at begun
        exact begun.1.2 q hq
      · cases begun
    · have root := named q (List.mem_append_right _ hq)
      split at root
      · rename_i y hy
        exact .inl ⟨y, hy⟩
      · rename_i y hy
        exact .inr ⟨y, hy⟩
      · cases root
  -- each read of the guard is one of its places' reads
  have header := headers m s st f callers o h seen next fn j (ctxAt R.tc (R.pr fn) b j) a node reach.2.2.1
    live hs hp hm words others hf point (by simp [nodeAt?, body, input, atNode, ctxAt])
  refine reads_of_attempts (fun q k acc ok => ?_) _ [] header.2
  simp only [guardRealizes] at ok
  obtain ⟨sa, index, ok⟩ := any_witness ok
  obtain ⟨matched, held⟩ := Bool.and_eq_true_iff.mp ok
  have member := List.mem_of_getElem? index
  simp only [guardReads, only, Ev.guardAccesses] at member
  obtain ⟨g, inside, member⟩ := List.mem_flatMap.mp member
  obtain ⟨ground, parts, steps, rooted, valid⟩ := judged g inside
  have found : There (ctxAt R.tc (R.pr fn) b j) m.store f.act (boundSoFar f.act []) g q := by
    rcases List.mem_append.mp member with resolving | itself
    · exact resolved_there (acc := { kind := .read, place := q }) law ground parts steps rooted
        resolving matched held
    · rw [List.mem_singleton.mp itself] at held
      exact place_itself (acc := { kind := .read, place := q }) law ground parts rooted held
  obtain ⟨origin, exist, full⟩ := found
  have admits : ({ kind := .read, place := q } : Access).admitted [o] = true := by
    unfold Access.admitted
    dsimp only
    rcases origin with ⟨y, root⟩ | ⟨y, _, root⟩ | ⟨y, z, through, selects, d, hd, root⟩
    · simp [root]
    · simp [root]
    · obtain ⟨v, sel, bound, selected, good⟩ := holds y (valid y through)
      have selects : (m.store.root? (.binding f.act y)).bind Held.sel? = some z := selects
      rw [bound, Option.bind_some, selected] at selects
      obtain rfl := Option.some.inj selects
      have within := good.2 d hd
      rw [← root] at within
      cases at_ : q.root with
      | state o' =>
        rw [at_] at within
        exact List.contains_iff_mem.mpr within
      | _ => simp
  simp [Access.defined, exist, full, admits]

end Kernel
