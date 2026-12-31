module

public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.OwnProofs.KeyNames
public import Whitefoot.OwnProofs.PlaceReads
public import Whitefoot.OwnProofs.ReferenceReads
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.OwnProofs.StateHeld
public import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Each read of a waiting guard is defined (part L4)

An atomic statement's guard is evaluated once its strand owes nothing and no
other statement holds an object of it. An evaluation makes its reads one after
another in one store and writes nothing, so what the store holds at the start
holds at each read (`reads_of_attempts`). That store holds what the analysis
says at the statement's begin: the frame agrees with the state on entry to the
node, and the state the guard is judged in has the statement's bindings
besides, each of which names an object's state, of the type it declares
(`guardStateFit`). So each read of a guard's place is at a place that exists
and holds a value (`PlaceReads.resolved_there`, `PlaceReads.place_itself`), a
byte of a map's key too, since the analysis refuses a guard whose key is read
through an invalid reference.

The statement admits it too. The strand holds no object while it waits, so no
other reference of the frame selects a place of a state (`stateRootsHeld`), and
each binding of the statement names one of the objects the evaluation is made
for.
-/

@[expose] public section


namespace Kernel
namespace GuardReads

open PlaceReads

/-- An evaluation whose attempts are each defined, and at no one-word cell,
where they pass the check has only defined reads. -/
theorem reads_of_attempts {holding : List ObjId} {s : Store} {check : Test → List Access → Bool}
    (each : ∀ p k acc, check (.read p k) acc = true →
      (∀ w, p.root ≠ .word w) ∧ ({ kind := .read, place := p } : Access).defined s holding = true) :
    ∀ (t : Test) (acc : List Access), t.attemptsAll holding check s acc = true → t.ReadsDefined holding s := by
  intro t
  induction t with
  | read p k ih =>
    intro acc all
    obtain ⟨cell, defined⟩ := each p k acc (by
      simp only [Test.attemptsAll, Bool.and_eq_true] at all
      exact all.1)
    have held : s.holds p = true := by
      have parts := defined
      unfold Access.defined at parts
      simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).1).2
    obtain ⟨h, get⟩ := Option.isSome_iff_exists.mp held
    cases root : p.root with
    | word w => exact absurd root (cell w)
    | _ =>
      simp only [Test.attemptsAll, root, defined, get, Bool.and_eq_true] at all
      exact ⟨cell, h, defined, get, ih h _ all.2⟩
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

/-- The base of a run of elements lies at a root of a type. -/
theorem base_rooted {t : Ty} {base : RunBase} {es : List Place}
    (placed : RowEdit.selectionPlaced tc s rt t (.elems base es) = true) : ∃ T, rt base.toPlace.root = some T := by
  rw [selectionPlaced_elems] at placed
  simp only [RowEdit.selectionTyped, Bool.and_eq_true] at placed
  cases stored : RowEdit.storageAt tc s rt base.toPlace with
  | none => simp [stored] at placed
  | some u => exact RowEdit.Placed.rooted (.inl ⟨u, (RowEdit.storage_facts stored).1⟩)

/-- A valid reference variable of a frame that agrees holds a selection of its
declared type, each place of which exists and fits. -/
theorem holder_placed (agree : frameAgrees tc val s trace rt b act [] releasing a = true)
    (shared : frameShared tc val s rt b act G a) {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) :
    ∃ v t sel u, s.root? (.binding act z.name) = some v ∧ b.decl? z.name = some (t, .ref) ∧ v.sel? = some sel ∧
      RowEdit.selectionPlaced tc s rt t sel = true ∧ ∀ d ∈ sel.places, s.placeExists d = true ∧
        RowFormedStep.PlaceAt tc s rt u d ∧ holdsFitExcept tc s u d [] = true := by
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
  obtain rfl := Option.some.inj (targets.symm.trans (RowFormedStep.held_parts selects).1)
  exact ⟨v, t, sel, u, root, decl, selects, placed, fun d hd => ⟨List.all_eq_true.mp exist d hd, each d hd, fit d hd⟩⟩

/-- So its places are sound, and what it reaches lies at a root of a type. -/
theorem holder_good (agree : frameAgrees tc val s trace rt b act [] releasing a = true)
    (shared : frameShared tc val s rt b act G a) {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) :
    ∃ v sel, s.root? (.binding act z.name) = some v ∧ v.sel? = some sel ∧ v.targets = some sel.places ∧
      (∀ d ∈ sel.places, s.placeExists d = true ∧ s.holds d = true ∧ Sound tc s rt [] d) ∧
        ∀ d ∈ sel.reach, ∃ T, rt d.root = some T := by
  obtain ⟨v, t, sel, u, root, _, selects, placed, each⟩ := holder_placed agree shared mem valid
  refine ⟨v, sel, root, selects, (RowFormedStep.held_parts selects).1, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨there, at_, fit⟩ := each d hd
    exact ⟨there, holds_of_holdsFitExcept_nil fit, good_of_placed at_ there fit⟩
  · cases sel with
    | one q => exact (each d hd).2.1.rooted
    | elems base es =>
      rcases ov_reach_elems.mp hd with inside | ⟨_, rfl⟩
      · exact (each d inside).2.1.rooted
      · exact base_rooted placed

end Frame

end GuardReads

open GuardReads in
/-- The frame still agrees at the beginning of the statement, even
when another strand holds the object and the guard cannot be tested. It asks for the
arrival at the machine and nothing of the machine's own answers. -/
theorem GuardReads.waiting_frame {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (agreed : R.AgreedRun m) (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o h seen next) (hf : st.frames = f :: callers) :
    ∃ fn j b node a G x p guard, st.holding = [] ∧ R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      b.nodes[j]? = some node ∧ R.stateAt fn j = some a ∧ node.evs = [.atomicBegin x p guard] ∧
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true ∧
      frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G a := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have top : f ∈ st.frames := by rw [hf]; exact List.mem_cons_self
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
  obtain ⟨fn', j', b', a', G, point', body', state', shared⟩ := agreed.share live s st hs f top
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [state] at state'
  obtain rfl := Option.some.inj state'
  rw [hp] at agree
  exact ⟨fn, j, b, node, a, G, x, p, guard, free, point, body, atNode, state, only, agree, shared⟩

open GuardReads in
/-- What a strand's frame has where it evaluates the guard of an atomic
statement: its node begins the statement and does nothing else, the frame
agrees with the state on entry to the node, and each of the statement's
bindings names the state of one of its objects, of the type it declares, which
holds a value. -/
theorem GuardReads.waiting_at {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} (reach : R.Reached m) (live : m.ended = none) (calm : R.Calm m) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o h seen next) (words : h.words[seen.length]? = none)
    (others : (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false)
    (hf : st.frames = f :: callers) :
    ∃ fn j b node a G x p guard, st.holding = [] ∧ R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      b.nodes[j]? = some node ∧ R.stateAt fn j = some a ∧ node.evs = [.atomicBegin x p guard] ∧
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true ∧
      frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G a ∧
      ∀ y ∈ (Ev.atomicBegin x p guard).begun, ∃ i ∈ h.held o, ∃ t,
        m.store.root? (.binding f.act y) = some (.ref ⟨.state i, []⟩ []) ∧ b.decl? y = some (t, .ref) ∧
          R.rootTy st.frames m.store (.state i) = some t ∧
            holdsFitExcept R.tc m.store t ⟨.state i, []⟩ [] = true := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  obtain ⟨fn, j, b, node, a, G, x, p, guard, free, point, body, atNode, state, only, agree, shared⟩ :=
    waiting_frame reach (allAgree_of_agreeing returnAgrees R m reach) live hs hp hm hf
  have last : node.evs.getLast? = some (.atomicBegin x p guard) := by rw [only]; rfl
  -- its bindings name the objects' states, which fit the types they declare
  have binder : ∀ y ∈ (Ev.atomicBegin x p guard).begun, y ∈ b.atomicBinders := fun y hy =>
    Body.mem_atomicBinders.mpr ⟨node, List.mem_of_getElem? atNode, _, by rw [only]; exact List.mem_singleton_self _, hy⟩
  have fitted : ∀ i ∈ h.held o, ∃ y ∈ (Ev.atomicBegin x p guard).begun, ∃ t,
      m.store.root? (.binding f.act y) = some (.ref ⟨.state i, []⟩) ∧ b.decl? y = some (t, .ref) ∧
        holdsFitExcept R.tc m.store t ⟨.state i, []⟩ [] = true := by
    have fit := reach.known.contents.guardFit live calm st mem
    have statement : statementAt R.prog R.nodeOf f = some (b, guard.named x p) := by
      simp [statementAt, point, body, atNode, last]
    unfold guardStateFit at fit
    simp only [hp, hm, words, Option.isSome_none, others, Bool.false_or, hf, List.head?_cons, Option.bind_some,
      statement] at fit
    intro i hi
    obtain ⟨⟨y, q⟩, named, both⟩ := List.any_eq_true.mp (List.all_eq_true.mp fit i hi)
    simp only [Bool.and_eq_true] at both
    obtain ⟨names, typed⟩ := both
    split at typed
    · rename_i t decl
      refine ⟨y, List.mem_map.mpr ⟨_, named, rfl⟩, t, ?_, decl, typed⟩
      have names := eq_of_beq names
      unfold boundState at names
      split at names
      · rename_i root
        cases names
        exact root
      · cases names
    · cases typed
  have bound : ∀ y ∈ (Ev.atomicBegin x p guard).begun, ∃ i ∈ h.held o, ∃ t,
      m.store.root? (.binding f.act y) = some (.ref ⟨.state i, []⟩ []) ∧ b.decl? y = some (t, .ref) ∧
        R.rootTy st.frames m.store (.state i) = some t ∧
          holdsFitExcept R.tc m.store t ⟨.state i, []⟩ [] = true := by
    intro y hy
    obtain ⟨i, hi, root⟩ := ((Hold.hold_inv reach).wr st mem o h seen next f callers hm hf).2.1 y
      ⟨fn, j, b, node, point, body, atNode, _, last, hy⟩
    obtain ⟨z, hz, t, zroot, decl, fit⟩ := fitted i hi
    obtain ⟨t', decl', ty⟩ := StepShares.binder_type reach mem hf point body (binder z hz) zroot
    obtain rfl := (Prod.mk.inj (Option.some.inj (decl.symm.trans decl'))).1
    obtain ⟨t', own, ty'⟩ := StepShares.binder_type reach mem hf point body (binder y hy) root
    obtain rfl := Option.some.inj (ty.symm.trans ty')
    exact ⟨i, hi, t, root, own, ty, fit⟩
  exact ⟨fn, j, b, node, a, G, x, p, guard, free, point, body, atNode, state, only, agree, shared, bound⟩

open GuardReads PlaceReads in
/-- What each read a waiting guard attempts is of. Its header's test passes a
check at each point it reaches, and a read that passes is defined and of no
one-word cell. Where it reads a whole binding of the activation that holds a
reference, the reference is valid in the trace or the binding is the
statement's own, which `atomicBindingValid` gives. -/
theorem GuardReads.attempts_checked {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} (reach : R.Reached m) (headers : R.HeadersMatchTheirStatements)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (live : m.ended = none) (calm : R.Calm m) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o h seen next) (words : h.words[seen.length]? = none)
    (others : (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false)
    (hf : st.frames = f :: callers) :
    ∃ check : Test → List Access → Bool, (h.test (seen.map (·.1))).attemptsAll (h.held o) check m.store [] = true ∧
      ∀ q k acc, check (.read q k) acc = true → (∀ w, q.root ≠ .word w) ∧
        ({ kind := .read, place := q } : Access).defined m.store (h.held o) = true ∧
        ∀ y held, q = Place.binding f.act y → m.store.get? q = some held → held.targets = none ∨
          refValid m.trace (.binding f.act y) = true ∨ Pr.BeginAt R f y := by
  have top : f ∈ st.frames := by rw [hf]; exact List.mem_cons_self
  have law : LawfulCells R.tc := reach.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have roots : RootsExist m.store := (reach.2.2.1.placed).2.1
  obtain ⟨fn, j, b, node, a, G, x, p, guard, free, point, body, atNode, state, only, agree, shared, bound⟩ :=
    waiting_at reach live calm hs hp hm words others hf
  obtain ⟨_, formed⟩ := StepShares.out_of reach body atNode state
  have input := Realized.ins_of_stateAt body state
  have present : ∀ {i : ObjId} {t : Ty}, holdsFitExcept R.tc m.store t ⟨.state i, []⟩ [] = true →
      m.store.placeExists ⟨.state i, []⟩ = true := by
    intro i t held
    unfold holdsFitExcept at held
    cases root : m.store.get? ⟨.state i, []⟩ with
    | none => simp [root, exemptUnder] at held
    | some v =>
      cases v with
      | owned v => exact RowFormedStep.value_exists roots root
      | ref => simp [root, exemptUnder] at held
      | range => simp [root, exemptUnder] at held
  -- what each reference variable the guard may read holds
  have holds : ∀ y, FirstEvent.Valid (a.bindStates (guard.named x p)).holders y →
      ∃ v sel, m.store.root? (.binding f.act y) = some v ∧ v.sel? = some sel ∧ (∀ d ∈ sel.places,
        m.store.placeExists d = true ∧ m.store.holds d = true ∧ Sound R.tc m.store (R.rootTy st.frames m.store) [] d) ∧
          ∀ d ∈ sel.reach, ExitFacts.stateHeld (h.held o) d.root ∧ ∀ w, d.root ≠ .word w := by
    rintro y ⟨z, found, valid⟩
    have name : z.name = y := by simpa using List.find?_some found
    rcases AState.mem_bindStates.mp (List.mem_of_find?_eq_some found) with ⟨old, _⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨v, sel, root, selects, places, good, rooted⟩ := holder_good agree shared old valid
      refine ⟨v, sel, name ▸ root, selects, good, fun d hd => ⟨?_, fun w word => ?_⟩⟩
      rotate_left
      · obtain ⟨T, typed⟩ := rooted d hd
        rw [word] at typed
        cases show (none : Option Ty) = some T from typed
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
    · obtain ⟨i, hi, t, saved, _, stateTy, fit⟩ := bound w.1 (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have name : w.1 = y := name
      rw [name] at saved
      refine ⟨_, _, saved, rfl, fun d hd => ?_, fun d hd => ?_⟩
      rotate_left
      · rw [List.mem_singleton.mp hd]
        exact ⟨hi, fun w word => by simp at word⟩
      rw [List.mem_singleton.mp hd]
      refine ⟨present fit, holds_of_holdsFitExcept_nil fit, root_good rfl fun u ty => ?_⟩
      obtain rfl := Option.some.inj (stateTy.symm.trans ty)
      exact ⟨present fit, fit⟩
  -- each live binding fits the type it declares
  have typed : ∀ y t, R.rootTy st.frames m.store (.binding f.act y) = some t → b.decl? y = some (t, .own) := by
    intro y t ty
    rw [hf] at ty
    exact decl_of_type point body ty
  have fits : liveFit R.tc m.store b f.act [] a = true := by
    unfold frameAgrees fitsIn at agree
    simp only [Bool.and_eq_true] at agree
    exact agree.1.1.1.1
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
  have clean : (guard.named x p).filterMap (fun y => accessRejection (ctxAt R.tc (R.pr fn) b j) a y.2) ++
      guard.guard.filterMap (accessRejection (ctxAt R.tc (R.pr fn) b j) (a.bindStates (guard.named x p))) = [] :=
    event_not_rejected reach.1.1
    (show nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) by
      simp [nodeAt?, body, input, atNode, ctxAt]) [] (.atomicBegin x p guard) [] only
  have checked := RowOwners.evs_check _ named body atNode input (pre := []) (post := []) only
  have begun := (callsTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? atNode)
    (show Ev.atomicBegin x p guard ∈ node.evs by rw [only]; exact List.mem_singleton_self _)).1
  let event := Ev.atomicBegin x p guard
  let ctx := ctxAt R.tc (R.pr fn) b j
  let stateIn := a.bindStates (guard.named x p)
  have order := callsTyped_origins reach.1.2.2.2.1 body
  have eventMem : event ∈ node.evs := by rw [only]; exact List.mem_singleton_self _
  have original : ∀ q ∈ guard.guard, accessRejection ctx stateIn q = none :=
    fun q hq => List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2 q hq
  let source := fun q => q ∈ guard.guard ∨ ∃ i, (i,q) ∈ b.directKeys ∧ q ∈ event.keyInputs b
  have capturedAt : ∀ {q}, source q → ∀ {e}, e ∈ q.steps → ∀ {i}, i ∈ e.syms → i ∈ event.capturesIn b := by
    rintro q (hq | ⟨_,_,hq⟩) e he i hi
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨q, List.mem_append_right _ hq, List.mem_flatMap.mpr ⟨e, he, hi⟩⟩))
    · exact Ev.input_capture hq he hi
  have judged : ∀ q, source q → accessRejection ctx stateIn q = none →
      (∀ W, Ground (ctxAt R.tc (R.pr fn) b j) m.store (R.rootTy st.frames m.store) f.act (boundSoFar f.act []) [] W q) ∧
      namesPart q = false ∧ stepsTyped R.tc b q = true ∧
      ((∃ y, q.root = .binding y) ∨ ∃ y, q.root = .constant y) ∧
      ∀ y, Through (ctxAt R.tc (R.pr fn) b j) q y →
        FirstEvent.Valid (a.bindStates (guard.named x p)).holders y := by
    intro q hq ok
    have ready := FirstEvent.access ok
    simp only [Bool.and_eq_true, List.all_eq_true] at checked
    obtain ⟨⟨⟨named, captured⟩, _⟩, _⟩ := checked
    have valid : ∀ y, Through (ctxAt R.tc (R.pr fn) b j) q y →
        FirstEvent.Valid (a.bindStates (guard.named x p)).holders y := by
      rintro y (through | key)
      · exact ready.1 y through
      · exact access_keys ok y key
    refine ⟨fun W => {
      own := fun y t _ ty => by
        show b.isOwn y = true
        simp [Body.isOwn, typed y t ty]
      root := fun y own => root_good rfl fun u ty => by
        have alive : y ∈ a.live := by
          have alive := ready.2 y own
          rwa [AState.bindStates_live] at alive
        exact ⟨(there y alive).1, live_fit fits alive (typed y u ty)⟩
      constant := fun y _ => root_good rfl fun u ty =>
        ⟨rfl, constantsHeld_fit (reach.2.2.1.constantsHeld reach.2.2.2.1) ty⟩
      held := fun y through => by
        obtain ⟨v, _, root, _⟩ := holds y (ready.1 y through)
        have full : m.store.holds (Place.binding f.act y) = true := by
          simp [Store.holds, Store.get?, Place.binding, root]
        exact ⟨binding_exists roots full, full⟩
      selected := fun y through z hz d hd _ _ => by
        obtain ⟨v, sel, root, selects, good⟩ := holds y (ready.1 y through)
        have hz : (m.store.root? (.binding f.act y)).bind Held.sel? = some z := hz
        rw [root, Option.bind_some, selects] at hz
        obtain rfl := Option.some.inj hz
        exact .inl (good.1 d hd).2.2
      syms := fun e he i hi y hy => by
        have alive := captured i (capturedAt hq he hi)
        have hy : b.syms.find? (·.1 == i) = some y := hy
        rw [hy] at alive
        have alive : a.readable y.2 = true := alive
        exact readable y.2 alive }, ?_, ?_, ?_, valid⟩
    · cases parts : namesPart q with
      | false => rfl
      | true => simp [accessRejection, placeRejection, parts] at ok
    · rcases hq with hq | ⟨_,defn,_⟩
      · simp only [evTyped, Bool.and_eq_true, List.all_eq_true] at begun
        exact begun.1.2 q hq
      · exact FirstAccess.directSteps order defn
    · have root := named q (show q ∈ event.places ++ event.guardPlaces ++ event.keyInputs b from
        hq.elim (fun h => List.mem_append_left _ (List.mem_append_right _ h))
          fun ⟨_,_,h⟩ => List.mem_append_right _ h)
      split at root
      · rename_i y hy
        exact .inl ⟨y, hy⟩
      · rename_i y hy
        exact .inr ⟨y, hy⟩
      · cases root
  -- each read of the guard is one of its places' reads
  have header := headers m s st f callers o h seen next fn j (ctxAt R.tc (R.pr fn) b j) a node reach.2.2.1
    calm live hs hp hm words others hf point (by simp [nodeAt?, body, input, atNode, ctxAt])
  refine ⟨_, header.2, fun q k acc ok => ?_⟩
  simp only [guardRealizes] at ok
  obtain ⟨sa, index, ok⟩ := any_witness ok
  obtain ⟨matched, held⟩ := Bool.and_eq_true_iff.mp ok
  have member := List.mem_of_getElem? index
  simp only [guardReads, only, Ev.guardAccesses] at member
  obtain ⟨outer, inside, member⟩ := List.mem_flatMap.mp member
  let kw := keyWidths (R.val m f)
  have guardOnly : computedInputs b b.inlineOffsets outer = [] := by
    have eager : ((Ev.atomicBegin x p guard).places ++ (Ev.atomicBegin x p guard).guardPlaces).all
        (fun q => (computedInputs b b.inlineOffsets q).isEmpty) = true :=
      callsTyped_eager reach.1.2.2.2.1 body (List.mem_of_getElem? atNode) eventMem
    exact List.isEmpty_iff.mp (List.all_eq_true.mp eager outer (List.mem_append_right _ inside))
  -- Keep the actual supplying place, even when the outer map and the
  -- operand have different roots and the range contains another key.
  have supply : ∃ g, source g ∧ accessRejection ctx stateIn g = none ∧
      ((sa ∈ resolveWithKeys (keyAccesses kw b stateIn) ctx stateIn g ∨
        ∃ i n, (i,g) ∈ b.directKeys ∧ sa = ⟨.read,resolve stateIn g,false,none,some (.key ⟨none,i,some n⟩)⟩) ∨
        sa ∈ valueRead kw ctx stateIn g) := by
    have clear := original outer inside
    change sa ∈ resolveInputs kw ctx stateIn outer ++ valueRead kw ctx stateIn outer at member
    rcases List.mem_append.mp member with h | h
    · rcases resolveInputs_cases h with h | ⟨r,used,_⟩
      · let P := fun r => event.checksInputs b r ∧ accessRejection ctx stateIn r = none ∧
          (r = outer ∨ r ∈ event.keyInputs b)
        have base : P outer := ⟨Ev.checksInputs_start (List.mem_append_right _ inside),clear,.inl rfl⟩
        have step : ∀ r i u, P r → .key i ∈ (writtenSteps ctx r).2 → (i,u) ∈ b.directKeys → P u := by
          intro r i u prev atKey defn
          obtain ⟨mem,sub⟩ := Ev.checksInputs_step order prev.1 (written_sub atKey) defn
          exact ⟨sub,access_direct_operand order prev.2.1 atKey defn,.inr mem⟩
        rcases origin_resolution_induction P base step h with plain | ⟨i,g,defn,valid,what⟩
        · exact ⟨outer,.inl inside,clear,.inl (.inl plain)⟩
        have src : source g := valid.2.2.elim (fun eq => .inl (eq.symm ▸ inside))
          (fun hg => .inr ⟨i,defn,hg⟩)
        exact ⟨g,src,valid.2.1,.inl (what.imp_right fun ⟨n,_,eq⟩ => ⟨i,n,defn,eq⟩)⟩
      · exact absurd used (by change r ∉ computedInputs b b.inlineOffsets outer; simp [guardOnly])
    · exact ⟨outer,.inl inside,clear,.inr h⟩
  obtain ⟨g,src,clear,member⟩ := supply
  obtain ⟨ground, parts, steps, rooted, valid⟩ := judged g src clear
  -- a reference that it reads is one the guard's place goes through
  have begins : ∀ y ∈ (Ev.atomicBegin x p guard).begun, Pr.BeginAt R f y := fun y hy =>
    ⟨fn, j, b, node, point, body, atNode, _, by rw [only]; rfl, hy⟩
  have kept : ∀ z ∈ a.holders, z.invalid = none → refValid m.trace (.binding f.act z.name) = true := by
    intro z mem valid
    obtain ⟨_, _, _, _, _, _, valid, _⟩ := holder_of_frameAgrees agree mem valid
    exact valid
  have valid_ : ∀ y held, q = Place.binding f.act y → m.store.get? q = some held → held.targets = none ∨
      refValid m.trace (.binding f.act y) = true ∨ Pr.BeginAt R f y := by
    intro y held_ at_ get
    rcases member with resolving | itself
    rotate_left
    · rw [valueRead_mem itself] at held
      obtain ⟨w, owned⟩ := (place_itself (acc := { kind := .read, place := q }) law (ground q) roots (by simp) parts
        rooted held).2.1
      have owned : m.store.get? q = some (.owned w) := owned
      rw [owned] at get
      cases get
      exact .inl rfl
    cases targets : held_.targets with
    | none => exact .inl rfl
    | some ts =>
      refine .inr ?_
      have keyed : ∀ i, .key i ∈ g.steps → ∀ x, (ctxAt R.tc (R.pr fn) b j).body.keyVar? i = some x →
          KeyTyped (ctxAt R.tc (R.pr fn) b j) x := by
        intro i hi x var
        rcases src with hg | ⟨_,defn,_⟩
        · have keys := keysTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? atNode)
            eventMem (List.mem_append_right _ hg)
          exact keysTyped_saved keys hi var
        · exact FirstAccess.input_key_typed order defn hi var
      rcases resolving with resolving | ⟨i,n,_,rfl⟩
      rotate_left
      · simp only [accessHeld, Option.all_some, keyHeld] at held
        split at held
        · first
            | contradiction
            | (rename_i empty; cases empty)
        · obtain ⟨_,_,ok⟩ := any_witness held
          have value := (Bool.and_eq_true_iff.mp ok).2
          simp only [get] at value
          cases held_ <;> first | (cases targets; done) | (cases value; done)
        · cases held
      have names := reference_named (acc := { kind := .read, place := q }) at_
        (by rw [← at_, get]; simp) (fun v owned => by
          rw [← at_, get] at owned
          cases owned
          cases targets) rooted keyed resolving matched held
      rcases names with through | ⟨e, he, _, i, hi, z, found⟩
      · obtain ⟨z, found, ok⟩ := valid y through
        have name : z.name = y := by simpa using List.find?_some found
        rcases AState.mem_bindStates.mp (List.mem_of_find?_eq_some found) with ⟨old, _⟩ | ⟨w, hw, eq⟩
        · rw [← name]
          exact .inl (kept z old ok)
        · rw [eq] at name
          rw [← show w.1 = y from name]
          exact .inr (begins w.1 (List.mem_map.mpr ⟨w, hw, rfl⟩))
      · simp only [Bool.and_eq_true, List.all_eq_true] at checked
        obtain ⟨⟨⟨_, captured⟩, _⟩, _⟩ := checked
        have alive := captured i (capturedAt src he hi)
        have found : b.syms.find? (·.1 == i) = some (z, y) := found
        rw [found] at alive
        have alive : a.readable y = true := alive
        rcases Bool.or_eq_true_iff.mp alive with alive | valid
        · -- a live binding holds an owned value
          have alive := List.contains_iff_mem.mp alive
          obtain ⟨t, decl⟩ := own_decl (owned y alive)
          have fit := live_fit fits alive decl
          unfold holdsFitExcept at fit
          rw [← at_, get] at fit
          cases held_ with
          | owned v => cases targets
          | ref => simp [exemptUnder] at fit
          | range => simp [exemptUnder] at fit
        · obtain ⟨z, found, ok⟩ := any_witness valid
          have name : z.name = y := by simpa using List.find?_some found
          rw [← name]
          exact .inl (kept z (List.mem_of_find?_eq_some found) (Option.isNone_iff_eq_none.mp ok))
  have found : There (ctxAt R.tc (R.pr fn) b j) m.store f.act (boundSoFar f.act []) g q := by
    rcases member with resolving | itself
    · rcases resolving with resolving | ⟨i,n,defn,rfl⟩
      rotate_left
      · have sibs : SibsO (RowOperands.startSel ctx (formationStore m.store m.store f.act g.root)
            f.act (boundSoFar f.act []) g) := by
          have ranges := ExitOthers.rangesWellFormed_of_frameAgrees agree
          have same : formationStore m.store m.store f.act g.root = m.store := by
            rcases rooted with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> rfl
          rw [same, RowOperands.startSel]
          cases through : holderOf ctx g with
          | none => exact (ov_root_sibs ranges _).1
          | some y =>
            obtain ⟨v,z,root,sel,_⟩ := holds y (valid y (.inl through))
            change SibsO ((m.store.root? (.binding f.act y)).bind Held.sel?)
            rw [root,Option.bind_some,sel]
            cases v with
            | owned => cases sel
            | ref => cases sel; trivial
            | range => cases sel; exact (ov_root_range ranges root).1
        obtain ⟨origin,all⟩ := direct_key_there (acc := { kind := .read, place := q })
          law order defn sibs (ground q) (by simp) parts rooted held
        exact ⟨origin.origin,all⟩
      exact resolved_there (acc := { kind := .read, place := q }) law (fun _ => ground q)
        (fun k base es ref _ selects within _ => by
          obtain ⟨v, sel, bound, selected, good⟩ := holds k (valid k (.inr ref))
          have selects : (m.store.root? (.binding f.act k)).bind Held.sel? = some (.elems base es) := selects
          rw [bound, Option.bind_some, selected] at selects
          obtain rfl := Option.some.inj selects
          exact ⟨(good.1 _ within).1, (good.1 _ within).2.1⟩)
        roots parts (no_deref steps) rooted (by simp) resolving matched held
    · rw [valueRead_mem itself] at held
      have found := (place_itself (acc := { kind := .read, place := q }) law (ground q) roots (by simp) parts rooted
        held).1
      exact ⟨found.1.origin, found.2⟩
  obtain ⟨origin, exist, full⟩ := found
  have admits : ({ kind := .read, place := q } : Access).admitted (h.held o) = true := by
    unfold Access.admitted
    dsimp only
    rcases origin with ⟨y, root⟩ | ⟨y, _, root⟩ | ⟨y, z, through, selects, d, hd, root⟩
    · simp [root]
    · simp [root]
    · obtain ⟨v, sel, bound, selected, good⟩ := holds y (valid y through)
      have selects : (m.store.root? (.binding f.act y)).bind Held.sel? = some z := selects
      rw [bound, Option.bind_some, selected] at selects
      obtain rfl := Option.some.inj selects
      have within := (good.2 d hd).1
      rw [← root] at within
      cases at_ : q.root with
      | state o' =>
        rw [at_] at within
        exact List.contains_iff_mem.mpr within
      | _ => simp
  refine ⟨fun w word => ?_, by simp [Access.defined, exist, full, admits], valid_⟩
  rcases origin with ⟨y, root⟩ | ⟨y, _, root⟩ | ⟨y, z, through, selects, d, hd, root⟩
  · rw [root] at word
    cases word
  · rw [root] at word
    cases word
  · obtain ⟨v, sel, bound, selected, good⟩ := holds y (valid y through)
    have selects : (m.store.root? (.binding f.act y)).bind Held.sel? = some z := selects
    rw [bound, Option.bind_some, selected] at selects
    obtain rfl := Option.some.inj selects
    exact (good.2 d hd).2 w (root.symm.trans word)

/-- SHARE-2, OWN-17 and REF-2: no evaluation of a waiting guard is stuck at a
read. None is of a one-word cell: a guard reads bindings, constants and what
its reference variables select, and a selected place lies at a root of a type,
which a cell's word is not. -/
theorem guardReadsDefined : GuardReadsDefined := by
  intro C P Ty _ _ R m s st f callers o h seen next reach headers named live calm hs hp hm words others hf
  obtain ⟨_, all, each⟩ := GuardReads.attempts_checked reach headers named live calm hs hp hm words others hf
  exact GuardReads.reads_of_attempts (fun q k acc ok => ⟨(each q k acc ok).1, (each q k acc ok).2.1⟩) _ [] all

end Kernel
