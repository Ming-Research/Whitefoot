module

public import Whitefoot.DescribeProof.BodyKept
public import Whitefoot.DescribeProof.Returns.WrittenArguments
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.WaysKept.BelowArgument
public import Whitefoot.DescribeProof.WaysKept.CallerTarget
public import Whitefoot.DescribeProof.WaysKept.ContainerTypes
public import Whitefoot.DescribeProof.WaysKept.Enters
public import Whitefoot.DescribeProof.WaysKept.HostLayout
public import Whitefoot.DescribeProof.WaysKept.WindowStart

/-!
# A caller's reference still selects its target after a call [REF-2, WIN-1]

A call to a function with a body may change the words a lookup reads on the way
to a caller's target only through a reference it was passed. The word then lies
below a place that reference names, and so does its storage, since steps of types
lead to no word. What the reference names has its parameter's type at the call and
at the return, so the storage has its type's shape at both. It starts at the same
slot (`body_word`), and the slot of the target still holds a value. So the target
is the slot its offset selects at the return too (`body_settled_target`).

The caller's arrival holds there what the machine did where the call ended
(`body_end_store`).
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend

theorem owned_below (s : Store) (p : Place) (rest : Path) :
    ownedAt s (p.below rest) = (ownedAt s p).bind fun w => w.at? rest :=
  StateProof.ownedAt_suffix s p rest

/-- A value of a descriptor word's type has no parts. -/
theorem word_whole {Ty : Type} {tc : TypeCells Ty} (law : LawfulCells tc) {n : Nat} {a : Owned}
    (fit : fitsF tc n tc.word a [] = true) (i : Nat) (rest : Path) : a.at? (i :: rest) = none := by
  have prim := law.word_primitive
  cases n with
  | zero => simp [fitsF] at fit
  | succ n =>
    cases a with
    | agg heap tag ps => simp [fitsF, prim] at fit
    | keyed s => simp [fitsF] at fit
    | _ => simp [Owned.at?]

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- The arrival after a call to a function with a body holds what the machine in
which the call ended does, in a root of what the call passed, at a place apart from
the destinations the call left empty. In a named constant both are what the calling
row left. -/
theorem body_end_store (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {atEnd : Machine SourcePt} {a2 : ArrivalAt (R.setting src)}
    (kept : R.BodyStore src prior s earlier g (.call entry passed dests resume) store atEnd a2)
    {name : String} {v : Held} {us : List Place} (given : (name, v) ∈ passed) (ht : v.targets = some us)
    {q z : Place} (target : q ∈ us) (inRoot : z.root = q.root)
    (apart : ∀ d ∈ dests, store.get? d = none → d.overlaps z = false) :
    a2.store.get? z = atEnd.store.get? z ∧
      ((∃ c, z.root = .constant c) → atEnd.store.get? z = store.get? z) := by
  obtain ⟨k, rs, ends, agree⟩ := kept
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.runsAt free
      (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior))))).toLandsAt now,
      Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready, eq]
  obtain ⟨n₁, step, path⟩ := callee_path ex direct row returns after frames waits same
  obtain ⟨owned₀, run₀⟩ := (h.runsAt free reach₀).owned
  have owned₁ := ((h.runsAt free (reach₀.tail (s := .strand s) step)).owned).1
  have ownedₙ := ((h.runsAt free reachₙ).owned).1
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.edge owned₀.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  obtain ⟨fn, j, b, node, e, fa, ws, cb, _, point, caller, atNode, last, called, _, body, _⟩ :=
    ClauseReads.call_sides h.static owned₀ run₀ (Realized.run_running.mp (SharesKept.running_of from_ pending mode stack)) stack row.row
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called (path.onRun (w.realized src env start received)) ownedₙ
    returns.running frames waits
  obtain ⟨pos, begun, checked, _⟩ :=
    CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller atNode last called body
  obtain ⟨_, _, _, _, copy⟩ := passed_reference begun checked given ht
  obtain ⟨_, _, run₁, act₁⟩ := begun.running
  have older := (begun.under.passed_old begun.reached run₁ act₁ (begun.root copy) ht).1 q target
  rw [← inRoot] at older
  have runₙ : (w.realized src env start received).run.Running n s under k :=
    ⟨⟨ownedₙ.2.2.1, rfl, Realized.run_calm⟩, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  have atN := (begun.under.through begun.reached (path.onRun (w.realized src env start received)) ownedₙ runₙ resₙ).1
  constructor
  · have readable := CallWrites.kept_readable atN ownedₙ liveₙ returns.running (Or.inl older)
    have look : (n.afterRow s storeₙ evsₙ).strand? s = some under :=
      (ExitOthers.afterRow_strand? n s storeₙ evsₙ s).trans returns.running
    have root : KeptRoot s under.holding k.act z.root := by
      refine ⟨readable, fun x eq => ?_⟩
      rw [eq, began] at older
      refine absurd older (CallWrites.Ongoing.young ?_)
      exact Nat.le_refl _
    rw [← emptied_apart (q := z) (Control.vacated store (.call entry passed dests resume)) a2.store fun d mem => by
      obtain ⟨hd, gone⟩ := List.mem_filter.mp (show d ∈ dests.filter _ from mem)
      exact apart d hd (Option.isNone_iff_eq_none.mp gone)]
    exact (agree under look).get? z.path root
  · rintro ⟨c, eq⟩
    rw [Machine.afterRow_store]
    refine FrameStep.get?_of_root (q := z) ?_
    rw [eq]
    exact begun.consts ownedₙ resₙ c

/-- A place a passed reference names has its type of the setting, and the value
there is of the type chapter 7 gives that, at the call and at the return. At the
call it is a part of its root of that type, or a descriptor word. -/
theorem passed_place (h : DescribePremises w permits src env start received)
    {rty : (R.setting src).Ty} {t : R.BodyTy} {store last : Store} {rt : Root → Option R.BodyTy}
    {dests ts : List Place} {arg : Held} (own : R.ownType src rty = some t)
    (fits : CallWrites.FitsAcross (R.cells src) store last dests t arg ts)
    (located : ReferenceAt (R.cells src) store rt t arg) {q : Place} (mem : q ∈ heldPlaces arg) :
    ∃ el U, (q, el) ∈ arg.typedPlaces rty ∧ R.ownType src el = some U ∧
      holdsFitExcept (R.cells src) store U q [] = true ∧ holdsFitExcept (R.cells src) last U q [] = true ∧
      (typedAt (R.cells src) store rt U q = true ∨ U = (R.cells src).word) := by
  cases arg with
  | owned => cases mem
  | ref p ks =>
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨rty, t, List.mem_cons_self, own, fits.atCall, fits.atEnd, ?_⟩
    rcases located with part | word
    · exact .inl part.typed
    · have type := word.word
      unfold wordTyped at type
      exact .inr (eq_of_beq (Bool.and_eq_true_iff.mp type).1)
  | range base es ks =>
    obtain ⟨_, u, elem, all⟩ := located
    have found : (R.cells src).rangeElem? t = some u ∧
        es.all (fun q => holdsFitExcept (R.cells src) last u q []) = true := by
      have atEnd := fits.atEnd
      simp only [Held.sel?, selFitsExcept] at atEnd
      split at atEnd
      · rename_i e at_
        obtain rfl : e = u := Option.some.inj ((rangeElem_eq at_).symm.trans elem)
        exact ⟨at_, atEnd⟩
      · cases atEnd
    obtain ⟨el, element⟩ := Option.isSome_iff_exists.mp (h.types.ranges rty t u own found.1)
    obtain ⟨u', type, elem'⟩ := h.types.elements rty el t own element
    obtain rfl : u = u' := Option.some.inj (elem.symm.trans elem')
    exact ⟨el, u,
      List.mem_flatMap.mpr ⟨el, Option.mem_toList.mpr element, List.mem_map.mpr ⟨q, mem, rfl⟩⟩, type,
      (all q mem).fits, List.all_eq_true.mp found.2 q mem, .inl (all q mem).typed⟩

/-- What the place `y` that a written argument names holds across a call to a function
with a body. `store` is the store the calling row left and `last` the one the call ended
in; `s` and `t` are those of the caller's arrivals.

- `inA`: the place is in the set `A`, at the type `tp` its argument gives it.
- `before`, `after`: the arrivals hold there what the machine did, `c` and then `d`.
- `fits`, `fits'`: both are values of `U`, chapter 7's type of the place.
- `typed`: a named constant, which keeps its value, a descriptor word, or a part of a
  root, whose type `placeTy` knows. -/
structure ArgumentPlace (R : Reader) (src : SourceProgram) (rt : Root → Option R.BodyTy)
    (placeTy : (R.setting src).Ty → Option R.BodyTy) (store last s t : Store) (passed : List (String × Held))
    (A : Place → (R.setting src).Ty → Prop) (y : Place) (tp : (R.setting src).Ty) (U : R.BodyTy) (c d : Owned) :
    Prop where
  inA : A y tp
  own : R.ownType src tp = some U
  passed : ∃ name arg, (name, arg) ∈ passed ∧ arg.targets = some (heldPlaces arg) ∧ y ∈ heldPlaces arg
  before : ownedAt s y = some c
  after : ownedAt t y = some d
  row : store.get? y = some (.owned c)
  ended : last.get? y = some (.owned d)
  fits : fitsF (R.cells src) (c.size + 1) U c [] = true
  fits' : fitsF (R.cells src) (d.size + 1) U d [] = true
  typed : c = d ∨ U = (R.cells src).word ∨
    (placeTy tp = some U ∧ RowEdit.addressTy (R.cells src) store rt y = some U)

/-- **A place a call to a function with a body writes lies below one its argument names**,
in the set `written` puts the places of the written arguments in. -/
theorem argument_place (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    (kept : R.BodyStore src prior s earlier g (.call entry passed dests resume) store atEnd a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {A : Place → (R.setting src).Ty → Prop}
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    {x : String × Place} (hx : x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store) :
    ∃ y tp U c d, y.covers x.2 = true ∧ ArgumentPlace R src
      ((w.realized src env start received).run.rootTy strand.frames store) placeTy store atEnd.store a1.store a2.store
      passed A y tp U c d := by
  obtain ⟨name, x⟩ := x
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  obtain ⟨_, _, well, _⟩ := call_continues know h.accepts into state
  obtain ⟨sent, sentArgs, passedAt⟩ := actual.2 _ _ _ _ into state v admits covers
  obtain ⟨e, he, region, writes, writing, ⟨y, hy, over⟩, _⟩ :=
    written_region (wellFormed_iff.mp well) (ClauseReads.continuation_formed know.formed into state) sentArgs hx
  have param : (e.name, e.ty) ∈ info.ctx.params := by
    rw [← sentArgs.1]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨rty, referent⟩ : ∃ rty, (R.setting src).referent e.ty = some rty := by
    rcases (sentArgs.2.2 e he).2 with ⟨_, _, _, eq, _⟩ | ⟨_, rty, _, _, _, refers, _⟩
    · rw [eq] at hy
      cases hy
    · exact ⟨rty, refers⟩
  have own : g.act = act := (Others.read_ready (h.runsAt free reach).toLandsAt row.ready).symm.trans row.own
  have ends' : CalleeEnds R src prior s g.act earlier k rs atEnd := by rw [own]; exact ends
  obtain ⟨_, T, us, ownT, targets, fits, located, _⟩ :=
    DescribeProof.Returns.written_passed h know.formed free ex direct row into state ends' writes param referent
      (passedAt e he)
  have targets' : e.held.targets = some (heldPlaces e.held) := held_targets (List.mem_append_left _ hy)
  obtain rfl : heldPlaces e.held = us := Option.some.inj (targets'.symm.trans targets)
  obtain ⟨el, U, listed, ownU, fitCall, fitEnd, typed⟩ := passed_place h ownT fits located hy
  have apartY : ∀ dest ∈ dests, store.get? dest = none → dest.overlaps y = false :=
    fun dest hd gone => fits.taken dest hd gone y hy
  have callY : a1.store.get? y = store.get? y := actual.1.1 y apartY
  obtain ⟨endY, constY⟩ := body_end_store h free ex direct row kept (passedAt e he) targets' hy rfl apartY
  obtain ⟨c, valC, shapeC⟩ := ClauseReads.fits_value fitCall
  obtain ⟨d, valD, shapeD⟩ := ClauseReads.fits_value fitEnd
  refine ⟨y, el, U, c, d, over, {
    inA := written e.held e.ty rty referent x writing y el listed
    own := ownU
    passed := ⟨e.name, e.held, passedAt e he, targets', hy⟩
    before := by
      unfold ownedAt
      rw [callY, valC]
    after := by
      unfold ownedAt
      rw [endY, valD]
    row := valC
    ended := valD
    fits := shapeC
    fits' := shapeD
    typed := ?_ }⟩
  rcases typed with typed | word
  · by_cases constant : ∃ n, y.root = .constant n
    · have eq := constY constant
      rw [valC, valD] at eq
      cases eq
      exact .inl rfl
    have address := CallFill.address_of_typed (fun n eq => constant ⟨n, eq⟩) typed
    have roots := DescribeProof.WaysKept.rootType_match (placeTy := placeTy)
      (rt := (w.realized src env start received).run.rootTy strand.frames store) fun r s at_ =>
        DescribeProof.WaysKept.root_typed places
          (show stackRootTy (R.bodies src) w.nodeOf strand.frames store r = some s from at_)
    obtain ⟨el', known, _⟩ := DescribeProof.WaysKept.addressTy_led places.steps roots address
    obtain rfl := places.one el el' U ownU known
    exact .inr (.inr ⟨known, address⟩)
  · exact .inr (.inl word)

open DescribeProof.HeldReferences DescribeProof.ReferencesSelect in
/-- A changed lookup word identifies a storage below a written argument.
Its shape and the count of physical slots determine capacity. The protected
word can come from a caller binding or a callee entry copy. -/
theorem argument_layout (h : DescribePremises w permits src env start received)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    (law : LawfulCells (R.cells src)) {store last : Store} {rt : Root → Option R.BodyTy}
    {passed : List (String × Held)} {a1 a2 : ArrivalAt (R.setting src)}
    {held : Held} (heads : HeadsKept a1.store a2.store held)
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) a1.store A)
    {base : Place} {a b : Owned} {r u : Path} (along : LiesAlong held (base.below r))
    (here : ownedAt a1.store base = some a) (there : ownedAt a2.store base = some b)
    {t : (R.setting src).Ty} (reached : Reached (R.setting src) a1.store A (base.below u) t)
    {c d : Owned} (left : a.at? u = some c) (right : b.at? u = some d)
    (element : ((R.setting src).element t).isSome = true) {z : Int} {i : Nat}
    (slot : (R.setting src).slot t c z = some i)
    (pre : (u ++ (R.setting src).toRelSetting.slotPath t i) <+: r)
    {word : Path} (hw : word ∈ layoutPaths (R.setting src) t c (.slot z)) (diff : c.at? word ≠ d.at? word)
    {x y : Place} (hit : x.overlaps ((base.below u).below word) = true) (over : y.covers x = true)
    {el : (R.setting src).Ty} {U : R.BodyTy} {c₀ d₀ : Owned}
    (at_ : ArgumentPlace R src rt placeTy store last a1.store a2.store passed A y el U c₀ d₀)
    (protect : ∀ {name arg us}, (name, arg) ∈ passed → arg.targets = some us →
      ∀ {q p z : Place}, q ∈ us → p.root = q.root → store.holds p = true →
      ∀ {V}, RowEdit.storageAt (R.cells src) store rt p = some V → p.covers z = true →
      ((z ∈ heldPlaces held ∧ p.path.length < z.path.length) ∨ z ∈ held.support.places) →
      RowKept.SameHead (store.get? (p.below [Layout.head])) (last.get? (p.below [Layout.head]))) :
    (∀ path ∈ (R.setting src).layoutSupport t c (.slot z), c.at? path = d.at? path) ∧
      ((∀ path ∈ layoutPaths (R.setting src) t c (.slot z), c.at? path = d.at? path) ∨
        WindowStands (σ := R.setting src) (R.cells src) placeTy t c d) := by
  have aboves := heads.above along here there
  have initial : u <+: r := (List.prefix_append _ _).trans pre
  have downward : (base.below u).covers (base.below r) = true :=
    ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj base.path).mpr initial⟩
  have strict : base.below u ≠ base.below r := by
    intro eq
    have eq : u = r := List.append_cancel_left (congrArg Place.path eq)
    have le := pre.length_le
    rw [eq] at le
    simp only [RelSetting.slotPath, List.length_append, List.length_singleton] at le
    omega
  have left' : ownedAt a1.store (base.below u) = some c := by rw [owned_below, here, Option.bind_some, left]
  have right' : ownedAt a2.store (base.below u) = some d := by rw [owned_below, there, Option.bind_some, right]
  obtain ⟨p, isP⟩ : ∃ p, p = base.below u := ⟨_, rfl⟩
  rw [← isP] at reached downward strict left' right' hit
  have atY : Reached (R.setting src) a1.store A y el := ⟨y, el, at_.inA, ledFrom_self _ _ _⟩
  have ownC := at_.before
  have ownD := at_.after
  have shapeC := at_.fits
  have shapeD := at_.fits'
  -- The storage is at or below what the argument names.
  have aboveP : y.covers p = true := by
    have comparable : y.covers p = true ∨ p.covers y = true := by
      rcases Bool.or_eq_true_iff.mp hit with up | down
      · exact covers_comparable (ov_covers_trans over up) (ov_covers_below p word)
      · exact covers_comparable over (ov_covers_trans (ov_covers_below p word) down)
    by_cases eq : y = p
    · rw [eq]
      exact ov_covers_refl p
    refine comparable.resolve_right fun below => ?_
    have led := aligned_reached h.laws aligned p t y el reached atY below
    have off := led_beside_word h.laws element hw eq led
    rw [ov_apart_of_covers off over (ov_covers_refl _)] at hit
    cases hit
  obtain ⟨down, eqP, way⟩ := aligned_reached h.laws aligned y el p t atY reached aboveP
  subst eqP
  rw [tagsAt_owned ownC] at way
  have foundC : c₀.at? down = some c := by
    rw [owned_below, ownC, Option.bind_some] at left'
    exact left'
  have foundD : d₀.at? down = some d := by
    rw [owned_below, ownD, Option.bind_some] at right'
    exact right'
  obtain ⟨j, single⟩ : ∃ j, word = [j] := by
    rcases List.mem_append.mp hw with len | words
    · exact ⟨_, places.windows.len t c word (Option.mem_toList.mp len)⟩
    · rcases places.windows.support t c z word words with eq | eq <;> exact ⟨_, eq⟩
  subst single
  obtain ⟨known, address⟩ : placeTy el = some U ∧ RowEdit.addressTy (R.cells src) store
      rt y = some U := by
    rcases at_.typed with eq | isWord | part
    · subst eq
      obtain rfl := Option.some.inj (foundC.symm.trans foundD)
      exact absurd rfl diff
    · subst isWord
      cases down with
      | nil =>
        obtain rfl : c₀ = c := Option.some.inj ((StateProof.Writes.at_nil c₀).symm.trans foundC)
        obtain rfl : d₀ = d := Option.some.inj ((StateProof.Writes.at_nil d₀).symm.trans foundD)
        exact absurd ((word_whole law shapeC j []).trans (word_whole law shapeD j []).symm) diff
      | cons x rest =>
        rw [word_whole law shapeC] at foundC
        cases foundC
    · exact part
  -- The storage's type and its shape at both.
  have getC : store.get? (y.below down) = some (.owned c) := by
    rw [ov_get_path at_.row, foundC]
    rfl
  have getD : last.get? (y.below down) = some (.owned d) := by
    rw [ov_get_path at_.ended, foundD]
    rfl
  have tagsY : tagsIn c₀ = tagsAt store y := (tagsAt_owned (by unfold ownedAt; rw [at_.row])).symm
  obtain ⟨V, knownV, addressV⟩ :=
    led_address places.within law address (FitEdit.fit_of_get at_.row shapeC) way tagsY known address (ov_covers_refl y) ⟨c, getC⟩
  obtain ⟨V₁, _, knownV₁, fitC⟩ := led_fits places.within law way known shapeC foundC
  obtain rfl : V = V₁ := Option.some.inj (knownV.symm.trans knownV₁)
  have wayD : TypeLeads (R.setting src) (tagsIn d₀) el down t := by
    refine leads_congr way fun x pre ne => ?_
    have up : (y.below x).covers (y.below down) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj y.path).mpr pre⟩
    have off : y.below x ≠ base.below r := by
      intro eq
      rw [eq] at up
      exact strict (covers_antisymm downward up)
    have keep := StepHeads.head_tag (heads.along along (ov_covers_trans up downward) (.inr off))
    rw [← tagsAt_owned ownC, ← tagsAt_owned ownD]
    exact keep
  obtain ⟨V₂, _, knownV₂, fitD⟩ := led_fits places.within law wayD known shapeD foundD
  obtain rfl : V = V₂ := Option.some.inj (knownV.symm.trans knownV₂)
  obtain ⟨E, elt⟩ := Option.isSome_iff_exists.mp element
  obtain ⟨_, _, open_, how⟩ := places.within t V none _ E knownV (.slot i E elt)
  have pathEq := (places.windows.physical t V c z i knownV slot).1
  have elemV : ((R.cells src).elem V).isSome = true := by
    rcases how with ⟨x, eq, _⟩ | ⟨_, _, elem⟩
    · rw [pathEq] at eq
      cases eq
    · rw [elem]
      rfl
  have plain := places.windows.plain t V knownV element
  have count : (d.at? [Layout.slots]).map Owned.partCount = (c.at? [Layout.slots]).map Owned.partCount := by
    have inner : u ++ [Layout.slots] <+: r := by
      refine List.IsPrefix.trans ⟨[i], ?_⟩ pre
      rw [pathEq, List.append_assoc]
      rfl
    have proper : u ++ [Layout.slots] ≠ r := by
      have le := pre.length_le
      rw [pathEq] at le
      simp only [List.length_append, List.length_cons, List.length_nil] at le
      intro eq
      have size := congrArg List.length eq
      simp only [List.length_append, List.length_cons, List.length_nil] at size
      omega
    have eq := congrArg (Option.map Prod.snd) (aboves _ inner proper)
    unfold headIn at eq
    rw [rel_at?_append, rel_at?_append, left, right, Option.bind_some, Option.bind_some, Option.map_map,
      Option.map_map] at eq
    exact eq
  -- It starts at the same slot.
  obtain ⟨_, _, _, _, headC, _, _⟩ := window_shape law fitC open_ elemV plain
  obtain ⟨_, _, _, _, headD, _, _⟩ := window_shape law fitD open_ elemV plain
  obtain ⟨zC, atC, _⟩ := word_read headC
  obtain ⟨zD, atD, _⟩ := word_read headD
  have started : c.at? [Layout.head] = d.at? [Layout.head] := by
    have storage : RowEdit.storageAt (R.cells src) store
        rt (y.below down) = some V := by
      unfold RowEdit.storageAt
      obtain ⟨_, elem⟩ := Option.isSome_iff_exists.mp elemV
      rw [addressV, Option.bind_some, open_]
      simp [elem]
    obtain ⟨x, above, among⟩ : ∃ x, (y.below down).covers x = true ∧
        ((x ∈ heldPlaces held ∧ (y.below down).path.length < x.path.length) ∨ x ∈ held.support.places) := by
      rcases along with ⟨x, hx, over⟩ | ⟨base', es, ks, rfl, over⟩
      · exact ⟨x, ov_covers_trans downward over, .inl ⟨hx,
          Nat.lt_of_lt_of_le (covers_lt downward strict) (ov_covers_iff.mp over).2.length_le⟩⟩
      · exact ⟨base'.toPlace, ov_covers_trans downward over, .inr (List.mem_append_left _ List.mem_cons_self)⟩
    have holdsP : store.holds (y.below down) = true := by
      unfold Store.holds
      rw [getC]
      rfl
    obtain ⟨_, _, given, targets, hy⟩ := at_.passed
    have sameHead : RowKept.SameHead (store.get? ((y.below down).below [Layout.head]))
        (last.get? ((y.below down).below [Layout.head])) :=
      protect given targets hy rfl holdsP storage above among
    rw [ov_get_path getC, ov_get_path getD, atC, atD, Option.map_some, Option.map_some] at sameHead
    have eq : zC = zD := by
      cases sameHead
      rfl
    rw [atC, atD, eq]
  have stands := container_stands law places.windows knownV open_ elemV plain fitC fitD slot count started
  refine ⟨fun path mem => ?_, stands⟩
  rcases stands with same | ⟨W, _, _, _, _, _, _, knownW, _, _, before, after, ⟨hc, cc, lc⟩, ⟨hd, cd, ld⟩, _⟩
  · exact same path (List.mem_append_right _ mem)
  rcases places.windows.support t c z path mem with rfl | rfl
  · exact capacity_kept before after hc cc lc hd cd ld count
  · exact started

open DescribeProof.HeldReferences DescribeProof.ReferencesSelect in
/-- **A call to a function with a body keeps the target of a caller's reference
that is still valid.** Steps lead from the aligned places to each storage on the way
(`settled_container`), and each place a written argument names is one (`written`). -/
theorem body_settled_target (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (leaves : R.CallLeaves src atEnd atEnd (SPt.of g.point) q a1 args a2)
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    (kept : R.BodyStore src prior s earlier g (.call entry passed dests resume) store atEnd a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (heads : HeadsKept a1.store a2.store held) {tg : RefTarget} {ty : (R.setting src).Ty}
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) a1.store A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    (settled : WalkPlaced (st.applyAll before) v a1.store A tg held)
    (tables : tg.entriesLength = true → TablesKept a1.store a2.store held)
    (hit : targetAt (R.setting src) (st.applyAll before) v a1.store tg held ty = true) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  obtain ⟨placeTy, places⟩ := h.places
  have sub := List.suffix_cons m prior
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans sub))
  have law : LawfulCells (R.cells src) := CountRows.cells_lawful ((h.runsAt free reach).owned).1
  have present := body_present h know free ex direct row ends leaves actual into state taken admits covers
    returned mem place holds valid1 valid2
  refine heads.target_with_tables h.laws present ?_ tables hit
  intro base a b tp₀ tp path r origin nonempty anchor here there along walk
  have aboves := heads.above along here there
  refine slots_standing h.laws law places.windows aboves (fun old => ?_) ?_
  · have full := heads.holds present (base.below r) along (by rw [owned_below, here, Option.bind_some]; exact old)
    rwa [owned_below, there, Option.bind_some] at full
  intro u t c d z i leads left right element slot pre
  by_cases same : ∀ word ∈ layoutPaths (R.setting src) t c (.slot z), c.at? word = d.at? word
  · exact .inl same
  obtain ⟨word, no⟩ := Classical.not_forall.mp same
  obtain ⟨hw, diff⟩ := Classical.not_imp.mp no
  clear same no
  have reached := settled_container settled origin nonempty anchor here leads element
  -- The write that changed the word, and the argument it went through.
  obtain ⟨_, formed, well, _⟩ := call_continues know h.accepts into state
  have wrote : ∃ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      x.2.overlaps ((base.below u).below word) = true := by
    refine Classical.byContradiction fun none_ => diff ?_
    have eq := held_unwritten (p := (base.below u).below word) returned fun x hx =>
      Bool.eq_false_iff.mpr fun hit => none_ ⟨x, hx, hit⟩
    have eq : ownedAt a2.store ((base.below u).below word) = ownedAt a1.store ((base.below u).below word) := by
      unfold ownedAt
      rw [eq]
    have left' : ownedAt a1.store (base.below u) = some c := by rw [owned_below, here, Option.bind_some, left]
    have right' : ownedAt a2.store (base.below u) = some d := by rw [owned_below, there, Option.bind_some, right]
    rw [owned_below a2.store (base.below u), owned_below a1.store (base.below u),
      left', right', Option.bind_some, Option.bind_some] at eq
    exact eq.symm
  obtain ⟨⟨name, x⟩, hx, hit⟩ := wrote
  change x.overlaps ((base.below u).below word) = true at hit
  obtain ⟨y, el, U, c₀, d₀, over, at_⟩ :=
    argument_place h know free ex direct row ends actual kept into state admits covers places written hx
<<<<<<< HEAD
  refine (argument_layout h places law heads aligned along here there reached left right element slot pre hw diff
    hit over at_ ?_).2
  intro name arg us given targets q' p z' hy inRoot holdsP V storage above among
  have refers : held.targets = some (heldPlaces held) := by
    rcases along with ⟨x, hx, _⟩ | ⟨base, es, ks, rfl, _⟩
    · exact held_targets (h := held) (List.mem_append_left _ hx)
    · rfl
  have atRoot : made.store.root? (.binding act root) = some held :=
    (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) formed
      (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds refers valid1).1
  have still : refValid atEnd.trace (.binding act root) = true := by
    rw [← (h.validity atEnd.trace _).1, ← leaves.1]
    exact valid2
  exact body_word h free ex direct row ends atRoot refers still given targets hy inRoot holdsP storage above among
    (by decide) (by decide)
=======
  have atY : Reached (R.setting src) a1.store A y el := ⟨y, el, at_.inA, ledFrom_self _ _ _⟩
  have ownC := at_.before
  have ownD := at_.after
  have shapeC := at_.fits
  have shapeD := at_.fits'
  -- The storage is at or below what the argument names.
  have aboveP : y.covers p = true := by
    have comparable : y.covers p = true ∨ p.covers y = true := by
      rcases Bool.or_eq_true_iff.mp hit with up | down
      · exact covers_comparable (ov_covers_trans over up) (ov_covers_below p word)
      · exact covers_comparable over (ov_covers_trans (ov_covers_below p word) down)
    by_cases eq : y = p
    · rw [eq]
      exact ov_covers_refl p
    refine comparable.resolve_right fun below => ?_
    have led := aligned_reached h.laws aligned p t y el reached atY below
    have off := led_beside_word h.laws element hw eq led
    rw [ov_apart_of_covers off over (ov_covers_refl _)] at hit
    cases hit
  obtain ⟨down, eqP, way⟩ := aligned_reached h.laws aligned y el p t atY reached aboveP
  subst eqP
  rw [tagsAt_owned ownC] at way
  have foundC : c₀.at? down = some c := by
    rw [owned_below, ownC, Option.bind_some] at left'
    exact left'
  have foundD : d₀.at? down = some d := by
    rw [owned_below, ownD, Option.bind_some] at right'
    exact right'
  obtain ⟨j, single⟩ : ∃ j, word = [j] := by
    rcases List.mem_append.mp hw with len | words
    · exact ⟨_, places.windows.len t c word (Option.mem_toList.mp len)⟩
    · rcases places.windows.support t c z word words with eq | eq <;> exact ⟨_, eq⟩
  subst single
  obtain ⟨known, address⟩ : placeTy el = some U ∧ RowEdit.addressTy (R.cells src) store
      ((w.realized src env start received).run.rootTy strand.frames store) y = some U := by
    rcases at_.typed with eq | isWord | part
    · subst eq
      obtain rfl := Option.some.inj (foundC.symm.trans foundD)
      exact absurd rfl diff
    · subst isWord
      cases down with
      | nil =>
        obtain rfl : c₀ = c := Option.some.inj ((StateProof.Writes.at_nil c₀).symm.trans foundC)
        obtain rfl : d₀ = d := Option.some.inj ((StateProof.Writes.at_nil d₀).symm.trans foundD)
        exact absurd ((word_whole law shapeC j []).trans (word_whole law shapeD j []).symm) diff
      | cons x rest =>
        rw [word_whole law shapeC] at foundC
        cases foundC
    · exact part
  -- The storage's type and its shape at both.
  have getC : store.get? (y.below down) = some (.owned c) := by
    rw [ov_get_path at_.row, foundC]
    rfl
  have getD : atEnd.store.get? (y.below down) = some (.owned d) := by
    rw [ov_get_path at_.ended, foundD]
    rfl
  have tagsY : tagsIn c₀ = tagsAt store y := (tagsAt_owned (by unfold ownedAt; rw [at_.row])).symm
  obtain ⟨V, knownV, addressV⟩ :=
    led_address places.within law address (FitEdit.fit_of_get at_.row shapeC) way tagsY known address (ov_covers_refl y) ⟨c, getC⟩
  obtain ⟨V₁, _, knownV₁, fitC⟩ := led_fits places.within law way known shapeC foundC
  obtain rfl : V = V₁ := Option.some.inj (knownV.symm.trans knownV₁)
  have wayD : TypeLeads (R.setting src) (tagsIn d₀) el down t := by
    refine leads_congr way fun x pre ne => ?_
    have up : (y.below x).covers (y.below down) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj y.path).mpr pre⟩
    have off : y.below x ≠ base.below r := by
      intro eq
      rw [eq] at up
      exact strict (covers_antisymm downward up)
    have keep := StepHeads.head_tag (heads.along along (ov_covers_trans up downward) (.inr off))
    rw [← tagsAt_owned ownC, ← tagsAt_owned ownD]
    exact keep
  obtain ⟨V₂, _, knownV₂, fitD⟩ := led_fits places.within law wayD known shapeD foundD
  obtain rfl : V = V₂ := Option.some.inj (knownV.symm.trans knownV₂)
  obtain ⟨E, elt⟩ := Option.isSome_iff_exists.mp element
  obtain ⟨_, _, open_, how⟩ := places.within t V none _ E knownV (.slot i E elt)
  have pathEq := (places.windows.physical t V c z i knownV slot).1
  have elemV : ((R.cells src).elem V).isSome = true := by
    rcases how with ⟨x, eq, _⟩ | ⟨_, _, elem⟩
    · rw [pathEq] at eq
      cases eq
    · rw [elem]
      rfl
  have plain := places.windows.plain t V knownV element
  have count : (d.at? [Layout.slots]).map Owned.partCount = (c.at? [Layout.slots]).map Owned.partCount := by
    have inner : u ++ [Layout.slots] <+: r := by
      refine List.IsPrefix.trans ⟨[i], ?_⟩ pre
      rw [pathEq, List.append_assoc]
      rfl
    have proper : u ++ [Layout.slots] ≠ r := by
      have le := pre.length_le
      rw [pathEq] at le
      simp only [List.length_append, List.length_cons, List.length_nil] at le
      intro eq
      have size := congrArg List.length eq
      simp only [List.length_append, List.length_cons, List.length_nil] at size
      omega
    have eq := congrArg (Option.map Prod.snd) (aboves _ inner proper)
    unfold headIn at eq
    rw [rel_at?_append, rel_at?_append, left, right, Option.bind_some, Option.bind_some, Option.map_map,
      Option.map_map] at eq
    exact eq
  -- It starts at the same slot.
  obtain ⟨_, _, _, _, headC, _, _⟩ := window_shape law fitC open_ elemV plain
  obtain ⟨_, _, _, _, headD, _, _⟩ := window_shape law fitD open_ elemV plain
  obtain ⟨zC, atC, _⟩ := word_read headC
  obtain ⟨zD, atD, _⟩ := word_read headD
  have started : c.at? [Layout.head] = d.at? [Layout.head] := by
    have refers : held.targets = some (heldPlaces held) := by
      rcases along with ⟨x, hx, _⟩ | ⟨base, es, ks, rfl, _⟩
      · exact held_targets (h := held) (List.mem_append_left _ hx)
      · rfl
    have atRoot : made.store.root? (.binding act root) = some held :=
      (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) formed
        (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds refers valid1).1
    have still : refValid atEnd.trace (.binding act root) = true := by
      rw [← (h.validity atEnd.trace _).1, ← leaves.1]
      exact valid2
    have storage : RowEdit.storageAt (w.realized src env start received).tc store
        ((w.realized src env start received).run.rootTy strand.frames store) (y.below down) = some V := by
      change RowEdit.storageAt (R.cells src) _ _ _ = _
      unfold RowEdit.storageAt
      obtain ⟨_, elem⟩ := Option.isSome_iff_exists.mp elemV
      rw [addressV, Option.bind_some, open_]
      simp [elem]
    obtain ⟨x, above, among⟩ : ∃ x, (y.below down).covers x = true ∧
        ((x ∈ heldPlaces held ∧ (y.below down).path.length < x.path.length) ∨ x ∈ held.support.places) := by
      rcases along with ⟨x, hx, over⟩ | ⟨base', es, ks, rfl, over⟩
      · exact ⟨x, ov_covers_trans downward over, .inl ⟨hx,
          Nat.lt_of_lt_of_le (covers_lt downward strict) (ov_covers_iff.mp over).2.length_le⟩⟩
      · exact ⟨base'.toPlace, ov_covers_trans downward over, .inr (List.mem_append_left _ List.mem_cons_self)⟩
    have holdsP : store.holds (y.below down) = true := by
      unfold Store.holds
      rw [getC]
      rfl
    obtain ⟨_, _, given, targets, hy⟩ := at_.passed
    have sameHead : RowKept.SameHead (store.get? ((y.below down).below [Layout.head]))
        (atEnd.store.get? ((y.below down).below [Layout.head])) :=
      body_word (p := y.below down) h free ex direct row ends atRoot refers still given targets hy rfl holdsP storage above among
        (by decide) (by decide)
    rw [ov_get_path getC, ov_get_path getD, atC, atD, Option.map_some, Option.map_some] at sameHead
    have eq : zC = zD := by
      cases sameHead
      rfl
    rw [atC, atD, eq]
  exact container_stands law places.windows knownV open_ elemV plain fitC fitD slot count started
>>>>>>> de7dcff8b2

end Kernel.WaysKept
