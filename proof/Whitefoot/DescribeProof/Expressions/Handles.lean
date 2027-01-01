module

public import Whitefoot.DescribeProof.Expressions.GuardSite
public import Whitefoot.DescribeProof.Expressions.Taken
public import Whitefoot.DescribeProof.Expressions.HolderTrace

/-!
# Finding a handle again while waiting (#2182)

The strand no longer executes the row which began the statement. The
reads of a handle are still ordinary row reads, with their events, but
the validity of each reference must come from the waiting frame.
-/

@[expose] public section


namespace Kernel.DescribeProof

open PlaceReads GuardReads in
/-- Resolving any named handle at the waiting node cannot read a
reference whose binding has ended. This uses the entry state of the
node, before the guard's additional bindings. -/
theorem waiting_resolution {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} (reach : R.Reached m)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (live : m.ended = none) (calm : R.Calm m) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o h seen next) (hf : st.frames = f :: callers) :
    ∃ fn j b node a x p guard, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      b.nodes[j]? = some node ∧ R.stateAt fn j = some a ∧ node.evs = [.atomicBegin x p guard] ∧
      ∀ handle ∈ guard.named x p, ∀ kw sa, sa ∈ resolveAccesses kw (ctxAt R.tc (R.pr fn) b j) a handle.2 →
      ∀ acc dests, accessMatches R.tc (R.val m f) m.store m.store f.act dests acc sa = true →
      accessHeld (ctxAt R.tc (R.pr fn) b j) (R.val m f) m.store m.store (R.rootTy st.frames m.store)
        f.act [] acc sa = true →
      ∀ y v, acc.place = Place.binding f.act y → m.store.get? acc.place = some v →
        v.targets = none ∨ Kernel.refValid m.trace (.binding f.act y) = true := by
  obtain ⟨fn, j, b, node, a, _, x, target, guard, _, point, body, atNode, state, only, agree, shared⟩ :=
    GuardReads.waiting_frame reach (allAgree_of_agreeing returnAgrees R m reach) live hs hp hm hf
  refine ⟨fn, j, b, node, a, x, target, guard, point, body, atNode, state, only, ?_⟩
  rintro ⟨binder, p⟩ handle
  intro kw sa resolving acc dests matched held y v at_ get
  cases targets : v.targets with
  | none => exact .inl rfl
  | some ts =>
    right
    have input := Realized.ins_of_stateAt body state
    have clean : (guard.named x target).filterMap (fun z => accessRejection (ctxAt R.tc (R.pr fn) b j) a z.2) ++
        guard.guard.filterMap (accessRejection (ctxAt R.tc (R.pr fn) b j) (a.bindStates (guard.named x target))) = [] :=
      event_not_rejected reach.1.1
        (show nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) by
          simp [nodeAt?, body, input, atNode, ctxAt]) [] (.atomicBegin x target guard) [] only
    have ok : accessRejection (ctxAt R.tc (R.pr fn) b j) a p = none :=
      List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).1 (binder, p) handle
    have checked := RowOwners.evs_check _ named body atNode input (pre := []) (post := []) only
    have member : p ∈ (Ev.atomicBegin x target guard).places :=
      List.mem_map.mpr ⟨(binder, p), handle, rfl⟩
    let c := ctxAt R.tc (R.pr fn) b j
    have facts : ∀ q ∈ p :: p.innerPlaces b,
        ((∃ z, q.root = .binding z) ∨ ∃ z, q.root = .constant z) ∧
        accessRejection c a q = none ∧ keysTyped R.tc b q = true ∧
        ∀ e ∈ q.steps, ∀ i ∈ e.syms, ∀ z, b.syms.find? (·.1 == i) = some z → a.readable z.2 = true := by
      intro q hq
      simp only [Bool.and_eq_true, List.all_eq_true] at checked
      obtain ⟨⟨⟨⟨nested, roots⟩, captured⟩, _⟩, _⟩ := checked
      rcases List.mem_cons.mp hq with eq | inner
      · subst q
        refine ⟨?_, ok, keysTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? atNode)
          (show Ev.atomicBegin x target guard ∈ node.evs by rw [only]; exact List.mem_singleton_self _)
          (List.mem_append_left _ member), ?_⟩
        · have root := roots p (List.mem_append_left _ member)
          split at root
          · rename_i z hz
            exact .inl ⟨z, hz⟩
          · rename_i z hz
            exact .inr ⟨z, hz⟩
          · cases root
        · intro e he i hi z hz
          have alive := captured i (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨p, List.mem_append_left _ member, List.mem_flatMap.mpr ⟨e, he, hi⟩⟩))
          rw [hz] at alive
          exact alive
      · obtain ⟨root, valid, _, keys, syms⟩ := OffsetReads.facts (OffsetReads.inner nested member q inner)
        exact ⟨root, valid, keys, syms⟩
    obtain ⟨q, hq, src⟩ := OffsetReads.source (s := sa) (c := c) (a := a) (kw := kw) (p := p)
      (List.mem_append_left _ resolving)
    obtain ⟨rooted, ok, keys, syms⟩ := facts q hq
    have roots : RootsExist m.store := (reach.2.2.1.placed).2.1
    -- each live binding fits the type it declares
    have typed : ∀ y t, R.rootTy st.frames m.store (.binding f.act y) = some t → b.decl? y = some (t, .own) := by
      intro y t ty
      rw [hf] at ty
      exact decl_of_type point body ty
    have fits : liveFit R.tc m.store b f.act [] a = true := by
      unfold frameAgrees fitsIn at agree
      simp only [Bool.and_eq_true] at agree
      exact agree.1.1.1.1
    obtain ⟨_, formed⟩ := StepShares.out_of reach body atNode state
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
    rcases List.mem_append.mp src with resolving | itself
    rotate_left
    · rw [valueRead_mem itself] at held
      have ready := FirstEvent.access ok
      have ground : Ground c m.store (R.rootTy st.frames m.store) f.act (boundSoFar f.act []) [] acc.place q := {
        own := fun z t _ ty => by
          show b.isOwn z = true
          simp [Body.isOwn, typed z t ty]
        root := fun z own => root_good rfl fun u ty =>
          ⟨(there z (ready.2 z own)).1, live_fit fits (ready.2 z own) (typed z u ty)⟩
        constant := fun z _ => root_good rfl fun u ty =>
          ⟨rfl, constantsHeld_fit (reach.2.2.1.constantsHeld reach.2.2.2.1) ty⟩
        held := fun z through => by
          obtain ⟨r, found, valid⟩ := ready.1 z through
          obtain ⟨v, _, root, _⟩ := holder_good agree shared (List.mem_of_find?_eq_some found) valid
          rw [show r.name = z by simpa using List.find?_some found] at root
          have full : m.store.holds (Place.binding f.act z) = true := by
            simp [Store.holds, Store.get?, Place.binding, root]
          exact ⟨binding_exists roots full, full⟩
        selected := fun z through sel hz d hd _ _ => by
          obtain ⟨r, found, valid⟩ := ready.1 z through
          obtain ⟨v, _, root, selects, _, good, _⟩ := holder_good agree shared (List.mem_of_find?_eq_some found) valid
          rw [show r.name = z by simpa using List.find?_some found] at root
          have hz : (m.store.root? (.binding f.act z)).bind Held.sel? = some sel := hz
          rw [root, Option.bind_some, selects] at hz
          obtain rfl := Option.some.inj hz
          exact .inl (good d hd).2.2
        syms := fun e he i hi z hz => readable z.2 (syms e he i hi z hz) }
      have law : LawfulCells R.tc := reach.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨w, owned⟩ := (place_itself (acc := acc) law ground roots (by simp)
        (FirstAccess.no_part ok) rooted held).2.1
      rw [owned] at get
      cases get
      cases targets
    have keyed : ∀ i, .key i ∈ q.steps → ∀ z, b.keyVar? i = some z → KeyTyped c z := by
      intro i hi z var
      unfold keysTyped at keys
      have key := List.all_eq_true.mp keys _ hi
      simp only [var, Option.bind_some] at key
      split at key
      · rename_i t decl
        exact ⟨t, decl, key⟩
      · cases key
    have law : LawfulCells R.tc := reach.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have existing : RootsExist m.store := (reach.2.2.1.placed).2.1
    obtain ⟨_, formed⟩ := StepShares.out_of reach body atNode state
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
      exact ⟨binding_exists existing full, full⟩
    -- so does each valid reference variable, which a map's key may be read through
    have readable : ∀ y, a.readable y = true → m.store.placeExists (Place.binding f.act y) = true ∧
        m.store.holds (Place.binding f.act y) = true := by
      intro y hy
      rcases Bool.or_eq_true_iff.mp hy with alive | valid
      · exact there y (List.contains_iff_mem.mp alive)
      · obtain ⟨z, found, ok⟩ := any_witness valid
        obtain ⟨v, _, root, _⟩ := holder_good (fun _ => rfl) agree shared (List.mem_of_find?_eq_some found)
          (Option.isNone_iff_eq_none.mp ok)
        have name : z.name = y := by simpa using List.find?_some found
        rw [name] at root
        have full : m.store.holds (Place.binding f.act y) = true := by
          simp [Store.holds, Store.get?, Place.binding, root]
        exact ⟨binding_exists existing full, full⟩
    have ready := FirstEvent.access ok
    have steps := stepsTyped_of_callsTyped reach.1.2.2.2.1 body (List.mem_of_getElem? atNode)
      (show Ev.atomicBegin x target guard ∈ node.evs by rw [only]; exact List.mem_singleton_self _)
      (show p ∈ (Ev.atomicBegin x target guard).places from List.mem_map.mpr ⟨(binder, p), handle, rfl⟩)
    have parts : namesPart p = false := by
      cases hpart : namesPart p with
      | false => rfl
      | true => simp [accessRejection, placeRejection, hpart] at ok
    have selected : ∀ z, holderOf (ctxAt R.tc (R.pr fn) b j) p = some z → ∀ sel,
        heldSel m.store f.act (boundSoFar f.act []) z = some sel → ∀ d ∈ sel.places,
          m.store.placeExists d = true ∧ m.store.holds d = true ∧ Sound R.tc m.store (R.rootTy st.frames m.store) [] d := by
      intro z through sel selects
      obtain ⟨holder, found, valid⟩ := ready.1 z through
      have name : holder.name = z := by simpa using List.find?_some found
      obtain ⟨_, _, root, eq, _, good, _⟩ := holder_good (fun _ => rfl) agree shared
        (List.mem_of_find?_eq_some found) valid
      rw [name] at root
      change (m.store.root? (.binding f.act z)).bind Held.sel? = some sel at selects
      rw [root, Option.bind_some, eq] at selects
      obtain rfl := Option.some.inj selects
      exact good
    have ground : Ground (ctxAt R.tc (R.pr fn) b j) m.store (R.rootTy st.frames m.store) f.act
        (boundSoFar f.act []) [] acc.place p := {
      own := fun z t _ ty => by
        show b.isOwn z = true
        simp [Body.isOwn, typed z t ty]
      root := fun z own => root_good rfl fun u ty =>
        ⟨(there z (ready.2 z own)).1, live_fit fits (ready.2 z own) (typed z u ty)⟩
      constant := fun z _ => root_good rfl fun u ty =>
        ⟨rfl, constantsHeld_fit (reach.2.2.1.constantsHeld reach.2.2.2.1) ty⟩
      held := fun z through => by
        obtain ⟨holder, found, valid⟩ := ready.1 z through
        exact readable z (by simp [AState.readable, found, valid])
      selected := fun z through sel eq d hd _ _ => .inl (selected z through sel eq d hd).2.2
      syms := fun e he i hi z found => by
        have alive := captured i (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨p, member, List.mem_flatMap.mpr ⟨e, he, hi⟩⟩))
        have found : b.syms.find? (·.1 == i) = some z := found
        rw [found] at alive
        exact readable z.2 alive
      frozen := fun z through sel eq d hd _ =>
        ⟨(selected z through sel eq d hd).1, (selected z through sel eq d hd).2.1⟩
      contents := reach.known.frozen.1 calm s st hs }
    have names := reference_named (acc := acc) at_ (by rw [← at_, get]; simp) (fun u owned => by
      rw [← at_, get] at owned
      cases owned
      cases targets) rooted keyed resolving matched held law existing parts (no_deref steps)
        (gone := []) (by simp) (fun _ => ground)
    have valid : FirstEvent.Valid a.holders y := by
      rcases names with through | ⟨e, he, _, i, hi, z, found⟩
      · exact named_valid ok through
      have alive := syms e he i hi (z, y) found
      rcases Bool.or_eq_true_iff.mp alive with alive | valid
      · have mem := List.contains_iff_mem.mp alive
        obtain ⟨_, decl⟩ := own_decl (owned y mem)
        have fit := live_fit fits mem decl
        unfold holdsFitExcept at fit
        rw [← at_, get] at fit
        cases v with
        | owned v => cases targets
        | ref => simp [exemptUnder] at fit
        | range => simp [exemptUnder] at fit
      · obtain ⟨z, found, ok⟩ := any_witness valid
        exact ⟨z, found, Option.isNone_iff_eq_none.mp ok⟩
    exact holder_trace agree valid

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}

/-- Only a successful read of a whole reference binding requires trace
validity. Resolution ends before the access to the handle itself. -/
def HandleReads (m : Machine SourcePt) (act : ActId) (t : Store) : Row SourcePt → Prop
  | .read p k => ∀ h, t.get? p = some h →
      (∀ y, p = Place.binding act y → h.targets = none ∨ Kernel.refValid m.trace (.binding act y) = true) ∧
      HandleReads m act t (k h)
  | .outside _ | .finish _ => True
  | _ => False

structure HandleAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (row : Row SourcePt) (acc : List RowEvent) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) : Prop where
  reads : HandleReads m f.readAct a.store row
  events : ∀ e ∈ acc, e.IsRead
  valid : ValidWith m s f.readAct acc st a

def handleWalking (plain : strand.reach.redirect = []) :
    Walking (R.setting src) SourcePt f.readAct True where
  Ends := fun t W e => Walks strand.reach t W e
  Stands := HandleAt R src m s f
  Left := ValidOn m s f.readAct
  Edge := EdgeOf R src m prior s f
  where_ := fun p => p
  here := fun t x k acc => by rw [List.append_nil]
  outside := fun _ _ _ _ => rfl
  bind := Walks.bind
  bind_stops := fun walk => Walks.bind_stops walk
  stands_kept := fun row roots => ⟨row.reads, row.events, validWith_kept row.valid roots⟩
  left_kept := fun row roots => validOn_reads (fun _ mem => by cases mem) row.valid roots rfl
  left_after := validOn_after
  edge_after := EdgeOf.after
  edge_first := EdgeOf.first
  stays := fun _ => rfl
  consume := by
    intro p k acc st a row
    exact False.elim row.reads
  read := by
    intro p k acc st a row
    rcases walks_read (P := SourcePt) strand.reach a.store p with ⟨x, here, exists_, walk⟩ | ⟨why, owner, walk⟩
    · rw [plain] at here exists_ walk
      have here : a.store.get? p = some x := here
      obtain ⟨valid, next⟩ := row.reads x here
      have reads : ∀ e ∈ [RowEvent.access { kind := .read, place := p } none], e.IsRead := by
        intro e mem
        rw [List.mem_singleton] at mem
        subst mem
        rfl
      refine .inr ⟨_, x, x, here, exists_, walk, .refl x, ⟨next, ?_, (validWith_reads reads).mpr row.valid⟩,
        fun _ roots => validOn_reads reads row.valid roots rfl, ?_⟩
      · intro e mem
        exact (List.mem_append.mp mem).elim (row.events e) (reads e)
      intro root below at_ inside place
      have at_ : p = ⟨.binding f.readAct root, below⟩ := at_
      subst p
      unfold holderValid
      rw [place, Option.all_some]
      cases below with
      | nil =>
        have get : a.store.get? (Place.binding f.readAct root) = some x := here
        rw [get, Option.all_some, Bool.or_eq_true]
        rcases valid root rfl with none_ | now
        · exact .inl (by rw [none_]; rfl)
        · have initial : ValidWith m s f.readAct [] st a :=
            (validWith_reads (acc := []) row.events).mp (by simpa using row.valid)
          exact .inr (valid_of_trace initial inside now)
      | cons i rest =>
        cases get : a.store.get? (Place.binding f.readAct root) with
        | none => rfl
        | some held =>
          have get : a.store.root? (.binding f.readAct root) = some held := get
          cases held with
          | owned v => rfl
          | _ => simp [Store.get?, get] at here
    · exact .inl ⟨why, by rw [owner]; simp, walk⟩

private theorem target_place {tree p : Tree} {x : String} (member : (x, p) ∈ atomicTargets tree) :
    p.prod = "place" := by
  unfold atomicTargets at member
  dsimp only at member
  obtain ⟨i, _, e⟩ := List.mem_filterMap.mp member
  try dsimp only at e
  split at e
  · split at e
    · rename_i eq
      cases e
      exact eq_of_beq (Bool.and_eq_true_iff.mp eq).2
    · cases e
  · cases e

/-- The reference reads required from the waiting frame, independently
of the valuation, targets and acts of the symbolic walk. -/
def HandlesRead (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  m.ended = none →
    ∀ s f strand callers o header seen next, m.strand? s = some strand → strand.pending = [] →
    strand.mode = .atomic o header seen next → strand.frames = f :: callers →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ x p, (x, p) ∈ atomicTargets tree → Walked fn q w p →
    ∀ name acts at_, placeActs rd name fuel p = some (acts, at_) →
    ∀ later st a held, InRow R src m prior s f [] (acts ++ later) st a held →
    HandleReads m f.readAct a.store (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p
      fun _ => .outside "end of handle resolution")

theorem handles_of_reads (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic)
    (checked : EveryDescribed HandlesRead) : EveryDescribed HandlesTake := by
  intro R w permits src env start received h free m prior so live s f strand callers o header seen next found idle mode
    frames fn fn_ tree rd fuel q written reads x p member walked name acts at_ gives later st a held row fin walk
  have good := (h.runsAt free (newest_reached so.execution)).source
  have plain := Hold.reach_redirect_nil strand (exitStackOrigins _ _ _ _ _ _ _ good live found).1
  let K := handleWalking (R := R) (src := src) (m := m) (s := s) (f := f) (prior := prior) plain
  have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
    K fn_ reads (.inr ⟨live, strand, callers, o, header, seen, next, found, idle, mode, frames⟩)
    (fun edge => edge) (fun stands => ⟨_, HandleAt.valid stands⟩) (fun no => (no trivial).elim)
  have safe := checked R w permits src env start received h free m prior so live s f strand callers o header seen next
    found idle mode frames fn fn_ tree rd fuel q written reads x p member walked name acts at_ gives later st a held row
  have origin : RowOrigin R src f fn rd q written p := by
    obtain ⟨fn', pi, _, _, eq, info, kind, _⟩ :=
      waiting_site (h.runsAt free (newest_reached so.execution)).toLandsAt found mode frames
    rw [fn_] at eq
    cases eq
    obtain ⟨stmt, here, same⟩ := Option.map_eq_some_iff.mp info
    have atomic : stmt.stmt.prod = "atomic_stmt" := by subst pi; exact kind
    have noMoves : heldMoves (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase = [] := by
      have ended : endedOwners (scopeAt fn f.point.pos) stmt.stmt = [] := by simp [endedOwners, rowExprs, atomic] <;> rfl
      have stage : listStage? (R.params src) (R.source src) fn.name stmt.stmt (SPt.of f.point).phase = none := by
        rw [listStage?, atomic] <;> rfl
      simp only [heldMoves, here, stage, partMove?, ended, Option.toList_none]
    unfold rowReads at reads
    rw [here] at reads
    dsimp only at reads
    rcases List.mem_cons.mp reads with ordinary | other
    · cases ordinary
      exact .plain
    · simp only [noMoves, List.map_nil, List.append] at other
      split at other
      · cases List.mem_singleton.mp other
        exact .plain
      · cases other
  have result := (operands_taken places forms entries selections given fuel).1.places fuel (Nat.le_refl _) p (target_place member)
    walked origin fuel name acts at_ gives later st a held [] (fun _ => .outside "end of handle resolution")
    ⟨row.1, row.2.2⟩ (given.namesPlaced row) ⟨safe, (fun _ mem => by cases mem), row.2.1⟩
  obtain ⟨actual, ran, taken⟩ := result.taken
  rw [Walks.unique walk ran]
  cases actual with
  | stops why => exact taken
  | gives t es place =>
    obtain ⟨b, out, steps, same, left, says⟩ := taken
    exact ⟨b, out, steps, same, left, fun v hv cover => (says v hv cover).1⟩

end Kernel.DescribeProof
