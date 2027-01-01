module

public import Whitefoot.CellTypes
public import Whitefoot.OwnProofs.EventStores
public import Whitefoot.OwnProofs.GuardReads
public import Whitefoot.OwnProofs.StaticAccesses

/-!
# Each read of one event gives a value of its place's kind (part L4)

`eventReadsTyped` proves `EventReadsTyped`. A decision word has no path or kind.
For each other read or consumption the judgment names a place it judges and what the event has done
before (`judged_place`). What the store still holds then of the store before
the event (`Bridge`) gives the value (`read_kind`).

A guard is judged after all its statement's bindings are in scope. Each names
an object whose state fits the type the binding declares. Other valid references
hold what the frame has them hold (`guard_holds`). A read in a frozen value
has its type from the handles the read reference records (`FrozenFits`).

`handle_read` says of the read of the handle an atomic statement begins on
that it gives a handle, whether or not the statement then waits.
-/

@[expose] public section


namespace Kernel
namespace EventReads

open EventCut PlaceReads FirstAccess

section Frame
variable {P T : Type} [DecidableEq T] {d : RowSite P T}

/-- As a row starts, each place a reached reference parameter was passed holds
a value of the type it is of there. -/
theorem entry_fits (h : d.Entered) : ∀ l ∈ rowHoles d.entry d.b d.f.act [], ∃ t, holdsFitExcept d.tc d.entry t l [] = true ∧
    placeTyped d.tc d.entry (d.types d.entry) t l = true := by
  intro l mem
  have agree := h.agrees
  unfold frameAgrees fitsIn refsTyped at agree
  simp only [Bool.and_eq_true] at agree
  obtain ⟨⟨⟨⟨_, targets⟩, _⟩, ⟨_, entries, _⟩, _⟩, _⟩ := agree
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at mem
  obtain ⟨⟨x, u, mode⟩, param, target⟩ := mem
  dsimp only at target
  split at target
  · rename_i reached
    obtain ⟨isRef, row⟩ := Bool.and_eq_true_iff.mp reached
    obtain rfl : mode = .ref := by simpa using isRef
    cases saved : d.entry.root? (.binding d.f.act (entryName x)) with
    | none => simp [heldTargets, saved] at target
    | some v =>
      have inside : l ∈ v.targets.getD [] := by simpa [heldTargets, saved] using target
      have fit := List.all_eq_true.mp targets _ param
      simp only [row, Bool.not_true, Bool.or_false] at fit
      have fit : selFitsExcept d.tc d.entry [] u (rootSel d.entry d.f.act (.refParam x)) = true := by
        simpa using fit
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp param
      have typed := List.all_eq_true.mp entries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
      simp only [at_, row, Bool.not_true, Bool.false_or] at typed
      have typed := (Bool.or_eq_true_iff.mp typed).imp id fun word => (Bool.and_eq_true_iff.mp word).2
      have same : rootSel d.entry d.f.act (.refParam x) = v.sel? := by
        cases v with
        | owned _ => simp [rootSel, saved, Held.sel?]
        | ref _ _ => simp [rootSel, saved, Held.sel?]
        | range _ _ _ => simp [rootSel, saved, Held.sel?]
      rw [same] at fit
      obtain ⟨U, placed, held⟩ := EntryOccupancy.target_fit saved typed fit inside
      exact ⟨U, held, placed⟩
  · cases target

/-- The node of a frame's row, and the state on entry to it. -/
theorem node_parts (h : d.Entered) : d.b.nodes[d.j]? = some d.node ∧
    (analyzeBody d.tc (d.pr d.fn) d.b).pass.ins[d.j]? = some (some d.input) := by
  obtain ⟨b, body, ins, node, _⟩ := nodeAt?_some h.atNode
  obtain rfl := Option.some.inj (body.symm.trans h.body)
  exact ⟨node, ins⟩

/-- What the judgment says of an event of the row. -/
theorem event_judged (h : d.Entered) {pre post : List (Ev T)} {e : Ev T}
    (split : d.node.evs = pre ++ e :: post) : EventJudged d.context (d.after pre) e := by
  obtain ⟨node, ins⟩ := node_parts h
  exact EventJudged.of_node h.bodies.accepted h.bodies.formed h.bodies.argsApart h.bodies.calls h.bodies.names
    h.bodies.places h.body node ins split

/-- Before a read or consumption outside a decision word, the place it is of is judged,
and the store holds what `Bridge` says of the store before the event. -/
theorem event_stands (h : d.Entered) (Ju : d.Judged) {pre post : List (Ev T)} {e : Ev T}
    (ordinary : e.preparedName = none)
    {left right : List (SAccess T)} {sa : SAccess T} {r : StrandReach} {row row' : Row P} {s u : Store} {trace : History}
    {prior acc : List RowEvent} (split : d.node.evs = pre ++ e :: post) (F : BoundaryFacts d pre s trace prior)
    (made : evAccesses (keyWidths d.val) d.context (d.after pre) pre.length e = left ++ sa :: right)
    (nw : sa.kind ≠ .write) (plain : sa.isWord = false) (M : EventMoves d r row s prior left row' u acc) :
    EventCut.Holds d (d.after pre) s prior ∧ Joins.Good (RowBinding.StateRoot d.b) (d.after pre) ∧
      (∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) ∧
      ∃ b gone p, EventCut.Judges d.context (d.after pre) b gone p ∧ Bridge d gone p s u prior acc (sa.place ≠ none) ∧
        DirectNames (keyWidths d.val) d.context (d.after pre) p sa := by
  have J := event_judged h split
  have under := fun {x : SAccess T} (mem : x ∈ left ++ sa :: right) => site_under h split (sa := x) (made ▸ mem)
  have H := EventCut.BoundaryFacts.holds F J.inv.own
  obtain ⟨b, gone, p, U, since, names⟩ := judged_place J ordinary made nw plain
  refine ⟨H, J.good, under (by simp), b, gone, p, U, ?_, names⟩
  cases since with
  | took struck => exact bridge_took H U.operands M struck
  | emptied q A B eq quiet before struck apart captured =>
    subst eq
    exact bridge_emptied h F Ju J.inv.own J.good U M quiet before struck
      (under (x := ⟨.consume, resolve (d.after pre) q, true, some q, none⟩) (by simp)) (fun named => apart ⟨rfl, named⟩) captured

/-- The first part of `EventReadsTyped`. -/
theorem event_read (h : d.Entered) (Ju : d.Judged) {pre post : List (Ev T)} {e : Ev T}
    {left right : List (SAccess T)} {sa : SAccess T} {r : StrandReach} {row row' : Row P} {s u : Store} {trace : History}
    {prior acc : List RowEvent} {a : Access} {v : Held} (split : d.node.evs = pre ++ e :: post)
    (F : BoundaryFacts d pre s trace prior)
    (made : evAccesses (keyWidths d.val) d.context (d.after pre) pre.length e = left ++ sa :: right)
    (nw : sa.kind ≠ .write) (M : EventMoves d r row s prior left row' u acc) (makes : Makes d u acc a sa)
    (contents : FrozenFits d.tc (d.types u) u) (get : u.get? a.place = some v) : Kind.admitsAt d.tc (accessKind d.context d.runs sa) v := by
  by_cases ordinary : e.preparedName = none
  case neg =>
    obtain ⟨x, rfl⟩ : ∃ x, e = .prepareRef x := by
      cases e <;> simp [Ev.preparedName] at ordinary ⊢
    have nil : left = [] := by
      have lengths := congrArg List.length made
      simp [evAccesses] at lengths
      exact List.length_eq_zero_iff.mp (by omega)
    obtain ⟨_, rfl, _⟩ := moves_nil M nil
    subst left
    simp only [evAccesses, List.nil_append, List.cons.injEq] at made
    obtain ⟨rfl, _⟩ := made
    have held := makes.2.2
    simp only [accessHeld, Option.all_some, Bool.and_eq_true, beq_iff_eq] at held
    obtain ⟨⟨decl, place⟩, selected⟩ := held
    rw [place] at get
    change u.root? (.binding d.f.act x) = some v at get
    rw [get] at selected
    obtain ⟨sel, eq⟩ := Option.isSome_iff_exists.mp (show v.sel?.isSome = true from selected)
    obtain ⟨t, ty⟩ := RowOperands.isRef_decl decl
    change Kind.admitsAt d.tc (bindingKind d.context.body d.runs x) v
    cases kind : bindingKind d.context.body d.runs x with
    | none => trivial
    | some κ =>
      refine F.refs x κ v sel kind ?_ get eq
      unfold bindingKind at kind
      rw [ty] at kind
      cases run : d.runs x <;> simp [run] at kind <;> subst κ <;> simp
  by_cases word : sa.isWord = true
  · have mem : sa ∈ evAccesses (keyWidths d.val) d.context (d.after pre) pre.length e := by
      rw [made]
      simp
    obtain ⟨_, _, _, rfl⟩ := word_event mem word
    exact True.intro
  obtain ⟨H, good, under, _, _, _, U, B, names⟩ :=
    event_stands h Ju ordinary split F made nw (Bool.eq_false_iff.mpr word) M
  exact read_kind h H U good B names under makes (fun _ => contents) get

/-! ## The guard of an atomic statement -/

variable {x : String} {p : RPlace T} {guard : AtomicHead T} {holding : List ObjId}

/-- Each binding of the statement names a held object whose state fits the
binding's declared type, including when several bindings name one object. -/
theorem guard_holds (h : d.Entered) (own : ∀ y ∈ (d.input.bindStates (guard.named x p)).live, d.b.isOwn y = true)
    (bound : ∀ y ∈ (Ev.atomicBegin x p guard).begun, d.NamesState holding y)
    (refs : RefsKinded d.tc d.b d.runs d.entry d.f.act) :
    EventCut.Holds d (d.input.bindStates (guard.named x p)) d.entry [] := by
  have agree := h.agrees
  obtain ⟨G, shared⟩ := h.shared
  have parts := agree
  unfold frameAgrees fitsIn at parts
  simp only [Bool.and_eq_true] at parts
  -- A valid variable was just bound or was already valid in the frame.
  have cases_ : ∀ r, FirstEvent.Valid (d.input.bindStates (guard.named x p)).holders r →
      d.NamesState holding r ∨ ∃ z ∈ d.input.holders, z.invalid = none ∧ z.name = r := by
    rintro r ⟨z, found, valid⟩
    have name : z.name = r := by simpa using List.find?_some found
    rcases AState.mem_bindStates.mp (List.mem_of_find?_eq_some found) with ⟨old, _⟩ | ⟨w, hw, rfl⟩
    · exact .inr ⟨z, old, valid, name⟩
    · exact .inl (bound r (List.mem_map.mpr ⟨w, hw, name⟩))
  exact {
    constants := h.constants
    live := by
      unfold liveFit
      rw [AState.bindStates_live]
      exact parts.1.1.1.1
    own := own
    entries := entry_fits h
    params := fun _ => rfl
    formed := parts.1.2.2
    newest := fun _ _ _ _ => .inl rfl
    refs := refs
    valid := fun r valid => by
      rcases cases_ r valid with ⟨_, _, t, saved, decl, _⟩ | ⟨z, mem, ok, rfl⟩
      · exact ⟨t, _, _, saved, decl, rfl⟩
      · obtain ⟨v, t', sel, root, decl', selects, _⟩ := GuardReads.holder_placed agree shared mem ok
        exact ⟨t', v, sel, root, decl', selects⟩
    state := fun y _ o' ks _ r held z valid stored sel q hq root => by
      rcases cases_ r valid with ⟨_, _, t, saved, _, stateTy, fit⟩ | ⟨g, mem, ok, rfl⟩
      · obtain rfl := Option.some.inj (stored.symm.trans saved)
        obtain rfl := Option.some.inj sel
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨_, t, .inl (at_root stateTy), fit, ov_covers_refl _⟩
      · obtain ⟨v, t', sel', stored', _, selects, placed⟩ := GuardReads.holder_placed agree shared mem ok
        obtain rfl := Option.some.inj (stored'.symm.trans stored)
        obtain rfl := Option.some.inj (selects.symm.trans sel)
        rcases placed with frozen | ⟨_, w, each⟩
        · have inside := frozen q hq
          rw [root] at inside
          cases inside
        obtain ⟨_, at_, held⟩ := each q hq
        exact ⟨q, w, at_, held, ov_covers_refl q⟩ }

/-- What the judgment says of a place a guard reads. -/
theorem guard_judged (h : d.Entered) (only : d.node.evs = [.atomicBegin x p guard]) {base q : RPlace T}
    (hb : base ∈ guard.guard) (inside : q ∈ base :: base.innerPlaces d.b) :
    Joins.Good (RowBinding.StateRoot d.b) (d.input.bindStates (guard.named x p)) ∧
      EventCut.Judges d.context (d.input.bindStates (guard.named x p)) (d.input.bindStates (guard.named x p)) [] q := by
  obtain ⟨node, ins⟩ := node_parts h
  have here : Ev.atomicBegin x p guard ∈ d.node.evs := by rw [only]; exact List.mem_singleton_self _
  obtain ⟨start, okEv⟩ := RowOwners.state_facts h.bodies.accepted h.bodies.formed h.bodies.calls h.bodies.names h.body node ins
  have inv : RowOwners.RInv d.context (d.input.bindStates (guard.named x p)) :=
    start.events (prog := d.prog) (fn := d.fn) (evs := [.atomicBegin x p guard]) fun e he => by
      rw [List.mem_singleton.mp he]
      exact okEv _ here
  have good : Joins.Good (RowBinding.StateRoot d.b) (d.input.bindStates (guard.named x p)) :=
    RowBinding.good_after h.bodies.accepted h.bodies.formed h.bodies.calls h.body node ins (pre := [.atomicBegin x p guard])
      fun e he => by rw [List.mem_singleton.mp he]; exact here
  have clean : (guard.named x p).filterMap (fun y => accessRejection d.context d.input y.2) ++
      guard.guard.filterMap (accessRejection d.context (d.input.bindStates (guard.named x p))) = [] :=
    event_not_rejected h.bodies.accepted h.atNode [] (.atomicBegin x p guard) [] only
  -- Every binding preserves the readability of earlier symbols.
  have still : ∀ y, d.input.readable y = true → (d.input.bindStates (guard.named x p)).readable y = true := by
    intro y readable
    refine AState.bindStates_keeps (I := fun s => s.readable y = true) readable fun st readable pair _ => ?_
    obtain ⟨x, _⟩ := pair
    unfold AState.readable at readable ⊢
    rcases Bool.or_eq_true_iff.mp readable with alive | valid
    · exact Bool.or_eq_true_iff.mpr (.inl alive)
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      by_cases eq : y = x
      · subst eq
        have none_ : (st.holders.filter (·.name != y)).find? (·.name == y) = none := by
          refine List.find?_eq_none.mpr fun z hz => ?_
          have other := (List.mem_filter.mp hz).2
          simpa using other
        simp only [AState.bindRef, List.find?_append, none_, Option.none_or]
        simp
      · obtain ⟨z, found, ok⟩ := any_witness valid
        have same : (st.holders.filter (·.name != x)).find? (·.name == y) = some z := by
          rw [List.find?_filter, ← found]
          refine congrArg (fun f : Holder T → Bool => st.holders.find? f) (funext fun z => ?_)
          by_cases name : z.name = y
          · simp [name, eq]
          · simp [name]
        simp only [AState.bindRef, List.find?_append, same, Option.some_or]
        exact ok
  have named := RowOwners.evs_check _ h.bodies.places h.body node ins (pre := []) (post := []) only
  simp only [Bool.and_eq_true, List.all_eq_true] at named
  obtain ⟨⟨⟨⟨nested, roots⟩, captured⟩, _⟩, _⟩ := named
  rcases List.mem_cons.mp inside with eq | inner
  case inr =>
    have guards := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp nested).1).2
    have hq : operandNamed d.context d.input (d.input.bindStates (guard.named x p)) q = true :=
      List.all_eq_true.mp guards q (List.mem_flatMap.mpr ⟨base, hb, inner⟩)
    have ok := (OffsetReads.facts hq).2.1
    have direct := operand_named hq still
    refine ⟨good, .start inv good.liveNodup, FirstEvent.access ok, access_keys ok, direct, ?_⟩
    rintro y ⟨e, he, i, hi, z, found, rfl⟩
    exact ⟨direct.syms e he i hi z found, List.not_mem_nil⟩
  subst base
  have hq := hb
  have ok : accessRejection d.context (d.input.bindStates (guard.named x p)) q = none :=
    List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2 q hq
  have begun := (callsTyped_at h.bodies.calls h.body (List.mem_of_getElem? node) here).1
  have typed : stepsTyped d.tc d.b q = true := by
    simp only [evTyped, Bool.and_eq_true, List.all_eq_true] at begun
    exact begun.1.2 q hq
  have syms : ∀ e ∈ q.steps, ∀ i ∈ e.syms, ∀ y, d.b.syms.find? (·.1 == i) = some y →
      (d.input.bindStates (guard.named x p)).readable y.2 = true := by
    intro e he i hi y hy
    have alive := captured i (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨q, List.mem_append_right _ hq, List.mem_flatMap.mpr ⟨e, he, hi⟩⟩))
    rw [hy] at alive
    exact still y.2 alive
  refine ⟨good, .start inv good.liveNodup, FirstEvent.access ok, access_keys ok, ⟨no_deref (c := d.context) typed, ?_, syms, ?_⟩, ?_⟩
  · have root := roots q (List.mem_append_right _ hq)
    split at root
    · rename_i y hy
      exact .inl ⟨y, hy⟩
    · rename_i y hy
      exact .inr ⟨y, hy⟩
    · cases root
  · intro i hi y var
    have keys := keysTyped_at h.bodies.calls h.body (List.mem_of_getElem? node) here
      (p := q) (List.mem_append_right _ hq)
    unfold keysTyped at keys
    have key := List.all_eq_true.mp keys _ hi
    have var : d.b.keyVar? i = some y := var
    simp only [var, Option.bind_some] at key
    split at key
    · rename_i t decl
      exact ⟨t, decl, key⟩
    · cases key
  · rintro y ⟨e, he, i, hi, z, found, rfl⟩
    exact ⟨syms e he i hi z found, List.not_mem_nil⟩

/-- The second part of `EventReadsTyped`. -/
theorem guard_read (h : d.Entered) (only : d.node.evs = [.atomicBegin x p guard])
    (bound : ∀ y ∈ (Ev.atomicBegin x p guard).begun, d.NamesState holding y)
    (refs : RefsKinded d.tc d.b d.runs d.entry d.f.act) {sa : SAccess T} {a : Access} {v : Held}
    (mem : sa ∈ guardReads (keyWidths d.val) d.context d.input d.node) (makes : Makes d d.entry [] a sa)
    (contents : FrozenFits d.tc (d.types d.entry) d.entry) (get : d.entry.get? a.place = some v) :
    Kind.admitsAt d.tc (accessKind d.context d.runs sa) v := by
  obtain ⟨node, ins⟩ := node_parts h
  simp only [guardReads, only, Ev.guardAccesses] at mem
  obtain ⟨q, hq, mem⟩ := List.mem_flatMap.mp mem
  have mem : sa ∈ resolveAccesses (keyWidths d.val) d.context (d.input.bindStates (guard.named x p)) q ++
      valueRead (keyWidths d.val) d.context (d.input.bindStates (guard.named x p)) q := mem
  obtain ⟨src, hs, direct⟩ := OffsetReads.source mem
  obtain ⟨good, U⟩ := guard_judged h only hq hs
  have names : DirectNames (keyWidths d.val) d.context (d.input.bindStates (guard.named x p)) src sa := by
    rcases List.mem_append.mp direct with resolving | itself
    · exact .resolves resolving
    · exact .itself .read false (by simp) (valueRead_mem itself)
  have under : ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true := by
    obtain ⟨sb, inside, kind, locs, _⟩ := ((resolveAccesses_listed d.context _ q).append (valueRead_listed d.context _ q)) sa mem
    have rows := h.bodies.rows
    unfold rowsCover at rows
    have covered := (Bool.and_eq_true_iff.mp (RowOwners.evs_check _ (Bool.and_eq_true_iff.mp rows).2 h.body node ins
      (pre := []) (post := []) only)).2
    intro l hl
    rw [← kind]
    exact accessUnderRow_loc (c := d.context) (List.all_eq_true.mp covered sb (List.mem_flatMap.mpr ⟨q, hq, inside⟩))
      (locs ▸ hl)
  have H := guard_holds h U.operands.inv.own bound refs
  exact read_kind h H U good ⟨fun _ _ => rfl, rfl, rfl, fun _ _ _ => rfl, fun _ {_ _ _} _ at_ get _ => ⟨at_, get⟩⟩
    names under makes (fun _ => contents) get

/-! ## The handle an atomic statement begins on -/

/-- Every handle read by the statement gives a handle value. -/
theorem named_handle_read {target : RPlace T} {name : String} (named : (name, p) ∈ guard.named x target)
    (h : d.Entered) (Ju : d.Judged) {pre post : List (Ev T)}
    {left right : List (SAccess T)} {r : StrandReach} {row row' : Row P} {s u : Store} {trace : History}
    {prior acc : List RowEvent} {a : Access} {v : Held} (split : d.node.evs = pre ++ .atomicBegin x target guard :: post)
    (F : BoundaryFacts d pre s trace prior)
    (made : evAccesses (keyWidths d.val) d.context (d.after pre) pre.length (.atomicBegin x target guard) =
      left ++ ⟨.read, resolve (d.after pre) p, false, some p, none⟩ :: right)
    (M : EventMoves d r row s prior left row' u acc)
    (makes : Makes d u acc a ⟨.read, resolve (d.after pre) p, false, some p, none⟩)
    (contents : FrozenFits d.tc (d.types u) u) (get : u.get? a.place = some v) : ∃ o, v = .owned (.handle o) := by
  obtain ⟨node, _⟩ := node_parts h
  have typed := (callsTyped_at h.bodies.calls h.body (List.mem_of_getElem? node)
    (show Ev.atomicBegin x target guard ∈ d.node.evs by rw [split]; simp)).1
  obtain ⟨_, th, _, ty, handle, _⟩ := Ev.begun_typed typed named
  have law := h.bodies.cells
  have nb : p.steps.getLast? ≠ some (.measure Layout.bounds) := by
    intro last
    obtain ⟨ys, steps⟩ := List.getLast?_eq_some_iff.mp last
    obtain ⟨b, rfl⟩ : ∃ b : RPlace T, p = b.extend [.measure Layout.bounds] :=
      ⟨⟨p.root, ys⟩, congrArg (RPlace.mk p.root) steps⟩
    -- a word is no handle
    rw [measure_ty ty] at handle
    have no := (law.2.2.2.2.2.1 d.tc.word law.2.2.2.2.2.2.1).1
    rw [handle] at no
    cases no
  obtain ⟨H, good, under, _, _, _, U, B, names⟩ := event_stands h Ju (e := .atomicBegin x target guard) rfl split F made (by simp) rfl M
  obtain ⟨w, rfl, fit⟩ := read_value h H U good (B.require (by simp)) names under makes (fun _ => contents) get rfl ty nb
  rcases fits_cases fit with ⟨primitive, _⟩ | ⟨_, o, rfl⟩ | ⟨_, _, _, _, _, no, _⟩
  · have no := (law.2.2.2.2.2.1 th primitive).1
    rw [handle] at no
    cases no
  · exact ⟨o, rfl⟩
  · rw [handle] at no
    cases no

/-- The read of the handle an atomic statement begins on gives a handle. That
the statement then goes on or waits is not said here (#1926). -/
theorem handle_read (h : d.Entered) (Ju : d.Judged) {pre post : List (Ev T)}
    {left right : List (SAccess T)} {r : StrandReach} {row row' : Row P} {s u : Store} {trace : History}
    {prior acc : List RowEvent} {a : Access} {v : Held} (split : d.node.evs = pre ++ .atomicBegin x p guard :: post)
    (F : BoundaryFacts d pre s trace prior)
    (made : evAccesses (keyWidths d.val) d.context (d.after pre) pre.length (.atomicBegin x p guard) =
      left ++ ⟨.read, resolve (d.after pre) p, false, some p, none⟩ :: right)
    (M : EventMoves d r row s prior left row' u acc)
    (makes : Makes d u acc a ⟨.read, resolve (d.after pre) p, false, some p, none⟩)
    (contents : FrozenFits d.tc (d.types u) u) (get : u.get? a.place = some v) : ∃ o, v = .owned (.handle o) := by
  exact named_handle_read (guard.target_named x p) h Ju split F made M makes contents get

end Frame

end EventReads

/-- Each read of an event, and of a guard, gives a value of the kind chapter
7's view gives its place. -/
theorem eventReadsTyped : EventReadsTyped := fun _ _ _ _ h =>
  ⟨fun Ju _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ split F made nw M makes contents _ get =>
    EventReads.event_read h Ju split F made nw M makes contents get,
   fun _ _ _ _ _ _ _ only bound refs mem makes contents _ get =>
    EventReads.guard_read h only bound refs mem makes contents get⟩

end Kernel
