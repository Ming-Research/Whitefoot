import Whitefoot.EventReads
import Whitefoot.OwnProofs.GuardReads
import Whitefoot.OwnProofs.PartBoundaries
import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.WholeRuns

/-!
# Each read of a reached row gives a value of its place's kind (part L4)

`EventReadsTyped` speaks of one event's reads from what the store holds before
the event. A realized run holds that at every boundary a row reaches,
completed or stuck (`PartBoundariesHold`), so each read and consumption of a
reached row gives a value of the kind chapter 7's view gives its place, and so
does each read of a guard a strand evaluates (`readsTyped_of`).

- `boundaryFacts_start` gives the facts before a row's first event from the
  frame invariant and the open state's type, of the frame's data alone.
- `facts_at` gives them at each boundary of a run. No event before one that
  makes an access is a self-tail call, so the row that `CutRow.lean` puts in a
  cut's place has the cut's own store (`standing_exact`).
- `moves_from` finds the boundary before the event a cut lies in, and the
  accesses the event has made since.
- A transfer's reads need no statement: each takes the temporary a self-tail
  call left, which the frame invariant types and nothing has written since
  (`transfer_typed`).
-/

namespace Kernel
namespace ReadsTyped

open AttemptsRealized RowOwners StrandLocal CutRow FirstAccess

/-! ## The start of a row -/

section Start
variable {P T : Type} [DecidableEq T]

/-- At the start of a row, the facts before an event are those of the frame
invariant, with the type of the state of the statement open on entry, that
no parameter was passed such a state, and what a reference variable holds. -/
theorem boundaryFacts_start (d : RowSite P T) (h : d.Entered)
    (opened : ∀ l ∈ (d.b.openState d.j d.entry d.f.act).toList, ∃ t o, l = ⟨.state o, []⟩ ∧
      d.types d.entry l.root = some t ∧ holdsFitExcept d.tc d.entry t l [] = true)
    (apart : StatesOpened d.b d.entry d.entry d.f.act) (refs : RefsKinded d.tc d.b d.runs d.entry d.f.act) :
    BoundaryFacts d [] d.entry d.history [] := by
  obtain ⟨G, shared⟩ := h.shared
  have agree := h.agrees
  unfold frameAgrees fitsIn refsTyped at agree
  simp only [Bool.and_eq_true] at agree
  obtain ⟨⟨⟨⟨⟨live, targets⟩, _⟩, _⟩, ⟨_, entries, holders⟩, formed⟩, _⟩ := agree
  refine {
    constants := h.constants
    live := live
    entries := fun l mem => ?_
    opened := opened
    held := fun g mem valid => ?_
    shared := ⟨G, shared.1⟩
    params := fun _ => rfl
    wellFormed := formed
    apart := apart
    newest := fun _ _ _ _ => .inl rfl
    refs := refs }
  · simp only [rowHoles, List.nil_append, List.mem_flatMap] at mem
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
        simp only [at_, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at typed
        have typed := (Bool.or_eq_true_iff.mp typed.1).imp id fun word => (Bool.and_eq_true_iff.mp word).2
        have same : rootSel d.entry d.f.act (.refParam x) = v.sel? := by
          cases v with
          | owned _ => simp [rootSel, saved, Held.sel?]
          | ref _ _ => simp [rootSel, saved, Held.sel?]
          | range _ _ _ => simp [rootSel, saved, Held.sel?]
        rw [same] at fit
        obtain ⟨U, placed, held⟩ := EntryOccupancy.target_fit saved typed fit inside
        exact ⟨U, held, placed⟩
    · cases target
  · obtain ⟨v, ts, root, places, _, exist, there, fit⟩ := holder_of_frameAgrees h.agrees mem valid
    have hit := List.all_eq_true.mp shared.1 g mem
    simp only [valid, Option.isSome_none, Bool.false_or, root, places, Bool.and_eq_true, List.any_eq_true] at hit
    obtain ⟨qualified, loc, member, ⟨selected, known⟩, _⟩ := hit
    have typed := List.all_eq_true.mp holders g mem
    simp only [valid, Option.isSome_none, Bool.false_or] at typed
    refine ⟨⟨v, ts, loc⟩, selectedIn_iff.mpr ⟨root, places, member, selected, exist, there, typed,
      fun _ => heldFitsWithHoles T _ _ _ _ _ _ fit⟩, qualified, known, ?_⟩
    unfold heldFits at fit
    split at fit
    · exact (Bool.and_eq_true_iff.mp fit).2
    · cases fit

end Start

/-! ## Events that read nothing past their accesses -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty}

/-- Events none of which ends its step or is a self-tail call make their
accesses before any index past them. -/
theorem local_all {N : Nat} : ∀ (es : List (Ev Ty)) (k n : Nat) (st : AState Ty), (∀ e ∈ es, e.endsStep = false) →
    (∀ e ∈ es, e.isTailCall = false) → n + (nodeAccessesFrom kw c k st es).length ≤ N → AllLocal kw c N k n st es
  | [], _, _, _, _, _, _ => trivial
  | e :: es, k, n, st, goes, tails, le => by
    rw [nodeAccessesFrom, List.length_append] at le
    exact ⟨⟨goes e List.mem_cons_self, .inl ⟨tails e List.mem_cons_self, by omega⟩⟩,
      local_all es (k + 1) _ _ (fun x hx => goes x (List.mem_cons_of_mem _ hx))
        (fun x hx => tails x (List.mem_cons_of_mem _ hx)) (by omega)⟩

/-- No self-tail call comes before an event that makes an access: only scope
exits follow one. -/
theorem no_tail {pre post : List (Ev Ty)} {e : Ev Ty} {st : AState Ty} {k : Nat}
    (ends : tailCallEnds (pre ++ e :: post) = true) (some_ : evAccesses kw c st k e ≠ []) :
    ∀ x ∈ pre, x.isTailCall = false := by
  intro x mem
  cases tail : x.isTailCall with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
    rw [List.append_assoc, List.cons_append] at ends
    have exits := (RowTail.tail_split tail xs ends).2 e (by simp)
    apply some_
    cases e <;> first | rfl | cases exits

end Static

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The data of a running frame's row that `EventReadsTyped` reads. -/
def site (d : RowPart C P Ty) (runs : String → Option Bool) : RowSite P Ty where
  tc := d.R.tc
  pr := d.R.pr
  prog := d.R.prog
  nodeOf := d.R.nodeOf
  frames := d.st.frames
  f := d.f
  fn := d.fn
  j := d.j
  b := d.b
  node := d.node
  input := d.input
  val := d.R.val d.m d.f
  entry := d.m.store
  history := d.m.trace
  runs := runs

/-- The bodies a run's code realizes are judged. -/
theorem judged {R : SeqRun C P Ty} {m : Machine P} (reached : R.Reached m)
    (transfers : transfersFollowTailCalls R.prog = true) (named : programPlacesNamed R.tc R.pr R.prog = true) :
    BodiesJudged R.tc R.pr R.prog := by
  obtain ⟨accepted, formed, apart, calls, tails, rows, writes, refs, names, _, _, _, _, _, law⟩ := reached.1
  exact ⟨accepted, formed, apart, calls, tails, rows, writes, refs, names, transfers, named, law⟩

theorem entered (d : RowPart C P Ty) (runs : String → Option Bool)
    (transfers : transfersFollowTailCalls d.R.prog = true) (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) : (site d runs).Entered where
  bodies := judged d.reached transfers named
  top := d.running.2.2.2.2.2
  point := d.point
  body := d.body
  atNode := d.nodeAtRow
  constants := d.reached.2.2.1.constantsHeld d.reached.2.2.2.1
  agrees := d.agrees
  shared := d.shared

theorem answered (d : RowPart C P Ty) (runs : String → Option Bool) : (site d runs).Judged where
  answers := d.reached.2.1 _ _ _ _ _ _ d.running d.point
  grounds := by
    intro p q yes
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := d.reached.1
    obtain ⟨fn, j, point, _, _, grounds⟩ := steps d.m d.strand d.st d.f d.running
    rw [d.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    obtain ⟨b, body, ground⟩ := grounds p q yes
    rw [d.body] at body
    obtain rfl := Option.some.inj body
    exact ground

/-- Before an event that makes an access, the row that stands for the cut has
the cut's own store and records. -/
theorem standing_exact {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) (at_ : d.At pre)
    (some_ : evAccesses d.widths d.context (d.after pre) pre.length e ≠ []) :
    ∃ h : Standing d pre, h.store = d.store ∧ h.events = d.events := by
  have formed := d.formed
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true, and_assoc] at formed
  obtain ⟨inner, _, ends, _⟩ := formed
  rw [split] at ends
  have goes : ∀ x ∈ pre, x.endsStep = false := by
    intro x mem
    have inside : x ∈ d.node.evs.dropLast := by
      rw [split, List.dropLast_append_of_ne_nil (by simp)]
      exact List.mem_append_left _ mem
    simpa using List.all_eq_true.mp inner x inside
  have loc : AllLocal d.widths d.context (nodeAccesses d.widths d.context d.input pre).length 0 0 d.input pre :=
    local_all pre 0 0 d.input goes (no_tail ends some_) (Nat.le_of_eq (Nat.zero_add _))
  have size : (RowEvent.accesses d.events).length = (nodeAccesses d.widths d.context d.input pre).length := at_.2
  obtain ⟨start, path, kept⟩ :=
    kept_before split loc (Nat.le_refl _) d.path size (.finish (.goto d.f.point))
  refine ⟨⟨e, post, split, _, loc, Nat.le_refl _, fun i sa from_ static => ?_, at_.2, start, d.store, d.events, path,
    kept⟩, rfl, rfl⟩
  have small := (List.getElem?_eq_some_iff.mp static).1
  omega

/-- What the store of a run holds before an event that makes an access is what
`EventReadsTyped` asks of it. -/
theorem facts_at {d : RowPart C P Ty} {runs : String → Option Bool} {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) (at_ : d.At pre)
    (some_ : evAccesses d.widths d.context (d.after pre) pre.length e ≠ []) (boundary : d.Boundary pre)
    (refs : RefsKinded d.R.tc d.b runs d.store d.f.act) :
    BoundaryFacts (site d runs) pre d.store (d.m.afterRow d.strand d.store d.events).trace d.events := by
  obtain ⟨h, store, events⟩ := standing_exact split at_ some_
  have compared := h.row.comparisonAt h.row.finalBoundary
  obtain ⟨G, entry⟩ := d.shared
  have shared : targetsShared d.R.tc (d.R.val d.m d.f) h.store (d.R.rootTy d.st.frames h.store) d.b d.f.act G
      (d.after pre) = true := by
    rw [← h.state]
    exact RowShares.shared_of_witnesses
      (RowShares.rowBoundaryWitnesses C P Ty h.row G entry.1 pre h.store h.events h.row.finalBoundary)
  have params : ∀ x, rootSel h.store d.f.act (.refParam x) = rootSel d.m.store d.f.act (.refParam x) := compared.2
  have formed : heldWellFormed h.store d.f.act = true := compared.1.held
  have apart : StatesOpened d.b d.m.store h.store d.f.act := StatesApart.at_boundary h.row h.row.finalBoundary
  rw [store] at shared params formed apart
  exact {
    constants := constantsHeld_same d.consts (d.reached.2.2.1.constantsHeld d.reached.2.2.2.1)
    live := boundary.live
    entries := fun _ mem => h.entry_at mem
    opened := fun _ mem => h.open_at mem
    held := fun g mem valid => by
      obtain ⟨w, selected, qualified, known, keys, _⟩ := boundary.held g mem valid
      exact ⟨w, selected, qualified, known, keys⟩
    shared := ⟨G, shared⟩
    params := params
    wellFormed := formed
    apart := apart
    newest := fun x sel ks held => RowBinding.prefix_newest d.path
      (fun a v mem claim => by rw [← events] at mem; rw [h.claimless mem] at claim; cases claim) d.f.act x held
    refs := refs }

/-! ## The accesses of one event -/

/-- The access of an event after the ones `left` is the node's after those of
the events before it. -/
theorem event_index {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (split : d.node.evs = pre ++ e :: post)
    (parts : evAccesses d.widths d.context (d.after pre) pre.length e = left ++ sa :: right) :
    (nodeAccesses d.widths d.context d.input d.node.evs)[
      (nodeAccesses d.widths d.context d.input pre).length + left.length]? = some sa := by
  unfold RowPart.after at parts
  rw [split]
  unfold nodeAccesses
  rw [nodeAccessesFrom_append, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    nodeAccessesFrom, Nat.zero_add, parts, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- A cut inside an event lies after a boundary, and between the two the row
has made the first of the event's accesses. -/
theorem moves_from (d : RowPart C P Ty) (runs : String → Option Bool) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) {row : Row P} {u : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc) :
    ∀ (left right : List (SAccess Ty)),
      evAccesses d.widths d.context (d.after pre) pre.length e = left ++ right →
      (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length + left.length →
      ∃ (row₀ : Row P) (s₀ : Store) (acc₀ : List RowEvent)
        (path₀ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₀ s₀ acc₀),
        (d.cut path₀).At pre ∧ EventMoves (site d runs) d.st.reach row₀ s₀ acc₀ left row u acc := by
  induction path with
  | entry =>
    intro left right _ count
    cases left with
    | nil => exact ⟨_, _, _, .entry, ⟨⟨_, split.symm⟩, count⟩, .start⟩
    | cons x xs =>
      rw [List.length_cons] at count
      have none_ : (RowEvent.accesses ([] : List RowEvent)).length = 0 := rfl
      omega
  | @step row₁ u₁ acc₁ a added next t path move ih =>
    intro left right parts count
    rcases List.eq_nil_or_concat left with rfl | ⟨left, sa, rfl⟩
    · exact ⟨_, _, _, .step path move, ⟨⟨_, split.symm⟩, count⟩, .start⟩
    · rw [List.concat_eq_append] at parts count ⊢
      rw [count_step acc₁ move, List.length_append, List.length_singleton] at count
      have count : (RowEvent.accesses acc₁).length =
          (nodeAccesses d.widths d.context d.input pre).length + left.length := by omega
      rw [List.append_assoc, List.singleton_append] at parts
      obtain ⟨row₀, s₀, acc₀, path₀, at_, moves⟩ := ih left (sa :: right) parts count
      obtain ⟨value, starts, _⟩ := move.attempted
      obtain ⟨plain, sa', index, matched, held, _⟩ := (d.cut path).next starts
      have index : (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc₁).length]? =
        some sa' := index
      rw [count, event_index split parts] at index
      cases index
      exact ⟨row₀, s₀, acc₀, path₀, at_, moves.step ⟨plain, matched, held⟩ move⟩

/-! ## A transfer's reads -/

/-- The name of a parameter is none the machine gives. -/
theorem param_name (d : RowPart C P Ty) {x : String} {t : Ty} {mode : BindMode} (param : (x, t, mode) ∈ d.b.params) :
    machineName x = false := by
  have names := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (names_formed (d := d)) d.b (List.mem_of_getElem? d.body))).2
  have mem : x ∈ (d.b.params ++ d.b.locals).map Prod.fst :=
    List.mem_map.mpr ⟨_, List.mem_append_left _ param, rfl⟩
  have each := List.all_eq_true.mp names x (List.mem_append_left _ (List.mem_append_left _ mem))
  simpa using each

/-- Until a transfer's row takes an argument temporary, it holds what it held
as the row started. -/
theorem argument_kept (d : RowPart C P Ty) (moves : d.node.transfers = true) {row : Row P} {s : Store}
    {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    ∀ (i n : Nat), (RowEvent.accesses acc).length ≤ n →
      ((List.range d.b.params.length).flatMap (passAccesses d.context))[n]? =
        some ⟨.consume, [bindingLoc (tempName "arg" i)], false, none, none⟩ →
      s.root? (.binding d.f.act (tempName "arg" i)) = d.m.store.root? (.binding d.f.act (tempName "arg" i)) := by
  induction path with
  | entry => intro _ _ _ _; rfl
  | @step row s acc a added next t path move ih =>
    intro i n le take
    rw [count_step acc move] at le
    refine (RowTail.advance_root move _ fun _ root => ?_).trans (ih i n (by omega) take)
    obtain ⟨value, starts, _⟩ := move.attempted
    obtain ⟨_, sa, index, matched, _⟩ := (d.cut path).next starts
    have here : ((List.range d.b.params.length).flatMap (passAccesses d.context))[
        (RowEvent.accesses acc).length]? = some sa := by
      rw [← d.transfer_accesses moves]
      exact index
    obtain ⟨k, inside, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? here)
    have lt := List.mem_range.mp inside
    have name : ∀ {y : String}, sa.locs = [bindingLoc y] → y = tempName "arg" i := fun locs =>
      (Root.binding.inj ((congrArg Place.root (PlaceReads.at_binding matched locs)).symm.trans root)).2
    have param : d.context.body.params[k]? = some d.b.params[k] := List.getElem?_eq_getElem lt
    have user := param_name d (x := d.b.params[k].1) (t := d.b.params[k].2.1) (mode := d.b.params[k].2.2)
      (List.getElem_mem lt)
    unfold passAccesses at mem
    rw [param] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have once : ((List.range d.b.params.length).flatMap (passAccesses d.context)).Pairwise
          fun a b => a.kind = .consume → b.kind = .consume → a.locs ≠ b.locs := takes_once d.context
      obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.mp here
      obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.mp take
      exact List.pairwise_iff_getElem.mp once _ _ la lb (by omega) (by rw [ea]) (by rw [eb])
        (by rw [ea, eb, name rfl])
    · have written : sa.locs = [bindingLoc d.b.params[k].1] ∨ sa.locs = [bindingLoc (entryName d.b.params[k].1)] := by
        generalize d.b.params[k] = p at mem
        obtain ⟨x, ty, mode⟩ := p
        cases mode with
        | own =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          exact .inl (by rw [mem])
        | ref =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with mem | mem
          · exact .inl (by rw [mem])
          · exact .inr (by rw [mem])
      rcases written with locs | locs
      · rw [name locs, Creation.argument_machine] at user
        cases user
      · exact entry_ne_argument _ _ (name locs)

/-- What a transfer's row takes is of the kind its parameter is passed. -/
theorem transfer_typed (d : RowPart C P Ty) {runs : String → Option Bool} (moves : d.node.transfers = true)
    (refs : RefsKinded d.R.tc d.b runs d.store d.f.act) {a : Access} {sa : SAccess Ty} {h : Held}
    (index : (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa)
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act [a.place] a sa = true)
    (reads : sa.kind ≠ .write) (got : d.store.get? a.place = some h) :
    Kind.admitsAt d.R.tc (accessKind d.context runs sa) h := by
  rw [d.transfer_accesses moves] at index
  obtain ⟨i, inside, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? index)
  have lt := List.mem_range.mp inside
  rcases pass_access (c := d.context) lt mem with rfl | ⟨_, rfl⟩
  case inr => exact absurd rfl reads
  rw [PlaceReads.at_binding matched rfl] at got
  have stored : d.store.root? (.binding d.f.act (tempName "arg" i)) = some h := got
  have kind : accessKind d.context runs ⟨.consume, [bindingLoc (tempName "arg" i)], false, none, none⟩ =
    bindingKind d.b runs (tempName "arg" i) := rfl
  rw [kind]
  cases is : bindingKind d.b runs (tempName "arg" i) with
  | none => trivial
  | some κ =>
    cases κ with
    | ref => exact refs _ _ _ is (.inl rfl) stored
    | run _ => exact refs _ _ _ is (.inr ⟨_, rfl⟩) stored
    | value t =>
      have param : d.b.params[i]? = some d.b.params[i] := List.getElem?_eq_getElem lt
      unfold bindingKind at is
      simp only [Creation.argument_name, ↓reduceIte, EntriesTyped.find_arg lt, Option.bind_some, param,
        Option.map_some, Option.some.injEq] at is
      have before := (argument_kept d moves d.path i d.made (Nat.le_refl _) index).symm.trans stored
      have agree := d.agrees
      unfold frameAgrees fitsIn at agree
      simp only [Bool.and_eq_true] at agree
      have fit := agree.1.1.1.2
      have mem : Root.binding d.f.act (tempName "arg" i) ∈ d.m.store.activationRoots d.f.act :=
        List.mem_filterMap.mpr ⟨_, ov_root?_mem before, by simp⟩
      have ok := List.all_eq_true.mp fit _ mem
      simp only [Creation.argument_name, Bool.not_true, Bool.false_or, EntriesTyped.find_arg lt, before] at ok
      generalize d.b.params[i] = p at is param
      obtain ⟨x, u, mode⟩ := p
      cases mode with
      | ref =>
        dsimp only at is
        split at is <;> cases is
      | own =>
        have is : Kind.value u = Kind.value t := is
        cases is
        cases h with
        | owned v =>
          dsimp only at ok
          rw [param] at ok
          have ok : holdsFitExcept d.R.tc d.m.store t (Place.binding d.f.act (tempName "arg" i)) [] = true := ok
          have here : d.m.store.get? (Place.binding d.f.act (tempName "arg" i)) = some (.owned v) := before
          have fits : fitsTy d.R.tc t v = true := by
            simpa [holdsFitExcept, exemptUnder, here, fitsTyExcept, fitsTy] using ok
          exact fits
        | ref _ _ =>
          dsimp only at ok
          rw [param] at ok
          have no : false = true := ok
          cases no
        | range _ _ _ =>
          dsimp only at ok
          rw [param] at ok
          have no : false = true := ok
          cases no

/-! ## Rows -/

/-- An access an ordinary row is about to make belongs to an event of its node,
and what `EventReadsTyped` asks before that event holds of the run: what the
store held there, and that the row has made the event's earlier accesses since. -/
theorem event_stands (d : RowPart C P Ty) (boundaries : PartBoundariesHold)
    (transfers : transfersFollowTailCalls d.R.prog = true)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : String → Option Bool}
    (refs : ∀ (row : Row P) (u : Store) (acc : List RowEvent),
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc →
        RefsKinded d.R.tc d.b runs u d.f.act)
    (ordinary : d.node.transfers = false) {sa : SAccess Ty}
    (index : (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa) :
    ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (left right : List (SAccess Ty)) (row₀ : Row P)
      (s₀ : Store) (acc₀ : List RowEvent) (trace : History),
      d.node.evs = pre ++ e :: post ∧
      d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length ∧
      BoundaryFacts (site d runs) pre s₀ trace acc₀ ∧
      evAccesses d.widths d.context (d.after pre) pre.length e = left ++ sa :: right ∧
      EventMoves (site d runs) d.st.reach row₀ s₀ acc₀ left d.row d.store d.events := by
  obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
    nodeAccesses_at d.widths d.context d.node.evs 0 d.input d.made sa index
  rw [Nat.zero_add] at inside
  have inside : evAccesses d.widths d.context (d.after pre) pre.length e = left ++ sa :: right := inside
  obtain ⟨row₀, s₀, acc₀, path₀, at_, moves⟩ := moves_from d runs split d.path left (sa :: right) inside count
  have boundary := boundaries C P Ty (d.cut path₀) transfers named ordinary pre e post split row₀ s₀ acc₀ path₀ at_
  have facts := facts_at (d := d.cut path₀) (runs := runs) (post := post) (e := e) split at_
    (fun none_ => by
      have none_ : evAccesses d.widths d.context (d.after pre) pre.length e = [] := none_
      rw [inside] at none_
      simp at none_) boundary (refs _ _ _ path₀)
  exact ⟨pre, e, post, left, right, row₀, s₀, acc₀, _, split, count, facts, inside, moves⟩

/-- Whatever a row does next, it is its node's next access, and what it reads
is of that access's kind. -/
theorem read_typed (core : EventReadsTyped) (d : RowPart C P Ty) (boundaries : PartBoundariesHold)
    (transfers : transfersFollowTailCalls d.R.prog = true)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : String → Option Bool}
    (refs : ∀ (row : Row P) (u : Store) (acc : List RowEvent),
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc →
        RefsKinded d.R.tc d.b runs u d.f.act)
    {a : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value) :
    a.claim = false ∧ ∃ sa, (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa ∧
      a.kind = sa.kind ∧ (sa.kind ≠ .write → ∀ (holding : List ObjId) (h : Held), a.defined d.store holding = true →
        d.store.get? a.place = some h → Kind.admitsAt d.R.tc (accessKind d.context runs sa) h) := by
  obtain ⟨plain, sa, index, matched, held, _⟩ := d.next starts
  have kind : a.kind = sa.kind := by
    have parts := matched
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at parts
    exact parts.1.1.1
  refine ⟨plain, sa, index, kind, fun reads holding h defined got => ?_⟩
  cases ordinary : d.node.transfers with
  | true => exact transfer_typed d ordinary (refs _ _ _ d.path) index matched reads got
  | false =>
    obtain ⟨pre, e, post, left, right, _, _, _, _, split, _, facts, inside, moves⟩ :=
      event_stands d boundaries transfers named refs ordinary index
    exact (core P Ty (site d runs) (entered d runs transfers named)).1 (answered d runs) ordinary pre post e left right
      sa d.st.reach _ d.row _ d.store _ _ d.events a holding h split facts inside reads moves
      ⟨plain, matched, held⟩ defined got

omit [DecidableEq Ty] in
/-- The kinds of the accesses from one on. -/
theorem tape_step [DecidableEq Ty] {c : Ctx Ty} {runs : String → Option Bool} {accs : List (SAccess Ty)} {n : Nat}
    {sa : SAccess Ty} (at_ : accs[n]? = some sa) :
    tapeOf c runs (accs.drop n) = (if sa.kind = .write then [] else [accessKind c runs sa]) ++
      tapeOf c runs (accs.drop (n + 1)) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.drop_eq_getElem_cons lt, eq]
  unfold tapeOf
  by_cases write : sa.kind = .write <;> simp [write]

/-- From every cut on, what a row's reads give is of the kinds of its node's
accesses from there on. -/
theorem row_answers (core : EventReadsTyped) (d : RowPart C P Ty) (boundaries : PartBoundariesHold)
    (transfers : transfersFollowTailCalls d.R.prog = true)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : String → Option Bool}
    (refs : ∀ (row : Row P) (u : Store) (acc : List RowEvent),
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc →
        RefsKinded d.R.tc d.b runs u d.f.act) :
    ∀ (row : Row P) (s : Store) (acc : List RowEvent),
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc →
      RowAnswers d.R.tc d.st.reach row (tapeOf d.context runs
        ((nodeAccesses d.widths d.context d.input d.node.evs).drop (RowEvent.accesses acc).length)) s := by
  have each : ∀ {row : Row P} {s : Store} {acc : List RowEvent},
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc →
      ∀ {a : Access} {value : Option Held}, row.attempt d.st.reach = .access a value →
      a.claim = false ∧
        ∃ sa, (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc).length]? = some sa ∧
        a.kind = sa.kind ∧ (sa.kind ≠ .write → ∀ (holding : List ObjId) (h : Held), a.defined s holding = true →
          s.get? a.place = some h → Kind.admitsAt d.R.tc (accessKind d.context runs sa) h) :=
    fun path => read_typed core (d.cut path) boundaries transfers named refs
  intro row
  induction row with
  | read p k ih =>
    intro s acc path
    obtain ⟨_, sa, index, kind, typed⟩ := each path rfl
    have reads : sa.kind ≠ .write := fun w => by rw [w] at kind; cases kind
    rw [tape_step index, ite_eq_right reads, List.singleton_append]
    unfold RowAnswers
    intro h defined got
    have move : RowAdvance d.st.reach (.read p k) s _ _ (k h) s := .read rfl defined got
    have rest := ih h s _ (path.step move)
    rw [count_step acc move] at rest
    exact ⟨typed reads _ h defined got, rest⟩
  | consume p k mark ih =>
    intro s acc path
    obtain ⟨_, sa, index, kind, typed⟩ := each path rfl
    have reads : sa.kind ≠ .write := fun w => by rw [w] at kind; cases kind
    rw [tape_step index, ite_eq_right reads, List.singleton_append]
    unfold RowAnswers
    intro h t defined got put
    have move : RowAdvance d.st.reach (.consume p k mark) s _ _ (k h) t := .consume rfl defined got put
    have rest := ih h t _ (path.step move)
    rw [count_step acc move] at rest
    exact ⟨typed reads _ h defined got, rest⟩
  | write p v next ih =>
    intro s acc path
    obtain ⟨_, sa, index, kind, _⟩ := each path rfl
    have writes : sa.kind = .write := kind.symm
    rw [tape_step index, ite_eq_left writes, List.nil_append]
    unfold RowAnswers
    intro t defined put
    have move : RowAdvance d.st.reach (.write p v next) s _ _ next t := .write rfl defined put
    have rest := ih t _ (path.step move)
    rw [count_step acc move] at rest
    exact rest
  | claim p u k _ =>
    intro s acc path
    cases (each path rfl).1
  | outside why =>
    intro _ _ _
    unfold RowAnswers
    trivial
  | finish ctl =>
    intro _ _ _
    unfold RowAnswers
    trivial

/-! ## Guards -/

/-- What an evaluation of a guard's test reads is of the kinds of its node's
guard reads, where each of those is. -/
theorem test_answers {tc : TypeCells Ty} {o : ObjId} {s : Store} {check : Test → List Access → Bool} {c : Ctx Ty}
    {runs : String → Option Bool} {accs : List (SAccess Ty)}
    (each : ∀ (p : Place) (k : Held → Test) (acc : List Access), check (.read p k) acc = true →
      ∃ sa, accs[acc.length]? = some sa ∧ sa.kind ≠ .write ∧ ∀ h,
        ({ kind := .read, place := p } : Access).defined s [o] = true → s.get? p = some h →
          Kind.admitsAt tc (accessKind c runs sa) h) :
    ∀ (t : Test) (acc : List Access), t.attemptsAll [o] check s acc = true →
      TestAnswers tc [o] t (tapeOf c runs (accs.drop acc.length)) s := by
  intro t
  induction t with
  | read p k ih =>
    intro acc all
    have now : check (.read p k) acc = true := by
      simp only [Test.attemptsAll, Bool.and_eq_true] at all
      exact all.1
    obtain ⟨sa, index, reads, typed⟩ := each p k acc now
    rw [tape_step index, ite_eq_right reads, List.singleton_append]
    unfold TestAnswers
    intro h plain defined got
    refine ⟨typed h defined got, ?_⟩
    have rest : (k h).attemptsAll [o] check s (acc ++ [{ kind := .read, place := p }]) = true := by
      cases root : p.root with
      | word w => exact absurd root (plain w)
      | _ =>
        simp only [Test.attemptsAll, root, defined, got, Bool.and_eq_true] at all
        exact all.2
    have next := ih h _ rest
    rwa [List.length_append, List.length_singleton] at next
  | result b =>
    intro _ _
    unfold TestAnswers
    trivial
  | outside why =>
    intro _ _
    unfold TestAnswers
    trivial

end Run

end ReadsTyped

open ReadsTyped in
/-- OWN-1, OWN-17, REF-4 and TYPE-1: in a realized run whose rows attempt what
their nodes do, each read of a row and of a guard gives a value of the kind
chapter 7's view gives its place, once each event's reads do from the facts
before it. -/
theorem readsTyped_of (core : EventReadsTyped) (boundaries : PartBoundariesHold) {C P Ty : Type} [Code C P]
    [DecidableEq Ty] {R : Realized C P Ty} {runs : Nat → String → Option Bool}
    (reached : ∀ m, Reaches R.code R.env (Machine.start R.code) m → R.run.Reached m) (attempts : RowsAttemptTheirNode R)
    (headers : HeadersMatchTheirStatements R) (transfers : transfersFollowTailCalls R.prog = true)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (refs : ReferencesKinded R runs) :
    ReadsTyped R.code R.env R.tc R.pr R.prog R.nodeOf runs := by
  intro m s x f fs reach live look _ none_ frames
  refine ⟨fun run => ?_, fun o h seen next waits all others => ?_⟩
  · have running : RunningFrame R.code R.env m s x f := ⟨reach, live, look, none_, run, fs, frames⟩
    obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of (reached m reach) (Realized.run_running.mpr running)
    change R.nodeOf f.point = some (fn, j) at point
    change R.prog[fn]? = some b at body
    let d := RowPart.ofPrefix (reached m reach) (Realized.run_attempts.mpr attempts)
      (Realized.run_running.mpr running) point body atNode state .entry
    exact ⟨fn, j, d.context, input, node, d.widths.key, point, d.nodeAtRow, row_answers core d boundaries transfers named
      ((refs m s x f fs fn j b reach live look none_ frames point body).2 run) _ _ _ .entry⟩
  · have here := reached m reach
    have words : h.words[seen.length]? = none := List.getElem?_eq_none_iff.mpr all
    have alone : h.held o = [o] := (reached_strands here.1 here.2.2.1).held_alone look waits
    have only_ := others
    rw [alone] at only_
    simp only [List.any_cons, List.any_nil, Bool.or_false] at only_
    obtain ⟨fn, j, b, node, a, G, y, p, guard, t, _, point, body, atNode, state, only, agree, shared, saved, decl,
      stateTy, fit⟩ := GuardReads.waiting_at here live Realized.run_calm look none_ waits words only_ frames
    change R.nodeOf f.point = some (fn, j) at point
    change R.prog[fn]? = some b at body
    change R.stateAt fn j = some a at state
    have found : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
      simp [nodeAt?, body, Realized.ins_of_stateAt body state, atNode, ctxAt]
    let d : RowSite P Ty :=
      { tc := R.tc, pr := R.pr, prog := R.prog, nodeOf := R.nodeOf, frames := x.frames, f := f, fn := fn, j := j,
        b := b, node := node, input := a, val := R.val m f, entry := m.store, history := m.trace, runs := runs fn }
    have entered : d.Entered := {
      bodies := judged here transfers named
      top := ⟨fs, frames⟩
      point := point
      body := body
      atNode := found
      constants := here.2.2.1.constantsHeld here.2.2.2.1
      agrees := agree
      shared := ⟨G, shared⟩ }
    have header := headers m s x f fs o h seen next fn j _ a node reach live look none_ waits words others frames point
      found
    rw [alone] at header
    refine ⟨fn, j, ctxAt R.tc (R.pr fn) b j, a, node, (keyWidths (R.val m f)).key, point, found,
      by simp [Node.beginsAtomic, only], ?_⟩
    rw [alone]
    refine test_answers (accs := guardReads (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) a node)
      (fun q k acc ok => ?_) _ [] header.2
    simp only [guardRealizes] at ok
    obtain ⟨sa, index, ok⟩ := any_witness ok
    obtain ⟨matched, held⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨sa, index, fun w => ?_, fun v defined got => ?_⟩
    · simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
      have kind := matched.1.1.1
      rw [w] at kind
      cases kind
    · exact (core P Ty d entered).2 y p guard t o sa q v only saved decl stateTy fit
        (refs m s x f fs fn j b reach live look none_ frames point body).1 (List.mem_of_getElem? index)
        ⟨rfl, matched, held⟩ defined got

end Kernel
