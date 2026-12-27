import Whitefoot.OwnProofs.EntryWrites

/-!
# An access inside an event goes on (part L4)

A row cut inside an event has made some of the event's accesses and attempts
the next (`Inside`, `Tries`). Where the operands since the boundary before the
event left what the place `p` uses (`Usable`), each read of its resolution and
the read or consumption of `p` itself go on (`Usable.resolves`,
`Usable.takes`), by `PlaceReads` for the store and `AccessAdmission` for the
strand.

Two cases give that: a place judged where every access made is a read
(`bare_usable`), and an operand after others, which consumed only bindings its
place does not use (`operand_usable`). So every access of an event's operands
goes on (`operands_go`), and so does a write of a whole binding (`bound_goes`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-- Where an element of a list in two parts lies. -/
theorem split_append {α : Type} {x : α} {ys right : List α} : ∀ (xs left : List α), xs ++ ys = left ++ x :: right →
    (∃ r, xs = left ++ x :: r) ∨ ∃ l, left = xs ++ l ∧ ys = l ++ x :: right
  | [], left, h => .inr ⟨left, rfl, h⟩
  | y :: xs, [], h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact .inl ⟨xs, by rw [h.1]; rfl⟩
  | y :: xs, z :: left, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases split_append xs left h with ⟨r, eq⟩ | ⟨l, eq, rest⟩
    · exact .inl ⟨r, by rw [eq]; rfl⟩
    · exact .inr ⟨l, by rw [eq]; rfl, rest⟩

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The accesses of the event `e` after the events `pre`. -/
abbrev accs (d : RowPart C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) : List (SAccess Ty) :=
  evAccesses d.widths d.context (d.after pre) pre.length e

/-- What the proofs on the accesses of an event `e` read of the row: the
premises of the statement, and the row's cut at the boundary before `e`. -/
structure Inside (d : RowPart C P Ty) (pre post : List (Ev Ty)) (e : Ev Ty) where
  headers : HeadersMatchTheirStatements d.R
  transfers : transfersFollowTailCalls d.R.prog = true
  named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true
  states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true
  ordinary : d.node.transfers = false
  split : d.node.evs = pre ++ e :: post
  row₁ : Row P
  s₁ : Store
  acc₁ : List RowEvent
  path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁
  at_ : (d.cut path₁).At pre
  S : CutRow.Standing (d.cut path₁) pre
  B : (d.cut path₁).Boundary pre

/-- The row attempts the access `acc`, which realizes the node's `sa`, with
what a write is to store. -/
structure Tries (d : RowPart C P Ty) (acc : Access) (value : Option Held) (sa : SAccess Ty) : Prop where
  starts : d.row.attempt d.st.reach = .access acc value
  plain : acc.claim = false
  matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act [acc.place] acc sa = true
  held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
    acc sa = true
  stores : value.all (fun v => (nodeWriteAt d.widths d.context (rowStoreBefore d.R.code d.m d.st d.f)
    (RowEvent.accesses d.events) 0 0 d.input d.node.evs d.made).any (·.stores d.R.tc v)) = true

/-- The row goes on past the access it attempts. -/
abbrev GoesOn (d : RowPart C P Ty) (acc : Access) : Prop :=
  ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t

variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-- The same for another cut of the row. -/
def Inside.recut (I : Inside d pre post e) {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    Inside (d.cut path) pre post e where
  headers := I.headers
  transfers := I.transfers
  named := I.named
  states := I.states
  ordinary := I.ordinary
  split := I.split
  row₁ := I.row₁
  s₁ := I.s₁
  acc₁ := I.acc₁
  path₁ := I.path₁
  at_ := I.at_
  S := I.S
  B := I.B

/-- The node's access at an index of one of its events. -/
theorem node_at (split : d.node.evs = pre ++ e :: post) {n : Nat} (lt : n < (accs d pre e).length) :
    (nodeAccesses d.widths d.context d.input d.node.evs)[(nodeAccesses d.widths d.context d.input pre).length + n]? =
      (accs d pre e)[n]? := by
  rw [split]
  unfold nodeAccesses
  rw [nodeAccessesFrom_append, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    nodeAccessesFrom, Nat.zero_add]
  exact List.getElem?_append_left lt

theorem law (d : RowPart C P Ty) : LawfulCells d.R.tc := d.reached.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The types the access of the written place `p` is judged at, at the cut:
those its handles name for frozen values, the declared ones elsewhere. -/
@[reducible] def _root_.Kernel.RowPart.written (d : RowPart C P Ty) (p : RPlace Ty) : Root → Option Ty :=
  RowEdit.writtenTy d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
    (boundSoFar d.f.act d.events) (boundSelectors d.f.act d.events) p

namespace Inside
variable (I : Inside d pre post e)
include I

theorem inside : pre <+: d.node.evs := ⟨e :: post, I.split.symm⟩

theorem mem : e ∈ d.node.evs := by rw [I.split]; simp

theorem count₁ : (RowEvent.accesses I.acc₁).length = (nodeAccesses d.widths d.context d.input pre).length := I.at_.2

theorem inv : RowOwners.RInv d.context (d.after pre) := d.inv I.ordinary I.inside

theorem good : Joins.Good (RowBinding.StateRoot d.b) (d.after pre) := by
  have h := RowBinding.state_good (d := I.S.row.toRowRun) (pre := pre) (List.prefix_refl _)
  rw [I.S.state] at h
  exact h

theorem typed : evTyped d.R.tc d.R.prog d.fn d.b e = true ∧ ∀ p ∈ e.places, Named d.context (d.after pre) p :=
  ⟨(callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) I.mem).1,
    (RowPart.named_at I.named I.split).1⟩

/-- An access of the event is one of the node's. -/
theorem listed {sa : SAccess Ty} (h : sa ∈ accs d pre e) :
    sa ∈ nodeAccesses d.widths d.context d.input d.node.evs := by
  obtain ⟨n, lt, at_⟩ := List.mem_iff_getElem.mp h
  refine List.mem_of_getElem? (i := (nodeAccesses d.widths d.context d.input pre).length + n) ?_
  rw [node_at I.split lt, List.getElem?_eq_getElem lt, at_]

/-- Each location of the event's accesses is under the row. -/
theorem under {sa : SAccess Ty} (h : sa ∈ accs d pre e) :
    ∀ l ∈ sa.locs, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row (sa.kind != .read) l = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (nodeAccessesUnderRow d.nodeAtRow d.reached.1.2.2.2.2.2.1) sa (I.listed h))

/-- A write or a consumption whose locations the row covers for one is in no
frozen value [SHARE-1]. -/
theorem unfrozen {acc : Access} {dests : List Place} {sa : SAccess Ty}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc sa = true)
    (nonread : sa.kind ≠ .read) (under : ∀ l ∈ sa.locs, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) :
    acc.place.root.isFrozen = false := by
  obtain ⟨l, hl, stores⟩ := match_stored matched (by rw [(RowOwners.match_loc matched).1]; exact nonread)
  exact stores_unfrozen I.S (under l hl) stores

/-- A write or a consumption of the event is at no state of a statement on a
read-only handle. -/
theorem writable {sa : SAccess Ty} (h : sa ∈ accs d pre e) (nonread : sa.kind ≠ .read) :
    ∀ l ∈ sa.locs, ∀ x, l.root = .state x → d.b.readsOnly d.R.tc x = false := by
  have states := I.states
  unfold readOnlyStatesKept at states
  have static := nodeAccesses_all (kw := oneRead) (q := fun acc => acc.kind == .read || acc.locs.all fun l =>
    match l.root with
    | .state x => !d.context.body.readsOnly d.context.tc x
    | _ => true) (fun _ => rfl) d.nodeAtRow states (by
      intro s e h
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
  obtain ⟨sb, hb, kind, locs, _⟩ := nodeAccesses_listed d.context d.input d.node.evs sa (I.listed h)
  have one := List.all_eq_true.mp static sb hb
  rw [← kind] at nonread
  simp only [Bool.or_eq_true, beq_iff_eq, nonread, false_or] at one
  intro l hl x root
  rw [← locs] at hl
  have here := List.all_eq_true.mp one l hl
  simp only [root, Bool.not_eq_true'] at here
  exact here

/-- An access made since the boundary, where the cut is after the accesses
`left` of the event, is one of them. -/
theorem since {left right : List (SAccess Ty)} {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {i : Nat} {s : SAccess Ty}
    (low : (RowEvent.accesses I.acc₁).length ≤ i) (high : i < d.made)
    (at_ : (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s) : s ∈ left := by
  rw [I.count₁] at low
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le low
  have lt : n < left.length := by omega
  have small : n < (accs d pre e).length := by
    rw [eq, List.length_append]
    omega
  rw [node_at I.split small, eq, List.getElem?_append_left lt] at at_
  exact List.mem_of_getElem? at_

/-- What the reads of the binding a captured value is of ask: none of them
comes after an access that consumed a place of that binding. -/
theorem captured {A B : List (SAccess Ty)} (eq : evAccesses oneRead d.context (d.after pre) 0 e = A ++ B)
    {p : RPlace Ty} (hp : p ∈ e.places) (later : ∀ sb ∈ resolveAccesses oneRead d.context (d.after pre) p, sb ∈ B)
    {sa : SAccess Ty} (first : sa ∈ A) (consumes : sa.kind = .consume) {x : String}
    (hit : (sa.locs.any fun l => l.root == .binding x) = true) : ¬ Captured d.context p x := by
  rintro ⟨s, hs, i, hi, y, found, rfl⟩
  have names := RowOwners.evs_check _ I.named d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split
  have kept := (Bool.and_eq_true_iff.mp names).2
  have kept : readsKept (e.captures.filterMap fun i => (d.b.syms.find? (·.1 == i)).map (·.2))
      (evAccesses oneRead d.context (d.after pre) 0 e) = true := kept
  rw [eq] at kept
  have found' : d.b.syms.find? (·.1 == i) = some y := found
  have named : stepsTyped d.context.tc d.context.body p = true :=
    (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) I.mem).2.1 p hp
  have written : ∀ k, s ≠ .keys k := by
    rintro k rfl
    obtain ⟨_, steps⟩ := slot_path_typed named (List.any_eq_true.mpr ⟨_, hs, rfl⟩)
    obtain ⟨n, lt, at_⟩ := List.getElem_of_mem hs
    have here := steps n lt
    have get : p.steps[n]? = some (.keys k) := by rw [List.getElem?_eq_getElem lt, at_]
    cases ty : d.context.body.placeTy d.context.tc (p.take n) <;> simp [slotStepTyped, ty, get] at here
  obtain ⟨sb, mem, reads, bound⟩ := symbol_read (kw := oneRead) (c := d.context) (a := d.after pre) hs written hi found
  refine readsKept_split kept first consumes hit (List.mem_filterMap.mpr ⟨i, ?_, by simp only [found', Option.map_some]⟩)
    (later sb mem) reads bound
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨p, List.mem_append_left _ hp, List.mem_flatMap.mpr ⟨s, hs, hi⟩⟩)

end Inside

/-! ## A place that can still be used -/

omit [DecidableEq Ty] in
/-- A reference a map's key in a named place is read through holds a value
before the event, so it is valid there. -/
theorem named_keys {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (inv : RowOwners.RInv c a) (named : Named c a p) :
    ∀ x, KeyRef c p x → FirstEvent.Valid a.holders x := by
  rintro x ⟨i, hi, var, holder⟩
  have ref := (RowTail.holder_some holder).1
  obtain ⟨y, found, rfl⟩ := Option.map_eq_some_iff.mp var
  have readable := named.syms _ (written_sub hi) i (by simp [StepR.syms]) y found
  unfold AState.readable at readable
  rcases Bool.or_eq_true_iff.mp readable with alive | valid
  · have own := inv.own _ (List.contains_iff_mem.mp alive)
    obtain ⟨t, decl⟩ := own_decl own
    simp [Body.isRef, decl] at ref
  · obtain ⟨g, found', ok⟩ := any_witness valid
    exact ⟨g, found', Option.isNone_iff_eq_none.mp ok⟩

/-- What the accesses of the place `p` read is as the boundary before the event
left it, but for the bindings `left`, which are dead in the state `b` that
judges `p`, and the places `K`, which hold no value. -/
structure Usable (I : Inside d pre post e) (b : AState Ty) (gone left : List String) (K : List Place) (p : RPlace Ty) :
    Prop where
  operands : Operands d.context (d.after pre) b gone
  dead : ∀ y ∈ left, y ∉ b.live
  carries : Carries d I.s₁ d.store left K
  ready : FirstEvent.Ready d.context b p
  keys : ∀ x, KeyRef d.context p x → FirstEvent.Valid b.holders x
  named : Named d.context (d.after pre) p
  parts : namesPart p = false
  captured : CapturesLeft d (d.after pre) left K p

namespace Usable
variable {I : Inside d pre post e} {b : AState Ty} {gone left : List String} {K : List Place} {p : RPlace Ty}
  (U : Usable I b gone left K p)
include U

theorem no_state : ∀ z, p.root ≠ .state z := by
  intro z hz
  rcases U.named.root with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rw [hx] at hz <;> cases hz

/-- Each reference variable the reads of the place go through is valid at the
boundary. -/
theorem valid (x : String) (through : Through d.context p x) : FirstEvent.Valid (d.after pre).holders x := by
  rcases through with holder | key
  · exact U.operands.restricts.valid x (U.ready.1 x holder)
  · exact U.operands.restricts.valid x (U.keys x key)

/-- The locations of the bytes of a key the place names. -/
theorem key_placed {k : String} (ref : KeyRef d.context p k) {l : Loc Ty}
    (hl : l ∈ resolve (d.after pre) (keyPlace k)) : Placed d.context left l := by
  have through := ref.holder
  exact U.operands.placed (p := keyPlace k) (q := keyPlace k) I.good U.dead (key_ready through (U.keys k ref))
    (fun z => by simp [keyPlace]) (fun none_ => by rw [through] at none_; cases none_) rfl rfl hl

/-- Each read of the resolution of the place is of a place that is there, and
that the strand may read. The places emptied are not above the one read
(`beside`), of a key's byte neither (`byte`). -/
theorem resolved {sa : SAccess Ty} (mem : sa ∈ resolveAccesses d.widths d.context (d.after pre) p)
    (under : ∀ l ∈ sa.locs, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {acc : Access}
    {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc sa = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc sa = true) (beside : ¬ KeyByte sa → ∀ g ∈ K, g.covers acc.place = false)
    (byte : ∀ k z, KeyRef d.context p k → RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store
      (RowEdit.writtenTy d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
        (boundSoFar d.f.act d.events) (boundSelectors d.f.act d.events) (keyPlace k)) d.f.act
      (boundSoFar d.f.act d.events) (keyPlace k) = some z →
      acc.place ∈ z.places → sa.locs = resolve (d.after pre) (keyPlace k) → ∀ g ∈ K, g.covers acc.place = false) :
    There d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place ∧
      acc.admitted d.st.reach.holding = true := by
  have kind := (RowOwners.match_loc matched).1
  have locs : ¬ KeyByte sa →
      RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = true ∨
        acc.place.root.isFrozen = true ∨ Stands d left acc.place := by
    intro byte
    have named : acc.kind ≠ .read ∨ (∃ p, sa.place = some p) ∨ ∃ x, sa.locs = [bindingLoc x] := by
      rcases resolve_reads mem byte with ⟨x, locs, _⟩ | ⟨_, _, _, eq, _⟩
      · exact .inr (.inr ⟨x, locs⟩)
      · exact .inr (.inl ⟨_, by rw [eq]; rfl⟩)
    rcases access_stored (c := d.context) matched held named with len | inside | ⟨l, hl, stores⟩
    · exact .inl len
    · exact .inr (.inl inside)
    · refine .inr (.inr ?_)
      exact ⟨l, U.operands.reads_placed I.good U.dead U.ready U.no_state U.named.direct
        (fun x cap => (U.captured x cap).2.1) mem byte hl, _, under l hl, stores⟩
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc matched
  have typed : ∀ k, KeyRef d.context p k → KeyTyped d.context k :=
    fun k ⟨i, step, var, _⟩ => U.named.keyed i (written_sub step) k var
  have there := resolved_there (c := d.context) (rt := d.R.rootTy d.st.frames d.store) (gone := K) (law d)
    (fun byte => ground_at I.transfers I.ordinary I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured
      (beside byte) (locs byte))
    (fun k base es ref fresh sel within same => selected_there I.path₁ I.S I.B U.carries (typed k ref)
      (U.valid k (.inr ref)) sel within (byte k (.elems base es) ref fresh within same)
      (U.key_placed ref (same ▸ hl)) (under l hl) conc)
    (roots_exist d) U.parts U.named.direct U.named.root
    (fun ls m w eq _ => beside (by rintro ⟨_, _, _, h⟩; rw [eq] at h; cases h)) mem matched held
  exact ⟨there, read_admitted I.ordinary I.path₁ I.S I.B U.carries.refs U.valid there.1
    (kind.trans (resolveAccesses_read mem))⟩

/-- What an access of the place itself matches. -/
theorem located {l : Loc Ty} (hl : l ∈ resolve (d.after pre) p) (plain : holderOf d.context p = none → .deref ∉ p.steps) :
    Placed d.context left l :=
  U.operands.placed I.good U.dead U.ready U.no_state plain rfl rfl hl

omit U in
/-- An access of the place itself goes through a referent step only from a
reference variable. -/
theorem plain {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead} {acc : Access}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) (through : holderOf d.context p = none) : .deref ∉ p.steps := by
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    have := RowTail.fresh_noDeref fresh
    rwa [written_none through] at this
  · cases held

/-- An access of the place itself is of a place that is there, whose value is
an owned one and fits the type written. -/
theorem itself {kind : AccessKind} {mark : Bool} {key : Option KeyRead}
    (under : ∀ l ∈ resolve (d.after pre) p, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row (kind != .read) l = true)
    {acc : Access} {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc
      ⟨kind, resolve (d.after pre) p, mark, some p, key⟩ = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, resolve (d.after pre) p, mark, some p, key⟩ = true) (beside : ∀ g ∈ K, g.covers acc.place = false) :
    (OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place.root ∧
      d.store.placeExists acc.place = true ∧ d.store.holds acc.place = true) ∧
      (∃ w, d.store.get? acc.place = some (.owned w)) ∧
      ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, d.b.placeTy d.R.tc p = some t →
        holdsFitExcept d.R.tc d.store t acc.place K = true) := by
  have locs : RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = true ∨
      acc.place.root.isFrozen = true ∨ Stands d left acc.place := by
    rcases access_stored (c := d.context) matched held (.inr (.inl ⟨p, rfl⟩)) with len | inside | ⟨l, hl, stores⟩
    · exact .inl len
    · exact .inr (.inl inside)
    · refine .inr (.inr ?_)
      exact ⟨l, U.located hl (plain held), _, under l hl, stores⟩
  exact place_itself (c := d.context) (rt := d.R.rootTy d.st.frames d.store) (gone := K) (law d)
    (ground_at I.transfers I.ordinary I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured beside
      locs) (roots_exist d) beside U.parts U.named.root held

/-- The strand may write or consume the place itself, where the row covers it
and no location of it is a read-only state. -/
theorem writes {kind : AccessKind} {mark : Bool} {key : Option KeyRead} (nonread : kind ≠ .read)
    (under : ∀ l ∈ resolve (d.after pre) p, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true)
    (kept : ∀ l ∈ resolve (d.after pre) p, ∀ x, l.root = .state x → d.b.readsOnly d.R.tc x = false)
    {acc : Access} {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc
      ⟨kind, resolve (d.after pre) p, mark, some p, key⟩ = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, resolve (d.after pre) p, mark, some p, key⟩ = true)
    (origin : OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place.root) :
    acc.admitted d.st.writes = true := by
  have same : acc.kind = kind := (RowOwners.match_loc matched).1
  obtain ⟨l, hl, stores⟩ := match_stored matched (by rw [same]; exact nonread)
  exact write_admitted I.ordinary I.path₁ I.S I.B U.carries.refs I.states I.headers
    (fun x hx => U.valid x (.inl hx)) origin kept (U.located hl (plain held)).2 (under l hl) stores

/-- A read of the place's resolution goes on. -/
theorem resolves {sa : SAccess Ty} (mem : sa ∈ resolveAccesses d.widths d.context (d.after pre) p)
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa)
    (beside : ¬ KeyByte sa → ∀ g ∈ K, g.covers acc.place = false)
    (byte : ∀ k z, KeyRef d.context p k → RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store
      (RowEdit.writtenTy d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
        (boundSoFar d.f.act d.events) (boundSelectors d.f.act d.events) (keyPlace k)) d.f.act
      (boundSoFar d.f.act d.events) (keyPlace k) = some z →
      acc.place ∈ z.places → sa.locs = resolve (d.after pre) (keyPlace k) → ∀ g ∈ K, g.covers acc.place = false) :
    GoesOn d acc := by
  have kind : acc.kind = .read := (RowOwners.match_loc T.matched).1.trans (resolveAccesses_read mem)
  obtain ⟨⟨_, there, holds⟩, may⟩ := U.resolved mem (I.under inside) T.matched T.held beside byte
  exact advance T.starts T.plain there (fun _ => holds) (fun _ => may) (fun no => absurd kind no)
    fun w => absurd (kind.symm.trans w) (by simp)

/-- The read or the consumption of the place itself goes on. -/
theorem takes {kind : AccessKind} {mark : Bool} {key : Option KeyRead} (nw : kind ≠ .write)
    (inside : (⟨kind, resolve (d.after pre) p, mark, some p, key⟩ : SAccess Ty) ∈ accs d pre e) {acc : Access}
    {value : Option Held} (T : Tries d acc value ⟨kind, resolve (d.after pre) p, mark, some p, key⟩)
    (beside : ∀ g ∈ K, g.covers acc.place = false) : GoesOn d acc := by
  have same : acc.kind = kind := (RowOwners.match_loc T.matched).1
  obtain ⟨⟨origin, there, holds⟩, _⟩ := U.itself (I.under inside) T.matched T.held beside
  refine advance T.starts T.plain there (fun _ => holds) (fun rd => ?_) (fun nr => ?_) fun w => absurd (same.symm.trans w) nw
  · exact read_admitted I.ordinary I.path₁ I.S I.B U.carries.refs U.valid origin.origin rd
  · rw [same] at nr
    have write : (kind != .read) = true := by simpa using nr
    have under := I.under inside
    simp only [write] at under
    exact U.writes nr under (I.writable inside nr) T.matched T.held origin

end Usable

/-- A place judged where every access made is a read is as the boundary left
it. -/
theorem bare_usable (I : Inside d pre post e) {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) {p : RPlace Ty} (ready : FirstEvent.Ready d.context (d.after pre) p)
    (parts : namesPart p = false) (named : Named d.context (d.after pre) p) : Usable I (d.after pre) [] [] [] p := by
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  have roots := roots_since (gone := []) (N := d.made) I.path₁ (fun i s low high at_ nonread =>
    absurd (reads s (I.since eq count low high at_)) nonread) d.path le (Nat.le_refl _)
  refine ⟨.start I.inv I.good.liveNodup, by simp, .of_roots (by simp) (d.acts.trans (d.cut I.path₁).acts.symm) roots,
    ready, named_keys I.inv named, named, parts, ?_⟩
  rintro x ⟨s, hs, i, hi, y, found, rfl⟩
  exact ⟨named.syms s hs i hi y found, by simp, by simp⟩

/-- A write of a whole binding goes on. -/
theorem bound_goes (I : Inside d pre post e) {acc : Access} {value : Option Held} {sa : SAccess Ty}
    (T : Tries d acc value sa) (write : sa.kind = .write) {x : String} (locs : sa.locs = [bindingLoc x]) :
    GoesOn d acc :=
  RowPart.binding_defined (d.active I.transfers) T.starts T.plain (at_binding T.matched locs)
    fun nw => absurd ((RowOwners.match_loc T.matched).1.trans write) nw

/-! ## The operands of an event -/

section Operand
variable {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty}

omit [DecidableEq Ty] in
/-- An operand's own access comes after the reads of its resolution. -/
theorem operand_access {x : Arg Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (eq : RowTail.argAccesses kw c a x = left ++ sa :: right) : (∀ s ∈ left, s.kind = .read) ∧
      ∃ p, FirstEvent.argPlace x = some p ∧ (sa ∈ resolveAccesses kw c a p ∨
        ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a p, false, some p, none⟩) := by
  have one : ∀ {p : RPlace Ty} {kind : AccessKind}, kind ≠ .write →
      resolveAccesses kw c a p ++ [⟨kind, resolve a p, false, some p, none⟩] = left ++ sa :: right →
      (∀ s ∈ left, s.kind = .read) ∧ (sa ∈ resolveAccesses kw c a p ∨
        ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a p, false, some p, none⟩) := by
    intro p kind nw eq
    rcases split_append _ _ eq with ⟨r, eq⟩ | ⟨l, eq, rest⟩
    · exact ⟨fun s hs => resolveAccesses_read (eq ▸ List.mem_append_left _ hs), .inl (by rw [eq]; simp)⟩
    · cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at rest
        rw [List.append_nil] at eq
        exact ⟨fun s hs => resolveAccesses_read (eq ▸ hs), .inr ⟨kind, nw, rest.1.symm⟩⟩
      | cons y l => simp at rest
  cases x with
  | ref p =>
    have eq : resolveAccesses kw c a p = left ++ sa :: right := eq
    exact ⟨fun s hs => resolveAccesses_read (eq ▸ List.mem_append_left _ hs), p, rfl, .inl (by rw [eq]; simp)⟩
  | own l =>
    cases l with
    | lit v => simp [RowTail.argAccesses, leafAccesses] at eq
    | use p m =>
      cases m with
      | bare =>
        have eq : resolveAccesses kw c a p ++ valueRead kw c a p = left ++ sa :: right := eq
        rcases valueRead_cases kw c a p with none_ | read
        · rw [none_, List.append_nil] at eq
          exact ⟨fun s hs => resolveAccesses_read (eq ▸ List.mem_append_left _ hs), p, rfl, .inl (by rw [eq]; simp)⟩
        · rw [read] at eq
          obtain ⟨reads, at_⟩ := one (kind := .read) (by simp) eq
          exact ⟨reads, p, rfl, at_⟩
      | move =>
        obtain ⟨reads, at_⟩ := one (kind := .consume) (by simp) eq
        exact ⟨reads, p, rfl, at_⟩

omit [DecidableEq Ty] in
/-- The operand that makes an access, and the accesses of the operands before
it. -/
theorem attempted_operand {xs : List (Arg Ty)} {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (inside : xs.flatMap (RowTail.argAccesses kw c a) = left ++ sa :: right) :
    ∃ l x r left' p, xs = l ++ x :: r ∧ left = l.flatMap (RowTail.argAccesses kw c a) ++ left' ∧
      (∀ s ∈ left', s.kind = .read) ∧ FirstEvent.argPlace x = some p ∧ (sa ∈ resolveAccesses kw c a p ∨
        ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a p, false, some p, none⟩) := by
  obtain ⟨l, x, r, left', right', hx, one, len⟩ := flatMap_at _ xs left.length sa (by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  have before : left = l.flatMap (RowTail.argAccesses kw c a) ++ left' := by
    have whole := inside
    rw [hx, List.flatMap_append, List.flatMap_cons, one, List.append_assoc, ← List.append_assoc] at whole
    exact (List.append_inj_left whole (by rw [List.length_append]; omega)).symm
  obtain ⟨reads, p, hp, at_⟩ := operand_access one
  exact ⟨l, x, r, left', p, hx, before, reads, hp, at_⟩

omit [DecidableEq Ty] in
/-- An operand makes the reads of its place's resolution. -/
theorem argument_reads {x : Arg Ty} {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) {sa : SAccess Ty}
    (mem : sa ∈ resolveAccesses kw c a p) : sa ∈ RowTail.argAccesses kw c a x := by
  cases x with
  | ref q =>
    obtain rfl := Option.some.inj hp
    exact mem
  | own u =>
    cases u with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      cases m <;> exact List.mem_append_left _ mem

/-- What the state before an accepted operand gives of its place. -/
theorem operand_ready {b : AState Ty} {x : Arg Ty} (clean : (FirstEvent.argStep c (b, []) x).2 = []) {p : RPlace Ty}
    (hp : FirstEvent.argPlace x = some p) : FirstEvent.Ready c b p ∧ namesPart p = false := by
  cases x with
  | own l =>
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      obtain ⟨ready, parts, _⟩ := ((leaf_used (c := c) (b, []) (.use q m)).2 clean).2
      exact ⟨ready, parts⟩
  | ref q =>
    obtain rfl := Option.some.inj hp
    obtain ⟨_, ready⟩ := (FirstEvent.argument c (b, []) (.ref q)).2 clean
    have none_ : formationRejection c b q = none := by
      simpa using (List.append_eq_nil_iff.mp clean).2
    exact ⟨ready q rfl, (RowPrefixReferencesProof.formation_checks none_).1⟩

/-- An accepted operand's keys are read through valid references. -/
theorem operand_keys {z : FirstEvent.Acc Ty} {x : Arg Ty} (clean : (FirstEvent.argStep c z x).2 = []) {p : RPlace Ty}
    (hp : FirstEvent.argPlace x = some p) : ∀ y, KeyRef c p y → FirstEvent.Valid z.1.holders y := by
  cases x with
  | own l =>
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      have judged : (useLeaf c z.1 (.use q m)).2 = [] := (List.append_eq_nil_iff.mp clean).2
      cases ok : accessRejection c z.1 q with
      | some r => simp [useLeaf, ok] at judged
      | none => exact access_keys ok
  | ref q =>
    obtain rfl := Option.some.inj hp
    have none_ : formationRejection c z.1 q = none := by
      simpa using (List.append_eq_nil_iff.mp clean).2
    exact formation_keys none_

/-- The same of each argument of an accepted call, in the state before them. -/
theorem args_keys {args : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : Option String}
    (h : (callStep c a args ws dest).2 = []) :
    ∀ x ∈ args, ∀ p, FirstEvent.argPlace x = some p → ∀ y, KeyRef c p y → FirstEvent.Valid a.holders y := by
  refine (operands (fun a x => ∀ p, FirstEvent.argPlace x = some p → ∀ y, KeyRef c p y → FirstEvent.Valid a.holders y)
    (fun r all p hp y ref => r.valid y (all p hp y ref)) (FirstEvent.argStep c) (fun z x =>
      ⟨(FirstEvent.argument c z x).1, fun h => ⟨((FirstEvent.argument c z x).2 h).1, fun p hp => operand_keys h hp⟩⟩)
    args (a, []) ?_).2
  unfold callStep at h
  cases dest <;> exact (List.append_eq_nil_iff.mp h).1

end Operand

/-- What an operand takes, one of its accesses consumes. -/
theorem taken_access {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {l : List (Arg Ty)} {y : String}
    (taken : y ∈ l.flatMap (takes c)) : ∃ sa ∈ l.flatMap (RowTail.argAccesses kw c a), sa.kind = .consume ∧
      Strikes sa y := by
  obtain ⟨z, hz, taken⟩ := List.mem_flatMap.mp taken
  cases z with
  | ref q => cases taken
  | own u =>
    cases u with
    | lit v => cases taken
    | use q m =>
      cases m with
      | bare => cases taken
      | move =>
        have own : ownRoot c q = some y := by simpa [takes] using taken
        obtain ⟨root, _, plain⟩ := RowTail.ownRoot_some own
        exact ⟨⟨.consume, resolve a q, false, some q, none⟩, List.mem_flatMap.mpr ⟨_, hz,
          List.mem_append_right _ (List.mem_singleton_self _)⟩, rfl, q, RowEditEvents.resolve_own own, root, plain⟩

/-- An operand judged after others is as the boundary left it, but for the
bindings those took. -/
theorem operand_usable (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : xs = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left')
    (reads : ∀ s ∈ left', s.kind = .read) {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) :
    ∃ b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [] p := by
  have rooted : ∀ y ∈ xs, Rooted y := by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  have within : ∀ y ∈ l, y ∈ xs := fun y hy => by rw [hx]; exact List.mem_append_left _ hy
  have mem : p ∈ e.places := places x (by rw [hx]; simp) p hp
  rw [hx] at clean
  obtain ⟨b, O, accepted, owns⟩ := operands_at l (.start I.inv I.good.liveNodup) (fun y hy => rooted y (within y hy)) clean
  rw [List.nil_append] at O
  obtain ⟨ready, parts⟩ := operand_ready accepted hp
  have keys := operand_keys accepted hp
  have named := I.typed.2 p mem
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  have roots := roots_since (gone := l.flatMap (takes d.context)) (N := d.made) I.path₁ (fun i s low high at_ nonread => by
    have hs := I.since eq count low high at_
    rw [before] at hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns y hy)
      exact ⟨z, List.mem_flatMap.mpr ⟨y, hy, taken⟩, strikes⟩
    · exact absurd (reads s hs) nonread) d.path le (Nat.le_refl _)
  have plain : ∀ y ∈ l.flatMap (takes d.context), d.b.isRef y = false := by
    intro y hy
    obtain ⟨t, decl⟩ := own_decl (O.dead y hy).1
    have decl : d.b.decl? y = some (t, .own) := decl
    simp [Body.isRef, decl]
  refine ⟨b, O, fun y hy => (O.dead y hy).2, .of_roots plain (d.acts.trans (d.cut I.path₁).acts.symm) roots, ready, keys,
    named, parts, fun y cap => ⟨?_, fun taken => ?_, by simp⟩⟩
  · obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
    exact named.syms s hs i hi z found
  · have one : (evAccesses oneRead d.context (d.after pre) 0 e) =
        l.flatMap (RowTail.argAccesses oneRead d.context (d.after pre)) ++
          ((x :: r).flatMap (RowTail.argAccesses oneRead d.context (d.after pre)) ++ rest oneRead 0) := by
      rw [made, hx, List.flatMap_append, List.append_assoc]
    have later : ∀ sb ∈ resolveAccesses oneRead d.context (d.after pre) p, sb ∈
        (x :: r).flatMap (RowTail.argAccesses oneRead d.context (d.after pre)) ++ rest oneRead 0 := by
      intro sb hsb
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, List.mem_cons_self, argument_reads hp hsb⟩)
    obtain ⟨sb, sits, consumes, strikes⟩ := taken_access (kw := oneRead) (a := d.after pre) taken
    exact I.captured one mem later sits consumes strikes.hit cap

/-- Each access of an event's operands goes on. -/
theorem operands_go (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right right' : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (inside : xs.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right')
    {acc : Access} {value : Option Held} (T : Tries d acc value sa) : GoesOn d acc := by
  obtain ⟨l, x, r, left', p, hx, before, reads, hp, at_⟩ := attempted_operand inside
  obtain ⟨b, U⟩ := operand_usable I made clean places eq count hx before reads hp
  have mem : sa ∈ accs d pre e := by rw [eq]; simp
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T (fun _ => by simp) (by simp)
  · exact U.takes nw mem T (by simp)

end EventCut
end Kernel
