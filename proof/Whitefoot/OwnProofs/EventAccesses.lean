module

public import Whitefoot.OwnProofs.EntryWrites
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.EventPlaces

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

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The accesses of the event `e` after the events `pre`. -/
abbrev accs (d : RowPart C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) : List (SAccess Ty) :=
  evAccesses d.widths d.context (d.after pre) pre.length e

/-- What the proofs on the accesses of an event `e` read of the row: the
premises of the statement, and the row's cut at the boundary before `e`. -/
structure Inside (d : RowPart C P Ty) (pre post : List (Ev Ty)) (e : Ev Ty) where
  headers : d.R.HeadersMatchTheirStatements
  named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true
  states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true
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
  marked : acc.claim = true → sa.isWord = true
  matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act [acc.place] acc sa = true
  held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
    acc sa = true
  stores : value.all (fun v => (nodeWriteAt d.widths d.context (rowStoreBefore d.R.code d.m d.st d.f)
    (RowEvent.accesses d.events) 0 0 d.input d.node.evs d.made).any (·.stores d.R.tc v)) = true

/-- An access of storage is no claim. -/
theorem Tries.plain {d : RowPart C P Ty} {acc : Access} {value : Option Held} {sa : SAccess Ty}
    (T : Tries d acc value sa) (storage : sa.isWord = false) : acc.claim = false :=
  unclaimed T.marked storage

/-- The row goes on past the access it attempts. -/
abbrev GoesOn (d : RowPart C P Ty) (acc : Access) : Prop :=
  ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t

variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-- The same for another cut of the row. -/
def Inside.recut (I : Inside d pre post e) {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    Inside (d.cut path) pre post e where
  headers := I.headers
  named := I.named
  states := I.states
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

namespace Inside
variable (I : Inside d pre post e)
include I

theorem inside : pre <+: d.node.evs := ⟨e :: post, I.split.symm⟩

theorem mem : e ∈ d.node.evs := by rw [I.split]; simp

theorem count₁ : (RowEvent.accesses I.acc₁).length = (nodeAccesses d.widths d.context d.input pre).length := I.at_.2

theorem inv : RowOwners.RInv d.context (d.after pre) := d.inv I.inside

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

/-- What the judgment says of the event. -/
theorem judged : EventJudged d.context (d.after pre) e :=
  EventJudged.of_node d.reached.1.1 d.reached.1.2.1 d.reached.1.2.2.1 d.reached.1.2.2.2.1
    d.reached.1.2.2.2.2.2.2.2.2.1 I.named d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split

end Inside

/-! ## A place that can still be used -/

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
  named : DirectNamed d.context (d.after pre) p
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

/-- What an access of the place itself matches. -/
theorem located {l : Loc Ty} (hl : l ∈ resolve (d.after pre) p) (plain : holderOf d.context p = none → .deref ∉ p.steps) :
    Placed d.context left l :=
  U.operands.placed I.good U.dead U.ready U.no_state plain rfl rfl hl

/-- Each read of the resolution of the place is of a place that is there, and
that the strand may read. The places emptied are not above the one read
(`beside`), of a key's byte neither (`byte`). -/
theorem resolved {sa : SAccess Ty} (mem : sa ∈ directAccesses d.widths d.context (d.after pre) p)
    (under : ∀ l ∈ sa.locs, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {acc : Access}
    {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc sa = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc sa = true) (beside : ¬ KeyByte sa → ∀ g ∈ K, g.covers acc.place = false)
    (byte : ∀ k z, KeyRef d.context p k → RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store
      (d.R.rootTy d.st.frames d.store) d.f.act (boundSoFar d.f.act d.events) (keyPlace k) = some z →
      acc.place ∈ z.places → sa.locs = resolve (d.after pre) (keyPlace k) → ∀ g ∈ K, g.covers acc.place = false) :
    There d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place ∧
      acc.admitted d.st.reach.holding = true := by
  have kind := (matched_kind matched).1
  have locs : ¬ KeyByte sa →
      RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = true ∨ Stands d left acc.place := by
    intro byte
    have named : acc.kind ≠ .read ∨ (∃ p, sa.place = some p) ∨ ∃ x, sa.locs = [bindingLoc x] := by
      rcases resolve_reads mem byte with ⟨x, locs, _⟩ | ⟨_, _, _, eq, _⟩
      · exact .inr (.inr ⟨x, locs⟩)
      · exact .inr (.inl ⟨_, by rw [eq]; rfl⟩)
    rcases access_stored (c := d.context) matched held (OffWord.resolve sa (OffsetReads.direct mem)) named with len | ⟨l, hl, stores⟩
    · exact .inl len
    · exact .inr ⟨l, U.operands.reads_placed I.good U.dead U.ready U.no_state U.named.direct
        (fun x cap => (U.captured x cap).2.1) mem byte hl, _, under l hl, stores⟩
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc matched (OffWord.resolve sa (OffsetReads.direct mem))
  have typed : ∀ k, KeyRef d.context p k → KeyTyped d.context k :=
    fun k ⟨i, step, var, _⟩ => U.named.keyed i (written_sub step) k var
  have there := resolved_there (c := d.context) (rt := d.R.rootTy d.st.frames d.store) (gone := K) (law d)
    (fun byte => ground_at I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured
      (beside byte) (locs byte))
    (fun k base es ref fresh sel within same => selected_there I.path₁ I.S I.B U.carries (typed k ref)
      (U.valid k (.inr ref)) sel within (byte k (.elems base es) ref fresh within same)
      (U.key_placed ref (same ▸ hl)) (under l hl) conc)
    (roots_exist d) U.parts U.named.direct U.named.root
    (fun ls m w eq _ => beside (by rintro ⟨_, _, _, h⟩; rw [eq] at h; cases h)) mem matched held
  exact ⟨there, read_admitted I.path₁ I.S I.B U.carries.refs U.valid there.1
    (kind.trans (resolveAccesses_read (OffsetReads.direct mem)))⟩

/-- Each byte of the range that the place forms as a map's key is there, and the
strand may read it, where no place emptied is above it. -/
theorem key_byte {i : Sym} {sp : Spell} {n : Nat} (slot : d.context.body.offset? i = some (p, sp))
    (range : p.formsRange = true)
    (under : ∀ l ∈ resolve (d.after pre) p, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row false l = true) {acc : Access}
    {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc (keyByte (d.after pre) i p n) = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc (keyByte (d.after pre) i p n) = true) (beside : ∀ g ∈ K, g.covers acc.place = false) :
    There d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place ∧
      acc.admitted d.st.reach.holding = true := by
  have kind := (matched_kind matched).1
  obtain ⟨_, _, fresh, within, _⟩ := direct_fresh (c := d.context) slot held
  have valid := fun x h => U.valid x (.inl h)
  have sibs := start_sibs I.path₁ I.B U.named.root U.carries.refs valid
  obtain ⟨t, typed⟩ := direct_address range sibs fresh
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc matched rfl
  have placed : Placed d.context left l := U.located hl (direct_plain slot held)
  have off : Off d left acc.place.root := by
    intro y gone root
    refine placed.1 y (matched_root (d := d.cut I.path₁) (u := d.store) (under l hl) conc root) ?_ gone
    obtain ⟨T, ty⟩ := RowFormedStep.PlaceAt.rooted (.inl (typed _ within))
    rw [root] at ty
    have decl := CutRow.own_of_type (d := d) (u := d.store) ty
    show d.b.isOwn y = true
    simp [Body.isOwn, decl]
  obtain ⟨H, free, ground⟩ := ground_direct I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured beside off
  have there := direct_key_there (law d) slot range sibs ground free U.parts U.named.root held
  exact ⟨⟨there.1.origin, there.2⟩, read_admitted I.path₁ I.S I.B U.carries.refs U.valid there.1.origin kind⟩

/-- A read of such a byte goes on. -/
theorem byte_goes {i : Sym} {sp : Spell} {n : Nat} (slot : d.context.body.offset? i = some (p, sp))
    (range : p.formsRange = true) (inside : keyByte (d.after pre) i p n ∈ accs d pre e) {acc : Access}
    {value : Option Held} (T : Tries d acc value (keyByte (d.after pre) i p n))
    (beside : ∀ g ∈ K, g.covers acc.place = false) : GoesOn d acc := by
  have kind : acc.kind = .read := (matched_kind T.matched).1
  obtain ⟨⟨_, there, holds⟩, may⟩ := U.key_byte slot range (I.under inside) T.matched T.held beside
  exact advance T.starts (T.plain rfl) there (fun _ => holds) (fun _ => may) (fun no => absurd kind no)
    fun w => absurd (kind.symm.trans w) (by simp)

omit U in
/-- An access of the place itself goes through a referent step only from a
reference variable. -/
theorem plain {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option (Subject Ty)} {acc : Access}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) (through : holderOf d.context p = none) : .deref ∉ p.steps := by
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    have := RowOperands.fresh_noDeref fresh
    rwa [written_none through] at this
  · cases held

/-- An access of the place itself is of a place that is there, whose value is
an owned one and fits the type written. -/
theorem itself {kind : AccessKind} {mark : Bool}
    (under : ∀ l ∈ resolve (d.after pre) p, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row (kind != .read) l = true)
    {acc : Access} {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc
      ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ = true) (beside : ∀ g ∈ K, g.covers acc.place = false) :
    (OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place.root ∧
      d.store.placeExists acc.place = true ∧ d.store.holds acc.place = true) ∧
      (∃ w, d.store.get? acc.place = some (.owned w)) ∧
      ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, d.b.placeTy d.R.tc p = some t →
        holdsFitExcept d.R.tc d.store t acc.place K = true) := by
  have locs : RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = true ∨
      Stands d left acc.place := by
    rcases access_stored (c := d.context) matched held rfl (.inr (.inl ⟨p, rfl⟩)) with len | ⟨l, hl, stores⟩
    · exact .inl len
    · exact .inr ⟨l, U.located hl (plain held), _, under l hl, stores⟩
  exact place_itself (c := d.context) (rt := d.R.rootTy d.st.frames d.store) (gone := K) (law d)
    (ground_at I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured beside
      locs) (roots_exist d) beside U.parts U.named.root held

/-- The strand may write or consume the place itself, where the row covers it
and no location of it is a read-only state. -/
theorem writes {kind : AccessKind} {mark : Bool} (nonread : kind ≠ .read)
    (under : ∀ l ∈ resolve (d.after pre) p, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true)
    (kept : ∀ l ∈ resolve (d.after pre) p, ∀ x, l.root = .state x → d.b.readsOnly d.R.tc x = false)
    {acc : Access} {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc
      ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ = true)
    (origin : OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) p acc.place.root) :
    acc.admitted d.st.writes = true := by
  have same : acc.kind = kind := (matched_kind matched).1
  obtain ⟨l, hl, stores⟩ := match_stored matched rfl (by rw [same]; exact nonread)
  exact write_admitted I.path₁ I.S I.B U.carries.refs I.states I.headers
    (fun x hx => U.valid x (.inl hx)) origin kept (U.located hl (plain held)).2 (under l hl) stores

/-- A read of the place's resolution goes on. -/
theorem resolves_direct {sa : SAccess Ty} (mem : sa ∈ directAccesses d.widths d.context (d.after pre) p)
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa)
    (beside : ¬ KeyByte sa → ∀ g ∈ K, g.covers acc.place = false)
    (byte : ∀ k z, KeyRef d.context p k → RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store
      (d.R.rootTy d.st.frames d.store) d.f.act (boundSoFar d.f.act d.events) (keyPlace k) = some z →
      acc.place ∈ z.places → sa.locs = resolve (d.after pre) (keyPlace k) → ∀ g ∈ K, g.covers acc.place = false) :
    GoesOn d acc := by
  have kind : acc.kind = .read := (matched_kind T.matched).1.trans (resolveAccesses_read (OffsetReads.direct mem))
  obtain ⟨⟨_, there, holds⟩, may⟩ := U.resolved mem (I.under inside) T.matched T.held beside byte
  exact advance T.starts (T.plain (OffWord.resolve sa (OffsetReads.direct mem))) there (fun _ => holds) (fun _ => may) (fun no => absurd kind no)
    fun w => absurd (kind.symm.trans w) (by simp)

/-- The read or the consumption of the place itself goes on. -/
theorem takes {kind : AccessKind} {mark : Bool} (nw : kind ≠ .write)
    (inside : (⟨kind, resolve (d.after pre) p, mark, some p, none⟩ : SAccess Ty) ∈ accs d pre e) {acc : Access}
    {value : Option Held} (T : Tries d acc value ⟨kind, resolve (d.after pre) p, mark, some p, none⟩)
    (beside : ∀ g ∈ K, g.covers acc.place = false) : GoesOn d acc := by
  have same : acc.kind = kind := (matched_kind T.matched).1
  obtain ⟨⟨origin, there, holds⟩, _⟩ := U.itself (I.under inside) T.matched T.held beside
  refine advance T.starts (T.plain rfl) there (fun _ => holds) (fun rd => ?_) (fun nr => ?_) fun w => absurd (same.symm.trans w) nw
  · exact read_admitted I.path₁ I.S I.B U.carries.refs U.valid origin.origin rd
  · rw [same] at nr
    have write : (kind != .read) = true := by simpa using nr
    have under := I.under inside
    simp only [write] at under
    exact U.writes nr under (I.writable inside nr) T.matched T.held origin

/-- Descend to the operand before applying the direct store facts.
The prefix of earlier consumptions and the holes in the store are unchanged. -/
theorem resolves {sa : SAccess Ty} (mem : sa ∈ resolveAccesses d.widths d.context (d.after pre) p)
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa)
    (beside : ∀ g ∈ K, g.covers acc.place = false)
    (inner : ∀ q ∈ p.innerPlaces d.b, Usable I b gone left K q) : GoesOn d acc := by
  obtain ⟨q, hq, names, _⟩ := (Names.resolves mem).source
  have V : Usable I b gone left K q := by
    rcases List.mem_cons.mp hq with eq | hq
    · exact eq.symm ▸ U
    · exact inner q hq
  cases names with
  | resolves direct => exact V.resolves_direct direct inside T (fun _ => beside) fun _ _ _ _ _ _ => beside
  | byte slot range eq =>
    subst sa
    exact V.byte_goes slot range inside T beside
  | itself kind mark nw eq =>
    subst sa
    exact V.takes nw inside T beside

omit U in
/-- At the same cut, all inner operands have the same earlier takes. -/
theorem nested {p : RPlace Ty} {b : AState Ty} {gone : List String}
    (outer : Usable I b gone gone [] p) (inner : InnerJudges d.context (d.after pre) b gone p)
    (q : RPlace Ty) (hq : q ∈ p.innerPlaces d.b) : Usable I b gone gone [] q := by
  obtain ⟨V, parts⟩ := inner q hq
  exact ⟨V.operands, outer.dead, outer.carries, V.ready, V.keys, V.named, parts,
    fun y cap => ⟨(V.captured y cap).1, (V.captured y cap).2, by simp⟩⟩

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
    ready, named_keys I.inv named, direct_named named, parts, ?_⟩
  rintro x ⟨s, hs, i, hi, y, found, rfl⟩
  exact ⟨named.syms s hs i hi y found, by simp, by simp⟩

/-- A write of a whole binding goes on. -/
theorem bound_goes (_I : Inside d pre post e) {acc : Access} {value : Option Held} {sa : SAccess Ty}
    (T : Tries d acc value sa) (write : sa.kind = .write) {x : String} (locs : sa.locs = [bindingLoc x]) :
    GoesOn d acc :=
  RowPart.binding_defined d.active T.starts (T.plain (matched_plain T.matched (by rw [locs]; simp)))
    (at_binding T.matched locs)
    fun nw => absurd ((matched_kind T.matched).1.trans write) nw

/-! ## The operands of an event -/

/-- An operand judged after others is as the boundary left it, but for the
bindings those took. -/
theorem operand_usable (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowOperands.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : xs = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left')
    (reads : ∀ s ∈ left', s.kind = .read) {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) :
    ∃ b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [] p ∧
      InnerJudges d.context (d.after pre) b (l.flatMap (takes d.context)) p := by
  obtain ⟨⟨b, J, inner⟩, parts, struck⟩ := I.judged.operand (lead := fun _ => []) (rest := rest) (fun kw k => made kw k) clean
    places hx hp d.widths
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  have roots := roots_since (gone := l.flatMap (takes d.context)) (N := d.made) I.path₁ (fun i s low high at_ nonread => by
    have hs := I.since eq count low high at_
    rw [before] at hs
    exact (struck.append (Struck.reads reads) s hs nonread).2) d.path le (Nat.le_refl _)
  exact ⟨b, ⟨J.operands, fun y hy => (J.operands.dead y hy).2,
    .of_roots (fun y hy => J.operands.plain hy) (d.acts.trans (d.cut I.path₁).acts.symm) roots, J.ready, J.keys, J.named, parts,
    fun y cap => ⟨(J.captured y cap).1, (J.captured y cap).2, by simp⟩⟩, inner⟩

/-- Each access of an event's operands goes on. -/
theorem operands_go (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowOperands.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right right' : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (inside : xs.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right')
    {acc : Access} {value : Option Held} (T : Tries d acc value sa) : GoesOn d acc := by
  obtain ⟨l, x, r, left', p, hx, before, reads, hp, at_⟩ := attempted_operand inside
  obtain ⟨b, U, inner⟩ := operand_usable I made clean places eq count hx before reads hp
  have mem : sa ∈ accs d pre e := by rw [eq]; simp
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T (by simp) (U.nested inner)
  · exact U.takes nw mem T (by simp)

/-- An access of a cell's word goes on where the store is the one the row
starts in: the word is there for as long as a handle of the cell is
(`WordsThere`). -/
theorem word_goes {acc : Access} {value : Option Held} {kind : AccessKind} {h : RPlace Ty} {claim : Bool}
    (T : Tries d acc value ⟨kind, [], false, none, some (.word h claim)⟩)
    (roots : ∀ R, d.store.root? R = d.m.store.root? R) : GoesOn d acc := by
  obtain ⟨_, _, kind_⟩ := matched_word T.matched rfl
  have held := T.held
  simp only [accessHeld, Option.all_some, wordHeld] at held
  split at held
  rotate_left
  · cases held
  rename_i q _
  split at held
  rotate_left
  · cases held
  rename_i o get
  obtain ⟨place, typed⟩ := Bool.and_eq_true_iff.mp held
  have place := eq_of_beq place
  obtain ⟨t, address, names⟩ := any_witness typed
  have types : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames d.m.store := by
    funext r
    cases r <;> simp only [SeqRun.rootTy, stackRootTy, roots]
  rw [types, RowOperands.addressTy_congr (roots q.root) rfl] at address
  rw [RowOperands.get_congr (roots q.root)] at get
  have there := d.reached.known.words d.running.1.2.2 d.running.2.1 d.st (List.mem_of_find?_eq_some d.running.2.2.1) q o t get address
    names
  rw [← roots] at there
  obtain ⟨v, here⟩ := Option.isSome_iff_exists.mp there
  have found : d.store.get? acc.place = some v := by
    rw [place]
    exact here
  have exist : d.store.placeExists acc.place = true := by
    rw [place]
    simp [Store.placeExists, Store.rootExists]
  have starts := T.starts
  show ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t
  generalize d.row = row at starts ⊢
  cases row with
  | read p k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have root : (p.redirectBy d.st.reach.redirect).root = .word o := congrArg Place.root place
    exact ⟨_, _, _, .read rfl (by simp [Access.defined, exist, Store.holds, found, Access.admitted, root]) found⟩
  | consume p k mark =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    simp at kind_
  | write p w next =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    simp at kind_
  | claim p u k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have root : (p.redirectBy d.st.reach.redirect).root = .word o := congrArg Place.root place
    have defined : ({ kind := .write, place := p.redirectBy d.st.reach.redirect, claim := true } : Access).defined d.store
        d.st.reach.writeHolding = true := by
      simp [Access.defined, exist, Access.admitted, root]
    cases new : u v with
    | none => exact ⟨_, _, _, .claim rfl defined found new rfl⟩
    | some w =>
      have put : d.store.put
          ({ kind := .write, place := p.redirectBy d.st.reach.redirect, claim := true } : Access).place (some w) =
            some (d.store.setRoot (.word o) (some w)) := by
        rw [place]
        exact Store.put_root _ _ _
      exact ⟨_, _, _, .claim rfl defined found new put⟩
  | outside why => cases starts
  | finish c => cases starts

/-- Reads alone leave every root as it was. -/
theorem reads_roots {left right : List (SAccess Ty)} {sa : SAccess Ty} (I : Inside d pre post e) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) (R : Root) : d.store.root? R = I.s₁.root? R := by
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  exact roots_since (gone := []) (N := d.made) I.path₁ (fun i s low high at_ nonread =>
    absurd (reads s (I.since eq count low high at_)) nonread) d.path le (Nat.le_refl _) R fun _ h => by cases h

/-- Before the first event of a node the store is the one the row starts in. -/
theorem entry_store (I : Inside d pre post e) (first : pre = []) : I.s₁ = d.m.store := by
  subst first
  have start : (Code.rowAt d.R.code d.f.point d.f.act).storeBefore d.st.reach d.f.point d.m.store 0 = some d.m.store :=
    (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act)
      (initial := d.m.store)).storeBefore (point := d.f.point)
  have here := I.path₁.storeBefore (point := d.f.point)
  have none_ : (RowEvent.accesses I.acc₁).length = 0 := I.count₁
  rw [none_] at here
  exact Option.some.inj (here.symm.trans start)

/-- An access that the row attempts goes on in each of these places. -/
theorem Tries.handles {left right : List (SAccess Ty)} {sa : SAccess Ty} {acc : Access} {value : Option Held}
    (T : Tries d acc value sa) (I : Inside d pre post e) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) :
    Handles d.widths d.context (d.after pre) e left sa (GoesOn d acc) where
  words := by
    rintro kind h claim rfl rfl quiet
    have first := Guards.decide_first (Guards.atomicsFormed_of_form d.reached.1.2.1 d.body) d.atNode I.split
    exact word_goes T fun R => (reads_roots I eq count quiet R).trans (by rw [entry_store I first])
  writes := by
    rintro ⟨write, _, locs⟩
    exact bound_goes I T write locs
  operands := fun _ _ _ made clean places inside => operands_go I made clean places eq count inside T
  resolves := by
    intro p ready parts named reads mem
    have U := bare_usable I eq count reads ready parts named
    exact U.resolves mem (by rw [eq]; simp) T (by simp) (U.nested (bare_inner U.operands named))
  takes := by
    rintro p kind mark nw ready parts named reads rfl
    exact (bare_usable I eq count reads ready parts named).takes nw (by rw [eq]; simp) T (by simp)

end EventCut
end Kernel
