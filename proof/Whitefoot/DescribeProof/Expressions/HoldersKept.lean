module

public import Whitefoot.OwnProofs.ExitRoots
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.RowKeySets
public import Whitefoot.OwnProofs.EventAccesses

/-!
# A reference an operand goes through is valid in the trace (part L8, #2033)

A row that evaluates the operands of an event has consumed the bindings that
the earlier ones took. The judgment leaves each reference variable a later
operand goes through valid in the state after those (`Operands`). This file
proves that the trace does too, at each cut of the row before the operand is
used up, and that the reference still selects what its binding is declared to
refer to (`KeptRef`, `operand_valid`, `bare_valid`).
`UpdateKept.lean` proves it of the arguments of an in-place update.

The boundary before the event has the reference valid in the trace
(`RowPart.Boundary`). What the accesses since took lies in the bindings
consumed. A place the reference selects, the base of its range and a key set
it was selected by lie in a binding of the activation only where a location
the analysis holds of the reference is rooted there (`holder_roots`), and the
state after the operands holds each such root live, so none of them is one
consumed (`apart_from`).
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## The roots a held reference has -/

section Roots
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}

/-- The base of a range that lies in the activation is under a location rooted
at the binding it lies in, as each element is (`RowHeldFit.local_root`). -/
theorem base_root {act : ActId} {s : Store} {val : Valuation} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    {b : RunBase} {x : String} (outside : passedRefsOutside s act = true) (resolved : Joins.Resolved l)
    (holds : locHolds tc val s act l ts base = true) (hb : base = some b)
    (hr : b.toPlace.root = .binding act x) : l.root = .binding x := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  rcases atRoot.2 b hb with under | ⟨base, es, elems, hp, _⟩
  · obtain ⟨p, hp, cover⟩ := under.reach
    have ok := ov_root_ok outside l.known.root p hp
    have e : b.toPlace.root = p.root := (ov_covers_iff.mp cover).1
    rw [← e, hr, Joins.known_root] at ok
    exact ExitHistory.RootOK.local ok
  · exfalso
    cases kroot : l.known.root with
    | binding y => rw [kroot] at elems; simp [rootSel] at elems
    | constant c => rw [kroot] at elems; simp [rootSel] at elems
    | state y =>
      rw [kroot] at elems
      simp only [rootSel] at elems
      split at elems <;> cases elems
    | refParam name =>
      rw [kroot] at elems
      cases get : s.root? (.binding act (entryName name)) with
      | none => simp [rootSel, get] at elems
      | some held =>
        cases held with
        | owned v => simp [rootSel, get] at elems
        | ref p ks => simp [rootSel, get] at elems
        | range c ps ks =>
          simp only [rootSel, get, Option.some.injEq, Sel.elems.injEq] at elems
          rw [← elems.1] at hp
          have h : passedOutside act (.binding act (entryName name), .range c ps ks) = true :=
            List.all_eq_true.mp outside _ (ov_root?_mem get)
          have hne : (act != act) = false := by simp
          simp only [passedOutside, ov_isEntryName, Bool.not_true, hne, Bool.false_or,
            Bool.and_eq_true] at h
          have out : outsideAct act c.toPlace = true :=
            List.all_eq_true.mp h.2 c.toPlace (by simp [Held.support, RefSupport.places, Held.base])
          unfold outsideAct at out
          rw [hp, hr] at out
          simp at out

end Roots

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-- At a boundary, a place that a valid reference selects, or that its
validity rests on, lies in a binding of the activation only where a location
the analysis holds of the reference is rooted there. -/
theorem holder_roots (S : CutRow.Standing d pre) {g : Holder Ty} (mem : g ∈ (d.after pre).holders)
    (valid : g.invalid = none) {held : Held} {ts : List Place}
    (stored : d.store.root? (.binding d.f.act g.name) = some held) (targets : held.targets = some ts) {q : Place}
    (hq : q ∈ ts ∨ q ∈ held.support.places) {x : String} (root : q.root = .binding d.f.act x) :
    (∃ l ∈ g.targets, l.root = .binding x) ∨ ∃ k ∈ g.dependencies, k.selector.root = .binding x := by
  have mem' : g ∈ (S.row.captures pre).input.holders := by rw [S.state]; exact mem
  obtain ⟨w, selected, _⟩ := S.sound.selected g mem' valid
  have root₁ : d.store.root? (.binding d.f.act g.name) = some w.held := selected.root
  obtain rfl : held = w.held := Option.some.inj (stored.symm.trans root₁)
  obtain rfl : ts = w.targets := Option.some.inj (targets.symm.trans selected.places)
  have direct := (RowEdit.witness_resolved (d := S.row.toRowRun) (List.prefix_refl pre) mem' selected.member).1
  have resolved : Joins.Resolved w.loc := fun s hs eq => direct (eq ▸ hs)
  have selection : locHolds d.R.tc (d.R.val d.m d.f) d.store d.f.act w.loc w.targets w.held.base = true :=
    selected.selection
  rcases hq with hq | hq
  · exact .inl ⟨w.loc, selected.member, RowHeldFit.local_root S.outside resolved selection hq root⟩
  rcases List.mem_append.mp (show q ∈ w.held.base.toList.map (·.toPlace) ++ w.held.selectors from hq) with hb | hk
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    exact .inl ⟨w.loc, selected.member,
      base_root S.outside resolved selection (Option.mem_toList.mp hm) root⟩
  obtain ⟨G, shared⟩ := S.row.shared
  have quiet : ∀ e ∈ S.row.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    rintro e he n p guard rfl
    have goes := S.goes _ he
    simp [Ev.endsStep] at goes
  rcases RowKeySets.boundaries_keyed S.row.toInput shared quiet pre d.store d.events S.row.finalBoundary g mem' valid w.held
      root₁ q hk with entry | ⟨k, hk, _, v, _, sel⟩
  · have out : outsideAct d.f.act q = true := (shared.2.2 q entry).1
    unfold outsideAct at out
    rw [root] at out
    simp at out
  · unfold Loc.selectsKey at sel
    simp only [Bool.and_eq_true] at sel
    have placed := sel.1.1
    refine .inr ⟨k, hk, RowHeldFit.local_root S.outside (fun s hs eq => ?_) sel.2.1.1 (List.mem_singleton_self q) root⟩
    have one := List.all_eq_true.mp placed s hs
    rw [eq] at one
    cases one

/-! ## The state after some operands -/

/-- The state after the first events of a node holds live the root
of each key set a valid reference depends on. -/
theorem selectors_live (d : RowPart C P Ty) (inside : pre <+: d.node.evs) :
    LiveSelectors.SelectorsLive (d.after pre) := by
  obtain ⟨entry, ok⟩ := RowOwners.node_facts d.reached.1 d.body d.atNode d.state
  obtain ⟨hacc, hform, _, htyped, _⟩ := d.reached.1
  have ins := Realized.ins_of_stateAt d.body d.state
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp d.atNode
  obtain ⟨ex, hp⟩ := Joins.final_pass hacc hform d.body
  have eqi := Option.some.inj (Option.some.inj ((hp.atNode hj).before.symm.trans ins))
  have formed : LiveTargets.NodesFormed d.R.tc (d.R.pr d.fn) d.R.prog d.fn d.b := by
    intro k hk e he
    obtain ⟨nd, hnd⟩ : ∃ nd, d.b.nodes[k]? = some nd := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [hnd, Option.getD_some] at he
    have hfk := Creation.formed_at hform d.body (hp.atNode hk).before hnd
    have hty := callsTyped_at htyped d.body (List.mem_of_getElem? hnd) he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hfk
    exact ⟨hfk.1.2 e he, hfk.1.1.1.1.1.2 e he, hty.1⟩
  have keys := (LiveSelectors.pass_selectors_live hp hform d.body formed d.j hj).1
  rw [eqi] at keys
  exact keys.events entry.targets d.context (prog := d.R.prog) (fn := d.fn) pre fun e he =>
    (ok e (inside.subset he)).formed

section Arguments
variable {c : Ctx Ty}

/-- Operands keep the root of each key set live that a reference still valid
depends on, and change no reference that stays valid. -/
theorem args_keep : ∀ (xs : List (Arg Ty)) (a : AState Ty) (rs : List OwnRejection), LiveSelectors.SelectorsLive a →
    LiveSelectors.SelectorsLive (RowEditEvents.argsFrom c xs a rs).1 ∧
      ∀ g ∈ (RowEditEvents.argsFrom c xs a rs).1.holders, g.invalid = none → g ∈ a.holders
  | [], _, _, live => ⟨live, fun _ mem _ => mem⟩
  | .ref p :: xs, a, rs, live => by
    rw [RowEditEvents.argsFrom_ref]
    exact args_keep xs a _ live
  | .own l :: xs, a, rs, live => by
    rw [RowEditEvents.argsFrom_own]
    obtain ⟨keys, same⟩ := args_keep xs (useLeaf c a l).1 (rs ++ (useLeaf c a l).2) (live.leaf c l)
    refine ⟨keys, fun g mem valid => ?_⟩
    have mem := same g mem valid
    cases l with
    | lit v => exact mem
    | use p m =>
      simp only [useLeaf] at mem
      split at mem
      · exact mem
      · cases m with
        | bare => exact mem
        | move =>
          dsimp only at mem
          split at mem
          · exact mem
          · exact mem
          · exact (RowEditAccess.consume_survives c a p g valid mem).1

theorem argsFrom_append (l r : List (Arg Ty)) (a : AState Ty) (rs : List OwnRejection) :
    RowEditEvents.argsFrom c (l ++ r) a rs =
      RowEditEvents.argsFrom c r (RowEditEvents.argsFrom c l a rs).1 (RowEditEvents.argsFrom c l a rs).2 := by
  unfold RowEditEvents.argsFrom
  rw [List.foldl_append]

/-- The first of some operands none of which is rejected. -/
theorem first_accepted {x : Arg Ty} {r : List (Arg Ty)} {b : AState Ty} {rs : List OwnRejection}
    (clean : (RowEditEvents.argsFrom c (x :: r) b rs).2 = []) : (FirstEvent.argStep c (b, []) x).2 = [] := by
  cases x with
  | own l =>
    rw [RowEditEvents.argsFrom_own] at clean
    exact (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c r _ _ clean)).2
  | ref p =>
    rw [RowEditEvents.argsFrom_ref] at clean
    exact (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c r _ _ clean)).2

end Arguments

/-- No location the analysis holds of the reference `g` is rooted at one of
the bindings `gone`, nor is a key set it depends on. -/
def ApartFrom (g : Holder Ty) (gone : List String) : Prop :=
  ∀ y ∈ gone, (∀ l ∈ g.targets, l.root ≠ .binding y) ∧ ∀ k ∈ g.dependencies, k.selector.root ≠ .binding y

omit [DecidableEq Ty] in
/-- What a reference valid after some operands selects and depends on is in no
binding they took. -/
theorem apart_from {c : Ctx Ty} {a b : AState Ty} {gone : List String} (O : Operands c a b gone)
    (live : LiveSelectors.SelectorsLive b) {g : Holder Ty} (mem : g ∈ b.holders) (valid : g.invalid = none) :
    ApartFrom g gone := fun y hy =>
  ⟨fun l hl root => (O.dead y hy).2 (O.inv.targets g mem valid l hl y root),
    fun k hk root => (O.dead y hy).2 (live g mem valid k hk y root)⟩

/-- Either the place or one of its written selectors uses this holder. -/
def UsesHolder (c : Ctx Ty) (p : RPlace Ty) (x : String) : Prop :=
  ∃ q ∈ p :: p.innerPlaces c.body, Through c q x

theorem UsesHolder.valid {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {x : String}
    (h : UsesHolder c p x) (holder : ∀ y, holderOf c p = some y → FirstEvent.Valid a.holders y)
    (ok : keyRejection c a p = none) : FirstEvent.Valid a.holders x := by
  obtain ⟨q, hq, through⟩ := h
  rcases List.mem_cons.mp hq with rfl | inner
  · exact through.elim (holder x) (keys_valid ok x)
  obtain ⟨ready, keys, _⟩ := OffsetReads.checked_source (a := a) (kw := oneRead) ok inner
  exact through.elim (ready.1 x) (keys x)

/-- Each reference that an operand after others goes through is one the state
before them holds valid, and nothing of it lies in the bindings they take, none
of which is a reference variable. -/
theorem later_valid {c : Ctx Ty} {a : AState Ty} (inv : RowOwners.RInv c a) (nodup : a.live.Nodup)
    (live : LiveSelectors.SelectorsLive a) {l r : List (Arg Ty)} {x : Arg Ty} (rooted : ∀ y ∈ l, Rooted y)
    (clean : (RowEditEvents.argsFrom c (l ++ x :: r) a []).2 = []) {p : RPlace Ty}
    (hp : FirstEvent.argPlace x = some p) {y : String} (through : UsesHolder c p y) :
    ∃ g ∈ a.holders, g.name = y ∧ g.invalid = none ∧ ApartFrom g (l.flatMap (takes c)) ∧
      ∀ z ∈ l.flatMap (takes c), c.body.isRef z = false := by
  rw [argsFrom_append] at clean
  have accepted := first_accepted clean
  obtain ⟨O, _⟩ := operands_all l (.start inv nodup) rooted (rs := []) (RowEditEvents.argsFrom_rs c _ _ _ clean)
  rw [List.nil_append] at O
  obtain ⟨keys, same⟩ := args_keep (c := c) l a [] live
  have ready := (operand_ready accepted hp).1
  have valid : FirstEvent.Valid (RowEditEvents.argsFrom c l a []).1.holders y := by
    exact through.valid ready.1 (Option.or_eq_none_iff.mp (operand_check accepted hp)).2
  obtain ⟨g, found, ok⟩ := valid
  have mem := List.mem_of_find?_eq_some found
  exact ⟨g, same g mem ok, by simpa using List.find?_some found, ok, apart_from O keys mem ok,
    fun _ hz => O.plain hz⟩

/-! ## The trace since a boundary -/

/-- The trace after the records `acc` of the row. -/
def logged (d : RowPart C P Ty) (acc : List RowEvent) : History :=
  Creation.appendEvents d.m.trace d.strand (d.m.originOf d.strand) (acc.map RowEvent.toEvKind)

/-- An access that stores no reference adds one event. -/
theorem logged_access (acc : List RowEvent) (a : Access) (v : Option Held) :
    logged d (acc ++ [.access a v]) =
      (logged d acc).push ⟨d.strand, .access a, d.m.originOf d.strand, false⟩ := by
  simp only [logged, List.map_append, List.map_cons, List.map_nil, Creation.append_more, Creation.append_cons,
    Creation.append_nil]
  rfl

/-- The accesses between two cuts of a row that keep the reference in root `r`
valid, none of them a write, leave its last record and its validity. -/
theorem valid_between {row₁ : Row P} {s₁ : Store} {acc₁ : List RowEvent}
    (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁) {r : Root}
    {w : RowSelection Ty} {i : Nat} (last : lastBind (logged d acc₁) r = some (i, w.targets, w.held.support))
    (old : refValid (logged d acc₁) r = true) {N : Nat}
    (keeps : ∀ {row : Row P} {s : Store} {acc : List RowEvent}
      (_ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) (a : Access)
      (sa : SAccess Ty), (RowEvent.accesses acc₁).length ≤ (RowEvent.accesses acc).length →
      (RowEvent.accesses acc).length < N →
      (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc).length]? = some sa →
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a sa = true →
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a sa = true →
      a.kind = sa.kind → a.updateTarget = sa.updateTarget → a.kind ≠ .read →
      a.kind ≠ .write ∧ keepsTests d.strand (d.m.originOf d.strand) a w = true)
    {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    (RowEvent.accesses acc₁).length ≤ (RowEvent.accesses acc).length → (RowEvent.accesses acc).length ≤ N →
      lastBind (logged d acc) r = some (i, w.targets, w.held.support) ∧
        refValid (logged d acc) r = true := by
  induction path with
  | entry =>
    intro le _
    have same := (RowPrefix.same_cut d.f.point .entry path₁ (Nat.le_zero.mp le).symm).2
    rw [same]
    exact ⟨last, old⟩
  | @step row s acc a added next t path move ih =>
    intro le small
    by_cases here : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc₁).length
    · rw [(RowPrefix.same_cut d.f.point (.step path move) path₁ here).2]
      exact ⟨last, old⟩
    rw [AttemptsRealized.count_step acc move] at le small here
    obtain ⟨before, held⟩ := ih (by omega) (by omega)
    obtain ⟨sa, _, index, matched, checked, kind, mark, _⟩ := CutRow.access_at d path move
    have kept : a.kind ≠ .write ∧ keepsTests d.strand (d.m.originOf d.strand) a w = true := by
      by_cases read : a.kind = .read
      · refine ⟨by rw [read]; simp, ?_⟩
        simp [keepsTests, invEvOf, read]
      · exact keeps path a sa (by omega) (by omega) index matched checked kind mark read
    have raw : a.deferred = [] := by
      cases move with
      | read ha => rw [ha]
      | consume ha => rw [ha]
      | write ha => rw [ha]
      | claim ha => rw [ha]
    obtain ⟨v, rfl⟩ : ∃ v, added = [.access a v] := by
      cases move with
      | read => exact ⟨_, rfl⟩
      | consume => exact ⟨_, rfl⟩
      | write ha => exact absurd (by rw [ha]) kept.1
      | claim ha => exact absurd (by rw [ha]) kept.1
    rw [logged_access]
    exact ⟨by rw [Creation.last_push]; exact before, RowKept.valid_access before held kept.2 raw⟩

omit [DecidableEq Ty] in
/-- A consumption of a place in one binding of the activation keeps a
reference that selects and depends on nothing there. -/
theorem consume_kept {a : Access} {w : RowSelection Ty} {strand origin : StrandId} {r : Root}
    (kind : a.kind = .consume) (mark : a.updateTarget = false) (root : a.place.root = r)
    (away : ∀ q, q ∈ w.targets ∨ q ∈ w.held.support.places → q.root ≠ r) :
    keepsTests strand origin a w = true := by
  have miss : ∀ q, q ∈ w.targets ∨ q ∈ w.held.support.places → a.place.covers q = false := fun q hq =>
    StrandLocal.covers_false (by rw [root]; exact away q hq)
  unfold keepsTests
  simp only [invEvOf, kind, mark, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · refine List.any_eq_false.mpr fun q hq => ?_
    simp [invalidates, machineRel, miss q (.inl hq)]
  · show w.held.support.places.any (rangePathEnds (.consume a.place)) = false
    refine List.any_eq_false.mpr fun q hq => ?_
    simp [rangePathEnds, invalidates, rangePathRel, miss q (.inr hq)]

/-- What the trace says of a reference the analysis holds valid at the boundary
before an event: its last record there is of what the store holds, and it is
valid. -/
theorem held_at (I : Inside d pre post e) {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none) :
    ∃ w : RowSelection Ty, ∃ i, I.s₁.root? (.binding d.f.act g.name) = some w.held ∧ w.held.targets = some w.targets ∧
      lastBind (logged d I.acc₁) (.binding d.f.act g.name) = some (i, w.targets, w.held.support) ∧
      refValid (logged d I.acc₁) (.binding d.f.act g.name) = true := by
  obtain ⟨w, selected, _⟩ := I.B.held g mem valid
  obtain ⟨root, places, _, _, _, ok, _⟩ := selectedIn_iff.mp selected
  have root : I.s₁.root? (.binding d.f.act g.name) = some w.held := root
  have trace : (d.m.afterRow d.strand I.s₁ I.acc₁).trace = logged d I.acc₁ :=
    RowKept.trace_after d.m (ExitHistory.recording d.reached) d.strand I.s₁ I.acc₁
  have ok : refValid (d.m.afterRow d.strand I.s₁ I.acc₁).trace (.binding d.f.act g.name) = true := ok
  have logged := ExitHistory.recordedCut d.reached d.strand I.path₁ fun a v mem claim =>
    Option.isNone_iff_eq_none.mp (CutRow.claims_owned (d := d.cut I.path₁) a (some v) mem claim)
  obtain ⟨i, _, last, _⟩ := logged _ _ _ root places
  rw [trace] at ok last
  exact ⟨w, i, root, places, last, ok⟩

/-- The binding `x` holds a reference that is valid in the trace, and that
selects a place of the type the binding is declared to refer to. -/
def KeptRef (d : RowPart C P Ty) (x : String) : Prop :=
  refValid (logged d d.events) (.binding d.f.act x) = true ∧
    ∃ h t z, d.store.root? (.binding d.f.act x) = some h ∧ d.b.decl? x = some (t, .ref) ∧ h.sel? = some z ∧
      RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t z = true

/-- A reference valid before an event is still typed as its binding declares
where the binding and the type of what it selects are as the boundary left
them. -/
theorem typed_since (I : Inside d pre post e) {g : Holder Ty} (mem : g ∈ (d.after pre).holders)
    (valid : g.invalid = none)
    (holds : d.b.isRef g.name = true →
      d.store.root? (.binding d.f.act g.name) = I.s₁.root? (.binding d.f.act g.name))
    (same : ∀ h ts, I.s₁.root? (.binding d.f.act g.name) = some h → h.targets = some ts → ∀ t z,
      (RowOperands.anchor z ∈ ts ∨ RowOperands.anchor z ∈ h.support.places) →
        RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t z =
          RowEdit.selectionPlaced d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) t z) :
    ∃ h t z, d.store.root? (.binding d.f.act g.name) = some h ∧ d.b.decl? g.name = some (t, .ref) ∧
      h.sel? = some z ∧ RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t z = true := by
  obtain ⟨w, selected, qualified, _⟩ := I.B.held g mem valid
  obtain ⟨root, places, _⟩ := selectedIn_iff.mp selected
  have root : I.s₁.root? (.binding d.f.act g.name) = some w.held := root
  obtain ⟨t, z, decl, sel, placed⟩ := qualified_placed qualified
  have decl : d.b.decl? g.name = some (t, .ref) := decl
  have ref : d.b.isRef g.name = true := by simp [Body.isRef, decl]
  refine ⟨w.held, t, z, (holds ref).trans root, decl, sel, (same w.held w.targets root places t z ?_).trans placed⟩
  cases eq : w.held with
  | owned v => simp [eq, Held.targets] at places
  | ref q ks =>
    rw [eq] at sel places
    obtain rfl : Sel.one q = z := Option.some.inj sel
    have one : [q] = w.targets := Option.some.inj places
    rw [← one]
    exact .inl (List.mem_singleton_self q)
  | range b es ks =>
    rw [eq] at sel
    obtain rfl : Sel.elems b es = z := Option.some.inj sel
    exact .inr (by simp [RowOperands.anchor, Held.support, RefSupport.places, Held.base])

/-- A reference valid before an event is valid in the trace, and typed as its
binding declares, while the accesses since only took values from bindings that
nothing of it lies in. -/
theorem valid_since (I : Inside d pre post e) {g : Holder Ty} (mem : g ∈ (d.after pre).holders)
    (valid : g.invalid = none) {gone : List String} (plain : ∀ y ∈ gone, d.b.isRef y = false)
    (apart : ApartFrom g gone)
    (strikes : ∀ i sa, (RowEvent.accesses I.acc₁).length ≤ i → i < d.made →
      (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some sa → sa.kind ≠ .read →
      sa.kind = .consume ∧ sa.updateTarget = false ∧ ∃ y ∈ gone, Strikes sa y)
    (le : (RowEvent.accesses I.acc₁).length ≤ d.made) : KeptRef d g.name := by
  have away : ∀ {h : Held} {ts : List Place}, I.s₁.root? (.binding d.f.act g.name) = some h →
      h.targets = some ts → ∀ z, (z ∈ ts ∨ z ∈ h.support.places) → Off d gone z.root := by
    intro h ts root places z hz y hy at_
    rcases holder_roots (d := d.cut I.path₁) I.S mem valid root places hz at_ with ⟨l, hl, there⟩ | ⟨k, hk, there⟩
    · exact (apart y hy).1 l hl there
    · exact (apart y hy).2 k hk there
  have roots : ∀ R, Off d gone R → d.store.root? R = I.s₁.root? R :=
    roots_since (N := d.made) I.path₁ (fun i s low high at_ nonread => (strikes i s low high at_ nonread).2.2)
      d.path le (Nat.le_refl _)
  refine ⟨?_, typed_since I mem valid (fun ref => roots _ fun y hy eq => ?_) fun h ts root places t z hz => ?_⟩
  · obtain ⟨w, i, root, places, last, ok⟩ := held_at I mem valid
    refine (valid_between I.path₁ last ok (N := d.made) (fun _ a sa low high index matched _ kind mark nonread => ?_)
      d.path le (Nat.le_refl _)).2
    obtain ⟨takes_, unmarked, y, hy, q, locs, rooted, direct⟩ := strikes _ sa low high index (kind ▸ nonread)
    have kind := kind.trans takes_
    exact ⟨by rw [kind]; simp, consume_kept kind (mark.trans unmarked)
      (RowShape.path_root matched locs rooted direct) fun z hz at_ => away root places z hz y hy at_⟩
  · rw [(Root.binding.inj eq).2, plain y hy] at ref
    cases ref
  · rw [types_since plain roots]
    exact RowOperands.placed_congr (roots _ (away root places _ hz))

/-! ## The references an operand goes through -/

/-- Before any access of an event that is no read, each reference the analysis
holds valid is valid in the trace, and typed as declared. -/
theorem bare_valid (I : Inside d pre post e) {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) {x : String} (valid : FirstEvent.Valid (d.after pre).holders x) :
    KeptRef d x := by
  obtain ⟨g, found, valid⟩ := valid
  obtain rfl : g.name = x := by simpa using List.find?_some found
  refine valid_since I (List.mem_of_find?_eq_some found) valid (gone := []) (fun y hy => by cases hy)
    (fun y hy => by cases hy) (fun i s low high at_ nonread => absurd (reads s (I.since eq count low high at_)) nonread) ?_
  rw [I.count₁, count]
  exact Nat.le_add_right _ _

/-- The accesses made before an operand's own, but for reads, take values from
the bindings the operands before it take. -/
theorem operands_strike (I : Inside d pre post e) {xs : List (Arg Ty)}
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : xs = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left')
    (reads : ∀ s ∈ left', s.kind = .read) (i : Nat) (s : SAccess Ty) (low : (RowEvent.accesses I.acc₁).length ≤ i)
    (high : i < d.made) (at_ : (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s)
    (nonread : s.kind ≠ .read) :
    s.kind = .consume ∧ s.updateTarget = false ∧ ∃ y ∈ l.flatMap (takes d.context), Strikes s y := by
  have rooted : ∀ y ∈ xs, Rooted y := by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  rw [hx] at clean rooted
  obtain ⟨_, _, _, owns⟩ := operands_at l (.start I.inv I.good.liveNodup)
    (fun y hy => rooted y (List.mem_append_left _ hy)) clean
  have hs := I.since eq count low high at_
  rw [before] at hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨u, hu, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨takes_, plain⟩ := operand_takes hs nonread
    obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns u hu)
    exact ⟨takes_, plain, z, List.mem_flatMap.mpr ⟨u, hu, taken⟩, strikes⟩
  · exact absurd (reads s hs) nonread

/-- Each reference that an operand after others goes through is valid in the
trace, and typed as declared, while its accesses are made. -/
theorem operand_valid (I : Inside d pre post e) {xs : List (Arg Ty)}
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : xs = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left')
    (reads : ∀ s ∈ left', s.kind = .read) {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) {y : String}
    (through : UsesHolder d.context p y) : KeptRef d y := by
  have strikes := operands_strike I clean places eq count hx before reads
  have rooted : ∀ y ∈ xs, Rooted y := by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  rw [hx] at clean
  obtain ⟨g, mem, rfl, ok, apart, plain⟩ := later_valid I.inv I.good.liveNodup (selectors_live d I.inside)
    (fun y hy => rooted y (by rw [hx]; exact List.mem_append_left _ hy)) clean hp through
  refine valid_since I mem ok plain apart strikes ?_
  rw [I.count₁, count]
  exact Nat.le_add_right _ _

end EventCut
end Kernel
