module

public import Whitefoot.DescribeProof.Expressions.HoldersKept
public import Whitefoot.OwnProofs.UpdateEvents

/-!
# A reference a later argument of an update goes through is valid (part L8, #2033)

An in-place update takes the old value out of its target before it evaluates
its other arguments. The trace reads that take as a write of the target, which
ends a reference to a part of it. The judgment refuses an argument that goes
through a reference the take ends (`laterArgumentRejections`), so each reference
an argument does go through is valid in the trace, and typed as its binding
declares, while the argument's accesses are made (`update_valid`).

The judgment compares locations. What it says of two locations holds of what
they select (`compared_under`), so the place taken is above no place the
reference selects, and at or above no base of its range and no key set that a
dependency selects (`target_misses`). It may be one element of the run a
reference names, which leaves the reference valid [REF-2]. A key set the reference has from an argument of the
activation is compared with what the row may write (`entry_missed`).
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## The state after the take -/

section State
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty}

/-- The locations `ls` taken keep what the analysis's state says of bindings,
and a reference valid after them is one none of the takes ends. -/
theorem taken_state (why : String) : ∀ (ls : List (Loc Ty)) (a : AState Ty), RowOwners.RInv c a → a.live.Nodup →
    LiveSelectors.SelectorsLive a →
      RowOwners.RInv c (ls.foldl (fun s l => s.takeTarget c l why) a) ∧
      (ls.foldl (fun s l => s.takeTarget c l why) a).live.Nodup ∧
      LiveSelectors.SelectorsLive (ls.foldl (fun s l => s.takeTarget c l why) a) ∧
      ∀ g ∈ (ls.foldl (fun s l => s.takeTarget c l why) a).holders, g.invalid = none →
        g ∈ a.holders ∧ ∀ l ∈ ls, g.endedByTake c l = false
  | [], _, inv, nodup, live => ⟨inv, nodup, live, fun _ mem _ => ⟨mem, fun _ h => by cases h⟩⟩
  | l :: ls, a, inv, nodup, live => by
    have next : RowOwners.RInv c (a.takeTarget c l why) :=
      ⟨fun h mem valid m hm => inv.targets h (RowEditAccess.takeTarget_survives c a l why h valid mem).1 valid m hm,
        inv.own, inv.declared.restrict ((FirstEvent.Restricts.refl a).takeTarget c l why)⟩
    have selectors : LiveSelectors.SelectorsLive (a.takeTarget c l why) := by
      intro h mem valid k hk
      exact live h (RowEditAccess.takeTarget_survives c a l why h valid mem).1 valid k hk
    obtain ⟨inv', nodup', live', kept⟩ :=
      taken_state why ls (a.takeTarget c l why) next nodup selectors
    refine ⟨inv', nodup', live', fun g mem valid => ?_⟩
    obtain ⟨before, apart⟩ := kept g mem valid
    obtain ⟨first, outlives⟩ := RowEditAccess.takeTarget_survives c a l why g valid before
    refine ⟨first, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact outlives
    · exact apart m hm

end State

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-! ## What the place taken is not at or above -/

/-- An access of storage that is no read is at or above no key set that an argument of the
activation was selected by. -/
theorem entry_missed (I : Inside d pre post e) {u : Store} (same : ∀ R, u.root? R = I.s₁.root? R) {sa : SAccess Ty}
    (inside : sa ∈ accs d pre e) (nonread : sa.kind ≠ .read) (plain : sa.isWord = false)
    (direct : ∀ l ∈ sa.locs, RowBinding.StateRoot d.b l.root) {a : Access}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store u d.f.act [a.place] a sa = true) {q : Place}
    (entry : EntryKey d.m.store d.b d.f.act q) : a.place.covers q = false := by
  obtain ⟨G, shared⟩ := I.S.row.shared
  obtain ⟨outside, rows⟩ := shared.2.2 q entry
  refine Bool.eq_false_iff.mpr fun hit => ?_
  have root : q.root = a.place.root := (ov_covers_iff.mp hit).1
  have kind := (matched_kind matched).1
  obtain ⟨l, hl, here⟩ := List.any_eq_true.mp (matched_storage matched plain)
  simp only [Bool.and_eq_true] at here
  obtain ⟨_, _, stored⟩ := here
  have nr : a.kind ≠ .read := fun h => nonread (kind.symm.trans h)
  have stored := (Bool.or_eq_true_iff.mp stored).resolve_left (by simpa using nr)
  have under := I.under inside l hl
  rw [show (sa.kind != .read) = true by simpa using nonread] at under
  rcases WriteSource.location_source I.S.row.toRowRun under stored
      (fun name eq => by rw [eq]; exact RowOperands.rootSel_formationStore _ _ _ _) with
    ⟨w, mem, writes, q', hq', cover⟩ | ⟨y, _, own⟩ | ⟨y, o, lroot, opened, bound⟩
  · have miss := rows w mem writes q' hq'
    rw [ov_covers_trans cover hit] at miss
    cases miss
  · unfold outsideAct at outside
    rw [root.trans own] at outside
    simp at outside
  · rw [lroot] at bound
    obtain ⟨ks, bound⟩ := bound
    have binder : y ∈ d.b.atomicBinders := direct l hl y ((RowKept.root_known l).trans lroot)
    have now : I.s₁.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) :=
      (same _).symm.trans bound
    have saved : d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) :=
      WriteSource.binder_start I.S.row.toRowRun binder (fun _ p g mem => by
        have goes := I.S.goes _ mem
        simp [Ev.endsStep] at goes) I.S.row.finalBoundary now
    obtain ⟨⟨name, t, mode⟩, param, held, get, mem⟩ := entry
    have apart := I.S.row.apart name t mode held q o param get (.inr mem) (root.trans opened)
    have no : (match d.m.store.root? (.binding d.f.act y) with
      | some (.ref ⟨.state o', []⟩ _) => o' != o
      | _ => true) = true := List.all_eq_true.mp apart y binder
    simp only [saved, bne_self_eq_false, Bool.false_eq_true] at no

/-- A location a place of the event resolves to names no key set's identity. -/
theorem locs_plain (I : Inside d pre post e) {q : RPlace Ty} (hq : q ∈ e.places) :
    ∀ l ∈ resolve (d.after pre) q, SelectorIdentities.Plain (d.j + 1) l := by
  have named := (SelectorIdentities.bodyNamed (CutRow.names_formed (d := d)) (List.mem_of_getElem? d.body)).events
    d.node (List.mem_of_getElem? d.atNode) e I.mem
  have separate := RowKeyEdits.prefix_separate I.S.row.toRowRun (List.prefix_refl pre)
  rw [I.S.state] at separate
  exact SelectorIdentities.resolved separate (SelectorIdentities.headName_place named hq)

section Update
variable {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}

/-- The place an update takes is above no place that a reference valid after the
take selects, though it may be one element of a run, and is at or above no place
that the reference's validity rests on. -/
theorem target_misses (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) {a : Access}
    (size : (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length +
      (resolveAccesses d.widths d.context (d.after pre) p).length)
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a (targetAccess d.context (d.after pre) p) = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a
      (targetAccess d.context (d.after pre) p) = true) {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none)
    (apart : ∀ l ∈ resolve (d.after pre) p, g.endedByTake d.context l = false) {h : Held}
    {ts : List Place} (stored : I.s₁.root? (.binding d.f.act g.name) = some h) (targets : h.targets = some ts)
    {z : Place} : (z ∈ ts → machineRel.properPrefix a.place z = false) ∧
      (z ∈ h.support.places → a.place.covers z = false) := by
  have target : targetAccess d.context (d.after pre) p = ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ := by
    simp only [targetAccess, take, ↓reduceIte]
  rw [target] at matched held
  have shape : accs d pre (.update p f args ws) = resolveAccesses d.widths d.context (d.after pre) p ++
      ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ ::
        args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) := by
    rw [← target]
    exact List.append_assoc _ [targetAccess d.context (d.after pre) p] _
  have memp : (⟨.consume, resolve (d.after pre) p, true, some p, none⟩ : SAccess Ty) ∈
      accs d pre (.update p f args ws) := by rw [shape]; simp
  have memq : p ∈ (Ev.update p f args ws).places := List.mem_cons_self
  have namedp := I.typed.2 p memq
  have validp : ∀ y, holderOf d.context p = some y → FirstEvent.Valid (d.after pre).holders y :=
    (FirstEvent.access (RowShares.update_checked (d.clean I.split))).1
  have same : ∀ R, s.root? R = I.s₁.root? R :=
    reads_roots (I.recut path) shape size fun s hs => resolveAccesses_read hs
  have kind : a.kind = .consume := (matched_kind matched).1
  -- the locations that select the place taken and what the reference holds
  simp only [accessHeld] at held
  split at held
  case h_2 => cases held
  rename_i y fresh
  have hT : a.place ∈ y.places := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1
  have reach : Reaches I p y := reaches_of_fresh (I.recut path) same namedp.root validp fresh
  obtain ⟨G, shared⟩ := I.S.row.shared
  have entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
    d.input = true := shared.1
  obtain ⟨⟨l, hl, sx⟩, _⟩ := reach.chosen (I := I) entry validp
  have good : Joins.Good (fun _ => True) (d.after pre) := by
    have h := RowEdit.prefix_good (d := I.S.row.toRowRun) (pre := pre) (List.prefix_refl _)
    rw [I.S.state] at h
    exact h
  have mem' : g ∈ (I.S.row.captures pre).input.holders := by rw [I.S.state]; exact mem
  obtain ⟨w, hw⟩ := RowShares.rowBoundaryWitnesses C P Ty I.S.row G shared.1 pre I.s₁ I.acc₁
    I.S.row.finalBoundary g mem' valid
  obtain ⟨old, ks, kept, _, selected, _⟩ := RowShares.holder_selected good mem hw
  have here : I.s₁.root? (.binding d.f.act g.name) = some (old.capture ks) := kept
  obtain rfl : old.capture ks = h := Option.some.inj (here.symm.trans stored)
  have outlives := RowEditAccess.outlives_take (apart l hl)
  have beside : RowComparison.NoProper y old := by
    rcases outlives.1 w.loc hw.1.2.2.1 with none_ | ⟨_, none_⟩
    · have no := (chosen_compared I sx selected).2.1 none_
      exact ⟨fun w hw z hz => RowEditClass.proper_of_covers (no.1 w hw z hz), no.2⟩
    · exact (chosen_compared I sx selected).1 none_
  suffices key : z ∈ ks → a.place.covers z = false by
    cases old with
    | one q =>
      obtain rfl : [q] = ts := Option.some.inj targets
      exact ⟨fun hz => beside.1 _ hT z hz, fun hz => key (by
        simpa [Sel.capture, Held.support, Held.base, Held.selectors, RefSupport.places] using hz)⟩
    | elems b es =>
      obtain rfl : es = ts := Option.some.inj targets
      refine ⟨fun hz => beside.1 _ hT z hz, fun hz => ?_⟩
      have hz : z = b.toPlace ∨ z ∈ ks := by
        simpa [Sel.capture, Held.support, Held.base, Held.selectors, RefSupport.places] using hz
      rcases hz with rfl | hz
      · exact beside.2 _ hT b rfl
      · exact key hz
  intro key
  -- a key set
  have quiet : ∀ e ∈ I.S.row.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    rintro e he n p guard rfl
    have goes := I.S.goes _ he
    simp [Ev.endsStep] at goes
  have inKeys : z ∈ (old.capture ks).selectors := by cases old <;> exact key
  rcases RowKeySets.boundaries_keyed I.S.row.toInput shared quiet pre I.s₁ I.acc₁ I.S.row.finalBoundary g mem' valid
      (old.capture ks) kept z inKeys with entry | ⟨k, hk, _, v, vals, sel⟩
  · refine entry_missed I same memp (by simp) rfl (fun m hm => I.good.resolve_root (fun n eq => ?_) hm) matched entry
    rcases namedp.root with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rw [hx] at eq <;> cases eq
  · have mine := RowKeyEdits.selected_plain (locs_plain I memq l hl) vals z sx
    have at_ := RowComparison.selected (RowKeyEdits.reads_selects (KeySets.reads_iff.mp sel))
    exact ((compared_under I vals mine at_).2.1 (outlives.2 k hk)).1 _ hT z (by simp [Sel.places])

omit [DecidableEq Ty] in
/-- The take of an update's target keeps a reference where it is above nothing
the reference selects and at or above nothing its validity rests on. -/
theorem marked_kept {a : Access} {w : RowSelection Ty} {strand origin : StrandId} (kind : a.kind = .consume)
    (mark : a.updateTarget = true) (below : ∀ q ∈ w.targets, machineRel.properPrefix a.place q = false)
    (miss : ∀ q ∈ w.held.support.places, a.place.covers q = false) :
    keepsTests strand origin a w = true := by
  unfold keepsTests
  simp only [invEvOf, kind, mark, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · refine List.any_eq_false.mpr fun q hq => ?_
    rw [Bool.not_eq_true]
    exact below q hq
  · show w.held.support.places.any (rangePathEnds (.write a.place)) = false
    refine List.any_eq_false.mpr fun q hq => ?_
    simp [rangePathEnds, invalidates, rangePathRel, miss q hq]

/-- What a selection is placed at is the same after a take that is above nothing
it starts from. -/
theorem placed_put {T : Place} {s u : Store} {rt : Root → Option Ty} {tc : TypeCells Ty} (put : s.put T none = some u)
    {z : Sel} (safe : T.covers (RowOperands.anchor z) = true → (RowOperands.anchor z).path.length ≤ T.path.length)
    (t : Ty) :
    RowEdit.selectionPlaced tc u rt t z = RowEdit.selectionPlaced tc s rt t z := by
  cases z with
  | one q =>
    unfold RowEdit.selectionPlaced RowEdit.selectionTyped
    dsimp only
    rw [RowEdit.addressTy_put (q := q) put safe, RowEdit.wordPos_put (q := q) put safe]
  | elems b es =>
    unfold RowEdit.selectionPlaced RowEdit.selectionTyped
    dsimp only
    rw [RowEdit.storageAt_put (q := b.toPlace) put safe]

/-- Each reference that an argument of an in-place update goes through is valid
in the trace, and typed as declared, while the argument's accesses are made. -/
theorem update_valid (I : Inside d pre post (.update p f args ws)) {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d.context (d.after pre) p]) ++
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) {y : String}
    (through : UsesHolder d.context q y) : KeptRef d y := by
  obtain ⟨_, clean, rooted⟩ := update_judged I.judged
  obtain ⟨_, _, struck, _⟩ := argument_state I.judged hx hq d.widths
  have rooted : ∀ y ∈ l, Rooted y := fun y hy => rooted y (by rw [hx]; exact List.mem_append_left _ hy)
  have live := selectors_live d I.inside
  have le : (RowEvent.accesses I.acc₁).length ≤ d.made := by
    rw [I.count₁, count]
    exact Nat.le_add_right _ _
  -- an access since that is no read is the target's or takes one of the arguments' bindings
  have since : ∀ i s, (RowEvent.accesses I.acc₁).length ≤ i → i < d.made →
      (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s → s.kind ≠ .read →
        (i = (nodeAccesses d.widths d.context d.input pre).length +
          (resolveAccesses d.widths d.context (d.after pre) p).length ∧ s = targetAccess d.context (d.after pre) p) ∨
        (s.kind = .consume ∧ s.updateTarget = false ∧ ∃ y ∈ l.flatMap (takes d.context), Strikes s y) := by
    intro i s low high at_ nonread
    rw [I.count₁] at low
    refine (update_index I eq before reads low (by rw [← count]; exact high) at_ nonread).imp id fun hs => ?_
    obtain ⟨u, _, inside⟩ := List.mem_flatMap.mp hs
    obtain ⟨takes_, plain⟩ := operand_takes inside nonread
    exact ⟨takes_, plain, (struck s hs nonread).2⟩
  by_cases take : targetConsumed d.context p = true
  · have later : laterArgumentRejections d.context (d.after pre) (.update p f args ws) = [] :=
      laterArguments_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split
    replace later := (later_clean take later).1
    unfold callStep at later
    have clean := (List.append_eq_nil_iff.mp later).1
    rw [hx] at clean
    obtain ⟨inv, nodup, keys, kept⟩ := taken_state (c := d.context)
      "the update took its path or a prefix of it before this argument" (resolve (d.after pre) p) (d.after pre) I.inv
      I.good.liveNodup live
    obtain ⟨g, mem, rfl, ok, apart, plain⟩ := later_valid inv nodup keys rooted clean hq through
    obtain ⟨mem, missed⟩ := kept g mem ok
    have target : targetAccess d.context (d.after pre) p = ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ := by
      simp only [targetAccess, take, ↓reduceIte]
    have away : ∀ {h : Held} {ts : List Place}, I.s₁.root? (.binding d.f.act g.name) = some h →
        h.targets = some ts → ∀ z, (z ∈ ts ∨ z ∈ h.support.places) →
          Off d (l.flatMap (takes d.context)) z.root := by
      intro h ts root places z hz y hy at_
      rcases holder_roots (d := d.cut I.path₁) I.S mem ok root places hz at_ with ⟨m, hm, there⟩ | ⟨k, hk, there⟩
      · exact (apart y hy).1 m hm there
      · exact (apart y hy).2 k hk there
    refine ⟨?_, ?_⟩
    rotate_left
    · -- the take is above nothing the reference starts from, and the rest is of other bindings
      obtain ⟨_, _, _, path, a, _, _, matched, held, size, ⟨E⟩⟩ := target_emptied I take eq count hx before reads hq
      refine typed_since I mem ok (E.refs g.name) fun h ts root places t z hz => ?_
      have miss := target_misses I take path size (by rw [target]; exact matched) (by rw [target]; exact held) mem ok
        missed root places (z := RowOperands.anchor z)
      have safe : a.place.covers (RowOperands.anchor z) = true →
          (RowOperands.anchor z).path.length ≤ a.place.path.length := by
        intro cover
        refine Nat.le_of_not_lt fun small => ?_
        obtain ⟨at_, above⟩ := ov_covers_iff.mp cover
        have proper : machineRel.properPrefix a.place (RowOperands.anchor z) = true := by
          simp [machineRel, at_, small, List.isPrefixOf_iff_prefix, above]
        rcases hz with hz | hz
        · rw [miss.1 hz] at proper
          cases proper
        · rw [miss.2 hz] at cover
          cases cover
      rw [RowOperands.placed_congr (E.rest _ (away root places _ hz)), E.types, placed_put E.put safe,
        RowOperands.placed_congr (E.same _)]
    · obtain ⟨w, i, root, places, last, old⟩ := held_at I mem ok
      refine (valid_between I.path₁ last old (N := d.made)
        (fun path a s low high index matched held kind mark nonread => ?_) d.path le (Nat.le_refl _)).2
      rcases since _ s low high index (kind ▸ nonread) with ⟨size, rfl⟩ | ⟨takes_, unmarked, y, hy, q, locs, rooted, direct⟩
      · have consumes : a.kind = .consume := kind.trans (by simp [take])
        exact ⟨by rw [consumes]; simp, marked_kept consumes (mark.trans take)
          (fun z hz => (target_misses I take path size matched held mem ok missed root places (z := z)).1 hz)
          fun z hz => (target_misses I take path size matched held mem ok missed root places (z := z)).2 hz⟩
      · have kind := kind.trans takes_
        exact ⟨by rw [kind]; simp, consume_kept kind (mark.trans unmarked) (RowShape.path_root matched locs rooted direct)
          fun z hz at_ => away root places z hz y hy at_⟩
  · rw [hx] at clean
    obtain ⟨g, mem, rfl, ok, apart, plain⟩ := later_valid I.inv I.good.liveNodup live rooted clean hq through
    refine valid_since I mem ok plain apart (fun i s low high at_ nonread => ?_) le
    refine (since i s low high at_ nonread).resolve_left fun h => nonread ?_
    rw [h.2]
    simp [take]

end Update

end EventCut
end Kernel
