module

public import Whitefoot.OwnProofs.RowReads
public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.RowKeySets

/-!
# What a row's writes keep (part L4, block D, part 4c)

A boundary's shape speaks of the live own-mode bindings, the reached entry
targets and the open statement's state (`Base`). A write of a value that fits
its place's type, over a value, keeps each of them whole (`put_keeps`), and a
write of a whole binding keeps the others (`Here.binds`). An event that only
reads and writes whole bindings therefore keeps the boundary shaped
(`Here.shaped_binds`): an initialization, a selection, a destructuring, a
formation, a read and a self-tail call, which writes nothing.
-/

@[expose] public section


namespace Kernel.RowShape

open RowHeldFit

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowInput C P Ty}
variable {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)} {s : Store} {prior : List RowEvent}

/-! ## The places a boundary's shape speaks of -/

/-- The bindings `names` of the running activation, the reached entry targets
and the open statement's state. -/
def Base (d : RowInput C P Ty) (names : List String) (Z : Place) : Prop :=
  (∃ n ∈ names, Z = Place.binding d.f.act n) ∨ Z ∈ rowEntryTargets d.m.store d.b d.f.act d.j

/-- Each whole place among those of `Base` in store `s` is whole in `u`. -/
def Keeps (d : RowInput C P Ty) (names : List String) (s u : Store) : Prop :=
  ∀ T Z, Base d names Z → Whole d s T Z → Whole d u T Z

theorem Keeps.refl (names : List String) (s : Store) : Keeps d names s s := fun _ _ _ w => w

theorem Keeps.trans {names : List String} {s t u : Store} (h : Keeps d names s t) (k : Keeps d names t u) :
    Keeps d names s u := fun T Z b w => k T Z b (h T Z b w)

theorem Keeps.mono {names less : List String} {s u : Store} (h : Keeps d names s u)
    (sub : ∀ n ∈ less, n ∈ names) : Keeps d less s u := by
  intro T Z b w
  refine h T Z ?_ w
  rcases b with ⟨n, hn, eq⟩ | hz
  · exact .inl ⟨n, sub n hn, eq⟩
  · exact .inr hz

theorem Keeps.roots {names : List String} {s u : Store}
    (h : ∀ Z, Base d names Z → u.root? Z.root = s.root? Z.root) : Keeps d names s u :=
  fun _ Z b w => Whole.same (h Z b) w

theorem Mid.keeps {a : AState Ty} {u : Store} (M : Mid d pre s a u) : Keeps d a.live s u := by
  refine Keeps.roots fun Z b => ?_
  rcases b with ⟨n, hn, rfl⟩ | hz
  · refine M.same _ fun m eq => ?_
    obtain rfl : n = m := (Root.binding.inj eq).2
    have own : d.b.isOwn n = true := M.inv.own n hn
    refine ⟨?_, fun _ => hn⟩
    unfold Body.isOwn at own
    cases h : d.b.decl? n with
    | none => simp [h] at own
    | some _ => rfl
  · exact M.outside (entry_outside d hz)

/-- A write below a constant is none, and no other write is strictly above a
place of `Base`. -/
theorem base_safe (x : RowAccess d.toRowRun) (wr : x.access.writes = true)
    (nc : ∀ c, x.access.place.root ≠ .constant c) {names : List String} {Z : Place} (b : Base d names Z) :
    x.access.place.covers Z = true → Z.path.length ≤ x.access.place.path.length := by
  rcases b with ⟨n, _, rfl⟩ | hz
  · intro _
    simp [Place.binding]
  · unfold rowEntryTargets at hz
    rcases List.mem_append.mp hz with hE | hO
    · obtain ⟨p, u, v, _, row, saved, ht⟩ := EntryOccupancy.entry_parts d hE
      obtain ⟨ty, typed⟩ := EntryOccupancy.entry_typed d hE
      exact safe_of_protected (EntriesTyped.protected_write d row saved ht typed x wr nc)
    · obtain ⟨_, _, _, _, rfl, _⟩ := Body.mem_openState hO
      intro _
      simp

/-- A write of a fitting value over a value. -/
theorem put_keeps (x : RowAccess d.toRowRun) (names : List String) (wr : x.access.kind = .write) {U : Ty}
    {w : Owned} {m : Nat} (tw : RowEdit.addressTy d.R.tc x.before (RowKept.startTy d) x.access.place = some U)
    (occ : ∃ w, x.before.get? x.access.place = some (.owned w))
    (left : x.after.get? x.access.place = some (.owned w)) (new : fitsF d.R.tc m U w [] = true) :
    Keeps d names x.before x.after := by
  rcases RowKept.edit_of_advance x.advance with eq | ⟨wr', _, nc⟩
  · rw [← eq]
    exact Keeps.refl _ _
  · exact fun T Z b h => h.put (advance_write x.advance wr left) tw occ new (base_safe x wr' nc b)

/-! ## The event's accesses -/

theorem Here.held (H : Here d pre e post s prior) :
    writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) (d.captures pre).accesses
      (evAccesses d.widths d.context (d.captures pre).input pre.length e)
      (evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
        (d.captures pre).accesses e) = true := by
  have h := (d.toRowRun.event_writes H.split).2
  rw [(d.capturePositions pre).1] at h
  exact h

theorem Here.typed (H : Here d pre e post s prior) : evTyped d.R.tc d.R.prog d.fn d.b e = true := by
  have typed := d.reached.1
  unfold SeqRun.RealizesOn at typed
  exact (callsTyped_at typed.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole H.mem)).1

theorem Here.ok (H : Here d pre e post s prior) : RowOwners.EvOk d.context d.R.prog d.fn e :=
  (RowOwners.row_facts d.toRowRun).2 e H.mem

theorem Here.clean (H : Here d pre e post s prior) : (evStep d.context (d.captures pre).input e).2 = [] :=
  RowShares.clean_at H.split

theorem Here.mid (H : Here d pre e post s prior) : Mid d pre s (d.captures pre).input s where
  restricts := FirstEvent.Restricts.refl _
  inv := by
    rw [(d.capturePositions pre).2.2.1]
    refine RowOwners.RInv.events (RowOwners.row_facts d.toRowRun).1 (prog := d.R.prog) (fn := d.fn) fun z hz => ?_
    exact (RowOwners.row_facts d.toRowRun).2 z (by rw [H.split]; exact List.mem_append_left _ hz)
  nodup := (RowEdit.prefix_good (d := d.toRowRun) H.cut.1).liveNodup
  res := fun _ => rfl
  same := fun _ _ => rfl

theorem Here.write_at (H : Here d pre e post s prior) {left right : List (SAccess Ty)} {sa : SAccess Ty} {u : Store}
    {w : Written Ty} {ws : List (Written Ty)}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (wr : sa.kind = .write)
    (held : writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length)
      (sa :: right) (w :: ws) = true)
    (at' : d.snapshot ((d.captures pre).accesses + left.length) = some u) :
    ∃ x : RowAccess d.toRowRun, (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length ∧
      x.atEvent pre e sa ∧ x.access.kind = .write ∧ x.before = u ∧
      d.snapshot ((d.captures pre).accesses + (left ++ [sa]).length) = some x.after ∧
      w.leaves d.R.tc (x.after.get? x.access.place) = true ∧
      writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events)
        ((d.captures pre).accesses + (left ++ [sa]).length) right ws = true := by
  obtain ⟨x, count, ev⟩ := H.access inside
  have next := after_eq count
  rw [RowWrites.held_cons, wr] at held
  have both : (w.leaves d.R.tc (leftAt d.snapshot (RowEvent.accesses d.events)
      ((d.captures pre).accesses + left.length)) &&
      writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length + 1)
        right ws) = true := held
  obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp both
  rw [← count, x.left] at here
  exact ⟨x, count, ev, (kind_eq ev).trans wr, before_eq count at', by simpa [Nat.add_assoc] using next, here,
    by simpa [Nat.add_assoc] using rest⟩

theorem Here.read_at (H : Here d pre e post s prior) {left right : List (SAccess Ty)} {sa : SAccess Ty} {u : Store}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (rd : sa.kind = .read)
    (at' : d.snapshot ((d.captures pre).accesses + left.length) = some u) :
    ∃ x : RowAccess d.toRowRun, (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length ∧
      x.atEvent pre e sa ∧ x.before = u ∧
      d.snapshot ((d.captures pre).accesses + (left ++ [sa]).length) = some u ∧
      foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length) =
        u.get? x.access.place ∧ ∃ v, u.get? x.access.place = some v := by
  obtain ⟨x, count, ev⟩ := H.access inside
  have bef := before_eq count at'
  have next := after_eq count
  rw [advance_read x.advance ((kind_eq ev).trans rd), bef] at next
  have found := x.found
  rw [count, bef] at found
  obtain ⟨v, hv⟩ := advance_found x.advance (by rw [kind_eq ev, rd]; exact fun h => nomatch h)
  rw [bef] at hv
  exact ⟨x, count, ev, bef, by simpa [Nat.add_assoc] using next, found, v, hv⟩

/-- The access that writes a whole binding. -/
def bindWrite (n : String) : SAccess Ty := ⟨.write, [bindingLoc n], false, none, none⟩

theorem bind_place {x : RowAccess d.toRowRun} {sa : SAccess Ty} {n : String} (ev : x.atEvent pre e sa)
    (locs : sa.locs = [bindingLoc n]) :
    x.access.place = Place.binding d.f.act n := by
  obtain ⟨_, matched, _⟩ := x.positions.2 _ _ _ ev
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc matched (matched_plain matched (by rw [locs]; simp))
  rw [locs] at hl
  obtain rfl : l = bindingLoc n := List.mem_singleton.mp hl
  exact RowOperands.bindingLoc_place conc

/-- A run of writes of whole bindings leaves every other root, and in each
binding, where they are distinct, what its entry says. -/
theorem Here.binds (H : Here d pre e post s prior) :
    ∀ (ns : List String) {u : Store} {left right : List (SAccess Ty)} {ws rest : List (Written Ty)},
      evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ (ns.map bindWrite ++ right) →
      writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length)
        (ns.map bindWrite ++ right) (ws ++ rest) = true →
      ws.length = ns.length →
      d.snapshot ((d.captures pre).accesses + left.length) = some u →
      ∃ u', d.snapshot ((d.captures pre).accesses + (left ++ ns.map bindWrite).length) = some u' ∧
        (∀ R, (∀ n ∈ ns, R ≠ .binding d.f.act n) → u'.root? R = u.root? R) ∧
        writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events)
          ((d.captures pre).accesses + (left ++ ns.map bindWrite).length) right rest = true ∧
        (ns.Nodup → ∀ (i : Nat) n w, ns[i]? = some n → ws[i]? = some w →
          w.leaves d.R.tc (u'.get? (Place.binding d.f.act n)) = true)
  | [], u, left, right, ws, rest, _, held, len, at' => by
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨u, by simpa using at', fun _ _ => rfl, by simpa using held, fun _ i n w h => by simp at h⟩
  | n :: ns, u, left, right, ws, rest, inside, held, len, at' => by
    cases ws with
    | nil => simp at len
    | cons w ws =>
      obtain ⟨x, _, ev, _, bef, next, here, held1⟩ := H.write_at (left := left) (right := ns.map bindWrite ++ right)
        (sa := bindWrite n) (w := w) (ws := ws ++ rest) (by simpa using inside) rfl (by simpa using held) at'
      have place := bind_place ev rfl
      rw [place] at here
      obtain ⟨u', at2, roots, held2, vals⟩ := H.binds ns (u := x.after) (left := left ++ [bindWrite n])
        (right := right) (ws := ws) (rest := rest) (by simpa using inside) held1 (by simpa using len) next
      refine ⟨u', by simpa using at2, fun R hR => ?_, by simpa using held2, fun nd => ?_⟩
      · have first := RowOperands.advance_root x.advance R fun _ eq =>
          hR n (List.mem_cons_self ..) (eq.symm.trans (congrArg Place.root place))
        rw [roots R fun m hm => hR m (List.mem_cons_of_mem _ hm), first, bef]
      · obtain ⟨notin, nd'⟩ := List.nodup_cons.mp nd
        intro i m w' hm hw
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hw
          subst hm
          subst hw
          have same : u'.get? (Place.binding d.f.act n) = x.after.get? (Place.binding d.f.act n) :=
            RowOperands.get_congr (roots _ fun k hk eq => notin (by
              obtain rfl : n = k := (Root.binding.inj eq).2
              exact hk))
          rw [same]
          exact here
        | succ i =>
          simp only [List.getElem?_cons_succ] at hm hw
          exact vals nd' i m w' hm hw

/-! ## The boundary after the event -/

theorem Here.whole_own (H : Here d pre e post s prior) {n : String} {t : Ty} (hn : n ∈ (d.captures pre).input.live)
    (hd : d.b.decl? n = some (t, .own)) : Whole d s t (Place.binding d.f.act n) := by
  refine ⟨?_, .inl ?_⟩
  · have f := List.all_eq_true.mp H.before.live n hn
    simpa only [hd] using f
  · have ty : RowKept.startTy d (Place.binding d.f.act n).root = some t :=
      RowEditAccess.rootTy_own d d.m.store hd
    unfold RowEdit.addressTy
    rw [ty]
    rfl

theorem Here.whole_open (H : Here d pre e post s prior) {x : String} {t : Ty} {q : Place}
    (hb : x ∈ d.b.openBinders d.j) (hd : d.b.decl? x = some (t, .ref))
    (hs : boundState d.m.store d.f.act x = some q) : Whole d s t q := by
  obtain ⟨o, rfl, _⟩ := OpenStateRootTyped.boundState_eq hs
  refine ⟨H.before.opened x t _ hb hd hs, .inl ?_⟩
  have last := openStateRootTypedFromInput C P Ty d x t _ hb hd hs
  have ty : RowKept.startTy d (.state o) = some t :=
    (congrFun (RowShares.boundary_types d H.before.noBegin d.finalBoundary) (.state o)).symm.trans last
  unfold RowEdit.addressTy
  rw [ty]
  rfl

/-- A reached entry target is whole at its parameter's type, or at its
range's element type, unless it is a constant's. -/
theorem Here.whole_entry (H : Here d pre e post s prior) {p : String} {tp : Ty}
    (hp : (p, tp, BindMode.ref) ∈ d.b.params) (row : d.b.inRow p = true) {sel : Sel}
    (hs : rootSel d.m.store d.f.act (.refParam p) = some sel) {v : Ty}
    (hv : RowFormedStep.placeTy d.R.tc tp sel = some v) {l : Place} (hl : l ∈ sel.places)
    (fit : holdsFitExcept d.R.tc s v l [] = true) (nc : ∀ c, l.root ≠ .constant c)
    (nf : l.root.isFrozen = false) : Whole d s v l := by
  refine ⟨fit, placeAt_of_typed nc nf ?_⟩
  obtain ⟨ks, saved⟩ := rootSel_param hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have ok := List.all_eq_true.mp (EntriesTyped.inputFacts d).2.1 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, row, Bool.not_true, Bool.false_or] at ok
  have bt := ok
  have start : placeTyped d.R.tc d.m.store (RowKept.startTy d) v l = true := by
    rcases Bool.or_eq_true_iff.mp bt with bt | word
    case inr =>
      obtain ⟨q, _, held, word⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
      rw [saved] at held
      cases sel with
      | one z =>
        obtain rfl : l = z := List.mem_singleton.mp hl
        obtain rfl : tp = v := Option.some.inj hv
        cases held
        exact placeTyped_of_word word
      | elems => cases held
    refine placeTyped_of_typed ?_
    cases sel with
    | one q =>
      obtain rfl : l = q := List.mem_singleton.mp hl
      obtain rfl : tp = v := Option.some.inj hv
      simpa only [bindingTyped, saved] using bt
    | elems b es =>
      have el : d.R.tc.elem tp = some v := by
        have h : d.R.tc.rangeElem? tp = some v := hv
        unfold TypeCells.rangeElem? at h
        split at h
        · cases h
        · exact h
      simp only [bindingTyped, saved, el, List.all_eq_true] at bt
      exact bt l hl
  have target : ∀ w, d.m.store.root? (.binding d.f.act (entryName p)) = some w → l ∈ w.targets.getD [] := by
    intro w hw
    rw [saved] at hw
    obtain rfl := Option.some.inj hw
    cases sel with
    | one q => simpa [Held.targets, Sel.places] using hl
    | elems b es => simpa [Held.targets, Sel.places] using hl
  refine d.toRowRun.boundary_invariant
    (Q := fun u => placeTyped d.R.tc u (RowKept.startTy d) v l = true) start (fun x before => ?_) H.cut
  rcases RowKept.edit_of_advance x.advance with eq | ⟨wr, edit, nc'⟩
  · rw [← eq]
    exact before
  · exact edit.place (EntriesTyped.protected_write d row saved (target _ saved) start x wr nc') before

/-- The key sets the reference parameters were passed with stay held from one
boundary of the row to another: no access of the row writes over one
(`RowKeySets.entry_apart`) or writes the binding that holds it [PRE-1,
EFF-5]. -/
private theorem entry_keys_keptWith {pre' : List (Ev Ty)} {u : Store} {prior' : List RowEvent}
    (cut : d.boundary pre s prior) (cut' : d.boundary pre' u prior')
    (backing : Store → String → Held → Prop)
    (keys : PassedKeysHeld d s (backing s))
    (move : ∀ x (e : Held), (∀ q ∈ e.selectors, selectorBacked (s.get? q) = true → selectorBacked (u.get? q) = true) →
      (∀ q ∈ e.selectors, q.root.isFrozen = false → ∀ o, s.get? q = some (.owned (.handle o)) →
        u.get? q = some (.owned (.handle o))) →
      Anchors.ValuesKept s u → backing s x e → backing u x e) :
    PassedKeysHeld d u (backing u) := by
  obtain ⟨_, shared⟩ := d.shared
  have fixed {pre1 : List (Ev Ty)} {v : Store} {prior1 : List RowEvent} (c : d.boundary pre1 v prior1) :
      (∀ name, v.root? (.binding d.f.act (entryName name)) =
        d.m.store.root? (.binding d.f.act (entryName name))) ∧
      ∀ q, EntryKey d.m.store d.b d.f.act q →
        selectorBacked (v.get? q) = selectorBacked (d.m.store.get? q) ∧
          (∀ i, v.get? q = some (.owned (.handle i)) ↔ d.m.store.get? q = some (.owned (.handle i))) := by
    refine d.toRowRun.boundary_invariant (Q := fun v =>
      (∀ name, v.root? (.binding d.f.act (entryName name)) =
        d.m.store.root? (.binding d.f.act (entryName name))) ∧
      ∀ q, EntryKey d.m.store d.b d.f.act q →
        selectorBacked (v.get? q) = selectorBacked (d.m.store.get? q) ∧
          (∀ i, v.get? q = some (.owned (.handle i)) ↔ d.m.store.get? q = some (.owned (.handle i))))
      ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => .rfl⟩⟩
      (fun x before => ⟨fun name => (RowPrefixReferencesProof.entry_binding d x name).trans (before.1 name),
        fun q entry => ?_⟩) c
    obtain ⟨back, handle⟩ := before.2 q entry
    rcases RowKept.edit_of_advance x.advance with eq | ⟨wr, edit, _⟩
    · rw [← eq]
      exact ⟨back, handle⟩
    · have apart := RowKeySets.entry_apart d shared.2.2 x wr entry
      have head := edit.head (q := q) (by rw [apart]; exact Bool.false_ne_true)
      exact ⟨head.backed_eq.trans back, fun i => ⟨fun get => (handle i).mp (head.handle_back get),
        fun get => RowKept.SameHead.handle head ((handle i).mpr get)⟩⟩
  obtain ⟨rootsS, backS⟩ := fixed cut
  obtain ⟨rootsU, backU⟩ := fixed cut'
  intro p hp held root
  have start := (rootsU p.1).symm.trans root
  have here := keys p hp held ((rootsS p.1).trans start)
  obtain ⟨_, pathS, _⟩ := cut.2.2
  obtain ⟨_, pathU, _⟩ := cut'.2.2
  have entry : ∀ q ∈ held.selectors, EntryKey d.m.store d.b d.f.act q := fun q hq => ⟨p, hp, held, start, hq⟩
  exact ⟨move p.1 held
    (fun q hq back => by rw [(backU q (entry q hq)).1, ← (backS q (entry q hq)).1]; exact back)
    (fun q hq _ i get => ((backU q (entry q hq)).2 i).mpr (((backS q (entry q hq)).2 i).mp get))
    (.of_roots ((RowEdit.prefix_frozen pathU).trans (RowEdit.prefix_frozen pathS).symm)) here.1, here.2⟩

theorem entry_keys_kept {pre' : List (Ev Ty)} {u : Store} {prior' : List RowEvent}
    (cut : d.boundary pre s prior) (cut' : d.boundary pre' u prior') (keys : EntryKeySetsHeld d s) :
    EntryKeySetsHeld d u := by
  obtain ⟨_, pathS, _⟩ := cut.2.2
  obtain ⟨_, pathU, _⟩ := cut'.2.2
  exact ⟨entry_keys_keptWith cut cut' (fun v _ e => selectorRootsLive d.R.lent v e = true) keys.keys
    (fun _ _ => Anchors.live_moved),
    keys.closed.same (RowEdit.frozen_root ((RowEdit.prefix_frozen pathU).trans (RowEdit.prefix_frozen pathS).symm))⟩

theorem saved_keys_kept {pre' : List (Ev Ty)} {u : Store} {prior' : List RowEvent}
    (cut : d.boundary pre s prior) (cut' : d.boundary pre' u prior') (keys : PassedKeysHeld d s (SavedBacking d.b s)) :
    PassedKeysHeld d u (SavedBacking d.b u) := by
  exact entry_keys_keptWith cut cut' (SavedBacking d.b) keys
    (fun _ _ keep _ _ old q mem demand => keep q mem (old q mem demand))

/-- The event leaves all three classes of places whole, including when
there is no further event in the node. -/
def WholeBoundary (r : RowRun C P Ty) (pre : List (Ev Ty)) (u : Store) : Prop :=
  liveFit r.R.tc u r.b r.f.act [] (r.captures pre).input = true ∧
  entryTargetsFit r.R.tc u r.b r.f.act [] = true ∧
  ∀ x t q, x ∈ r.b.openBinders r.j → r.b.decl? x = some (t, .ref) →
    boundState r.m.store r.f.act x = some q →
    holdsFitExcept r.R.tc u t q [] = true

/-- Each newly live binding fits and the event preserves the other bases. -/
theorem Here.shaped_of (H : Here d pre e post s prior) {u : Store} {prior' : List RowEvent}
    (cut' : d.boundary (pre ++ [e]) u prior') (names bound : List String)
    (live : ∀ n ∈ (evStep d.context (d.captures pre).input e).1.live, n ∈ bound ∨ n ∈ names)
    (sub : ∀ n ∈ names, n ∈ (d.captures pre).input.live)
    (new : ∀ n ∈ bound, ∀ t, d.b.decl? n = some (t, .own) →
      holdsFitExcept d.R.tc u t (Place.binding d.f.act n) [] = true)
    (keeps : Keeps d names s u) : WholeBoundary d.toRowRun (pre ++ [e]) u := by
  have params := (RowFormedStep.refs_at cut').1
  have consts : ConstantsKept.ConstsSame d.m.store u :=
    d.toRowRun.boundary_invariant (Q := ConstantsKept.ConstsSame d.m.store) (ConstantsKept.ConstsSame.refl _)
      (fun x h => h.trans (RowFormedStep.advance_consts x.advance)) cut'
  unfold WholeBoundary
  refine ⟨?_, ?_, ?_⟩
  · unfold liveFit
    rw [List.all_eq_true]
    intro n hn
    rw [RowShares.input_append] at hn
    cases hd : d.b.decl? n with
    | none => rfl
    | some tm =>
      obtain ⟨t, m⟩ := tm
      cases m with
      | ref => rfl
      | own =>
        show holdsFitExcept d.R.tc u t (Place.binding d.f.act n) [] = true
        rcases live n hn with b | mem
        · exact new n b t hd
        · exact (keeps t _ (.inl ⟨n, mem, rfl⟩) (H.whole_own (sub n mem) hd)).1
  · unfold entryTargetsFit
    rw [List.all_eq_true]
    rintro ⟨p, tp, m⟩ hp
    cases m with
    | own => rfl
    | ref =>
      cases row : d.b.inRow p with
      | false => simp [row]
      | true =>
        have before := List.all_eq_true.mp H.before.entries _ hp
        have fit : selFitsExcept d.R.tc s [] tp (rootSel d.m.store d.f.act (.refParam p)) = true := by
          rw [← H.before.params p]
          simpa [row] using before
        have goal : selFitsExcept d.R.tc u [] tp (rootSel u d.f.act (.refParam p)) = true := by
          rw [params p]
          cases hs : rootSel d.m.store d.f.act (.refParam p) with
          | none =>
            rw [hs] at fit
            exact fit
          | some sel =>
            rw [hs] at fit
            obtain ⟨v, hv, each⟩ := RowFormedStep.selFits_iff.mp fit
            refine RowFormedStep.selFits_iff.mpr ⟨v, hv, fun l hl => ?_⟩
            by_cases constant : ∃ c, l.root = .constant c
            · obtain ⟨c, hc⟩ := constant
              refine FitEdit.fit_of_same (RowOperands.get_congr ?_) (each l hl)
              rw [hc]
              exact (consts c).trans (H.before.consts c).symm
            cases nf : l.root.isFrozen with
            | true =>
              have still : ∀ {v : Store} {later : List RowEvent}, ∀ {pre' : List (Ev Ty)}, d.boundary pre' v later →
                  v.frozenRoots = d.m.store.frozenRoots := fun c =>
                d.toRowRun.boundary_invariant (Q := fun v => v.frozenRoots = d.m.store.frozenRoots) rfl
                  (fun x h => (RowEdit.advance_frozen x.advance).trans h) c
              refine FitEdit.fit_of_same (RowOperands.get_congr ?_) (each l hl)
              obtain ⟨o, root⟩ : ∃ o, l.root = .frozen o := by
                cases root : l.root <;> simp [root, Root.isFrozen] at nf
                exact ⟨_, rfl⟩
              rw [root]
              exact RowEdit.frozen_root ((still cut').trans (still H.cut).symm) o
            | false =>
              have hole := EntryOccupancy.target_hole d row (EntryOccupancy.rootSel_targets hs l hl)
              exact (keeps v l (.inr (List.mem_append_left _ hole))
                (H.whole_entry hp row hs hv hl (each l hl) (fun c hc => constant ⟨c, hc⟩) nf)).1
        simpa [row] using goal
  · intro x t q hb hd ho
    exact (keeps t q (.inr (List.mem_append_right _ (List.mem_filterMap.mpr ⟨x, hb, ho⟩))) (H.whole_open hb hd ho)).1

/-- The store after the event's accesses is the boundary's. -/
theorem finish {u u' : Store} {prior' : List RowEvent} {L : List (SAccess Ty)}
    (cut' : d.boundary (pre ++ [e]) u prior')
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = L)
    (at' : d.snapshot ((d.captures pre).accesses + L.length) = some u') : u' = u := by
  have snap : d.snapshot (d.captures (pre ++ [e])).accesses = some u :=
    (d.toRowRun.position_of_boundary _ _ _ cut').2.2.2.1
  rw [RowShares.accesses_event, inside, at'] at snap
  exact Option.some.inj snap

/-- An event whose last accesses write only the whole bindings `all`: those
the body declares own-mode fit, and the event keeps the other places of
`names` and the entry targets up to them. -/
theorem Here.shaped_roots (H : Here d pre e post s prior) {u u1 : Store}
    {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') (names : List String)
    (sub : ∀ n ∈ names, n ∈ (d.captures pre).input.live) (keeps : Keeps d names s u1)
    (all : List String) (roots : ∀ R, (∀ n ∈ all, R ≠ .binding d.f.act n) → u.root? R = u1.root? R)
    (live : ∀ n ∈ (evStep d.context (d.captures pre).input e).1.live, n ∈ all ∨ n ∈ names)
    (new : ∀ n ∈ all, ∀ t, d.b.decl? n = some (t, .own) →
      holdsFitExcept d.R.tc u t (Place.binding d.f.act n) [] = true) : WholeBoundary d.toRowRun (pre ++ [e]) u := by
  refine H.shaped_of cut' (names.filter fun n => !all.contains n) all (fun n hn => ?_) (fun n hn => ?_) new ?_
  · by_cases mem : n ∈ all
    · exact .inl mem
    · refine .inr (List.mem_filter.mpr ⟨(live n hn).resolve_left mem, ?_⟩)
      simpa using mem
  · exact sub n (List.mem_filter.mp hn).1
  · refine (keeps.mono fun n hn => (List.mem_filter.mp hn).1).trans (Keeps.roots fun Z b => ?_)
    refine roots _ fun n hn eq => ?_
    rcases b with ⟨m, hm, rfl⟩ | hz
    · obtain rfl : m = n := (Root.binding.inj eq).2
      have h := (List.mem_filter.mp hm).2
      simp [hn] at h
    · have out := entry_outside d hz
      rw [outsideAct, eq] at out
      simp at out

/-- An event whose accesses after its operands write only the whole bindings
`all`. -/
theorem Here.shaped_binds (H : Here d pre e post s prior) {u u1 : Store}
    {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') {a : AState Ty} (M : Mid d pre s a u1)
    (all : List String) (roots : ∀ R, (∀ n ∈ all, R ≠ .binding d.f.act n) → u.root? R = u1.root? R)
    (live : ∀ n ∈ (evStep d.context (d.captures pre).input e).1.live, n ∈ all ∨ n ∈ a.live)
    (new : ∀ n ∈ all, ∀ t, d.b.decl? n = some (t, .own) →
      holdsFitExcept d.R.tc u t (Place.binding d.f.act n) [] = true) : WholeBoundary d.toRowRun (pre ++ [e]) u :=
  H.shaped_roots cut' a.live M.restricts.live M.keeps all roots live new

theorem Here.live_from (H : Here d pre e post s prior) {n : String}
    (hn : n ∈ (evStep d.context (d.captures pre).input e).1.live) :
    n ∈ e.valueWrites ∨ (n ∈ (d.captures pre).input.live ∧
      ∀ p, Leaf.use p .move ∈ e.operands → ownRoot d.context p ≠ some n) :=
  (Occupancy.live_after_event d.context _ H.mid.nodup e H.clean).2 n hn

/-- A machine name is declared own-mode by no body. -/
theorem machine_none {n : String} (h : machineName n = true) {t : Ty} {m : BindMode} :
    d.b.decl? n ≠ some (t, m) := by
  intro hd
  rw [RowOperands.decl_not_machine d.toRowRun hd] at h
  cases h

/-! ## Events that write only whole bindings -/

omit [DecidableEq Ty] in
/-- The operand places of a source are the event's. -/
theorem src_places {src : Src Ty} : ∀ l ∈ src.leaves, ∀ p m, l = .use p m → p ∈ src.places := by
  intro l hl p m eq
  subst eq
  exact List.mem_filterMap.mpr ⟨_, hl, rfl⟩

theorem Here.source_step (H : Here d pre e post s prior) (src : Src Ty) {right : List (SAccess Ty)}
    (places : ∀ p ∈ src.places, p ∈ e.places)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e =
      src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ right)
    (clean : (useLeaves d.context (d.captures pre).input src.leaves).2 = []) :
    ∃ u1, Mid d pre s (useLeaves d.context (d.captures pre).input src.leaves).1 u1 ∧
      d.snapshot ((d.captures pre).accesses +
        (src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input)).length) = some u1 ∧
      ∀ w t, srcTyped d.R.tc d.b t src = true →
        srcGives d.R.tc src (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
          (d.captures pre).accesses src.leaves) w = true →
        ∃ v m, w = .owned v ∧ fitsF d.R.tc m t v [] = true := by
  obtain ⟨u1, M1, at1, len, good⟩ := H.leaves_step src.leaves H.mid (left := []) (right := right) (rs := [])
    (fun l hl p m eq => places p (src_places l hl p m eq)) (by simpa using inside) (by simpa using H.start) clean
  refine ⟨u1, M1, by simpa using at1, fun w t typed gives => ?_⟩
  exact FitEdit.source_fit typed gives len (fun i v h hl hv => (good i _ h hl hv).1 v rfl)
    (fun i l h t' hl hv ht => (good i l (some h) hl hv).2 h t' rfl ht)

theorem Here.init {x : String} {src : Src Ty} (H : Here d pre (.init x src) post s prior)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.init x src]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.init x src]) u := by
  have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.init x src) =
      src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ ([x].map bindWrite ++ []) := rfl
  obtain ⟨u1, M1, at1, good⟩ := H.source_step src (fun p hp => hp) inside H.clean
  have held := H.held
  rw [inside, RowWrites.held_skip (RowWrites.noWrites_leaves _ _ _)] at held
  obtain ⟨u2, at2, roots, _, vals⟩ := H.binds [x] (right := []) (rest := [])
    (ws := [.source src (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      (d.captures pre).accesses src.leaves)]) inside held rfl at1
  obtain rfl := finish cut' (inside.trans (by simp)) at2
  refine H.shaped_binds cut' M1 [x] roots (fun n hn => ?_) (fun n hn t hd => ?_)
  · have h : n ∈ ((writeEffect d.context (useLeaves d.context (d.captures pre).input src.leaves).1
        (wholeOf x)).bind x).live := hn
    rcases RowOwners.sub_bind h with h | rfl
    · exact .inr (RowOwners.sub_write h)
    · exact .inl (List.mem_singleton.mpr rfl)
  · obtain rfl := List.mem_singleton.mp hn
    have val := vals (by simp) 0 n _ rfl rfl
    have typed : srcTyped d.R.tc d.b t src = true := by
      have h := H.typed
      simp only [evTyped, hd] at h
      exact h
    have val' : (u2.get? (Place.binding d.f.act n)).any (srcGives d.R.tc src _) = true := val
    cases hw : u2.get? (Place.binding d.f.act n) with
    | none => simp [hw] at val'
    | some w =>
      rw [hw] at val'
      obtain ⟨v, m, rfl, fit⟩ := good w t typed val'
      exact FitEdit.fit_of_get hw fit

/-- A selection's or a destructuring's binders. -/
theorem Here.arm {l : Leaf Ty} {v : Option Nat} {bs : List (String × Nat)} {cov : List Nat} {operand : Option Held}
    (H : Here d pre e post s prior)
    (places : ∀ p m, l = .use p m → p ∈ e.places) (operands : e.operands = [l])
    (writes : e.valueWrites = bs.map Prod.fst)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e =
      leafAccesses d.widths d.context (d.captures pre).input l ++ ((bs.map Prod.fst).map bindWrite ++
        (if l.consumes then cov.map (coverName pre.length) else []).map bindWrite))
    (value : leafValue d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      (d.captures pre).accesses l = operand)
    (entries : evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses e =
      bs.map (fun b => Written.value (heldPart operand b.2)) ++
        (if l.consumes then cov else []).map fun i => Written.value (heldPart operand i))
    (clean : (useLeaf d.context (d.captures pre).input l).2 = [])
    (typed : armFieldsTyped d.R.tc d.b l v bs cov = true)
    (variant : ∀ n w, v = some n → operand = some (.owned w) → ∃ hp ps, w = .agg hp n ps)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [e]) u := by
  obtain ⟨u1, M1, at1, good⟩ := H.use_step H.mid (left := []) l places inside (by simpa using H.start) clean
  have held := H.held
  rw [entries, inside, RowWrites.held_skip (RowOwners.noWrites_leaf _ _ _)] at held
  obtain ⟨u2, at2, roots, held2, vals⟩ := H.binds (bs.map Prod.fst) inside held (by simp) (by simpa using at1)
  generalize hc : (if l.consumes then cov.map (coverName pre.length) else []) = covers at *
  have machine : ∀ n ∈ covers, machineName n = true := by
    intro n hn
    rw [← hc] at hn
    split at hn
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      exact WholeNames.machineName_coverName _ _
    · simp at hn
  obtain ⟨u3, at3, roots', _, _⟩ := H.binds covers (right := []) (rest := [])
    (ws := (if l.consumes then cov else []).map fun i => Written.value (heldPart operand i))
    (by simpa using inside) (by simpa using held2) (by rw [← hc]; cases l.consumes <;> simp) at2
  obtain rfl := finish cut' (inside.trans (by simp)) at3
  refine H.shaped_binds cut' M1 (bs.map Prod.fst ++ covers) (fun R hR => ?_) (fun n hn => ?_)
    (fun n hn t hd => ?_)
  · rw [roots' R fun n hn => hR n (List.mem_append_right _ hn), roots R fun n hn => hR n (List.mem_append_left _ hn)]
  · rcases H.live_from hn with h | ⟨h, moved⟩
    · rw [writes] at h
      exact .inl (List.mem_append_left _ h)
    · rcases RowOwners.leaf_keep d.context _ l h with h | ⟨p, rfl, hp⟩
      · exact .inr h
      · exact absurd hp (moved p (by rw [operands]; exact List.mem_singleton.mpr rfl))
  · rcases List.mem_append.mp hn with hb | hb
    rotate_left
    · exact absurd hd (machine_none (machine n hb))
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp hb
    cases l with
    | lit v => simp [armFieldsTyped] at typed
    | use q um =>
      have nodup : (bs.map Prod.fst).Nodup := by
        have h := typed
        simp only [armFieldsTyped] at h
        split at h
        · cases h
        · simp only [Bool.and_eq_true, fieldBindersFormed, decide_eq_true_eq] at h
          exact h.1.1.1.1
      obtain ⟨T, hT⟩ : ∃ T, d.b.placeTy d.R.tc q = some T := by
        cases h : d.b.placeTy d.R.tc q with
        | none => simp [armFieldsTyped, h] at typed
        | some T => exact ⟨T, rfl⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      have val := vals nodup k x (.value (heldPart operand i)) (by simp [hk])
        (by simp [hk])
      have same : u3.get? (Place.binding d.f.act x) = u2.get? (Place.binding d.f.act x) := by
        refine RowOperands.get_congr (roots' _ fun n hn eq => ?_)
        obtain rfl : x = n := (Root.binding.inj eq).2
        exact machine_none (machine x hn) hd
      simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at val
      obtain ⟨isSome, stored⟩ := val
      have good' : LeafGood d (.use q um) operand := by
        have h := good
        simp only [List.length_nil, Nat.add_zero] at h
        rw [value] at h
        exact h
      cases operand with
      | none => simp [heldPart] at isSome
      | some w =>
        obtain ⟨o, m, rfl, fit⟩ := good'.2 w T rfl (by simp [leafTyped, hT])
        obtain ⟨t', hd', part⟩ := FitEdit.arm_fit typed hT ⟨m, fit⟩ (fun n eq => variant n o eq rfl) hx
        obtain rfl : t = t' := (Prod.mk.inj (Option.some.inj (hd.symm.trans hd'))).1
        simp only [heldPart] at stored
        cases ho : o.at? [i] with
        | none => simp [heldPart, ho] at isSome
        | some w =>
          rw [ho] at stored
          obtain ⟨m', fit'⟩ := part w ho
          exact FitEdit.fit_of_get (same.trans stored) fit'

theorem Here.select {l : Leaf Ty} {v : Nat} {bs : List (String × Nat)} {cov : List Nat}
    (H : Here d pre (.select l v bs cov) post s prior)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.select l v bs cov]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.select l v bs cov]) u := by
  refine H.arm (l := l) (v := some v) (bs := bs) (cov := cov) ?_ rfl rfl ?_ rfl ?_
    (RowEditEvents.select_shape _ _ _ _ _ _ H.clean).1 H.typed ?_ cut'
  · intro p m eq
    subst eq
    exact List.mem_singleton.mpr rfl
  · cases hc : l.consumes <;>
      (simp only [evAccesses, hc, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.map_map, List.map_nil]
        <;> rfl)
  · cases hc : l.consumes <;>
      (simp only [evWrites, hc, Bool.false_eq_true, ↓reduceIte, List.map_nil] <;> rfl)
  · intro n w eq hw
    obtain rfl := Option.some.inj eq
    have h := (d.toRowRun.event_writes H.split).1
    simp only [variantHeld, hw] at h
    cases w with
    | agg hp tag ps =>
      have h' : (tag == v) = true := h
      obtain rfl := beq_iff_eq.mp h'
      exact ⟨hp, ps, rfl⟩
    | _ => simp at h

theorem Here.destructure {l : Leaf Ty} {bs : List (String × Nat)} {cov : List Nat}
    (H : Here d pre (.destructure l bs cov) post s prior)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.destructure l bs cov]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.destructure l bs cov]) u := by
  refine H.arm (l := l) (v := none) (bs := bs) (cov := cov) ?_ rfl rfl ?_ rfl ?_
    (RowEditEvents.destructure_shape _ _ _ _ _ H.clean).1 H.typed (fun n w eq => by cases eq) cut'
  · intro p m eq
    subst eq
    exact List.mem_singleton.mpr rfl
  · cases hc : l.consumes <;>
      (simp only [evAccesses, hc, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.map_map, List.map_nil]
        <;> rfl)
  · cases hc : l.consumes <;>
      (simp only [evWrites, hc, Bool.false_eq_true, ↓reduceIte, List.map_nil] <;> rfl)

/-- An event that reads, and binds only references. -/
theorem Here.refs (H : Here d pre e post s prior) {rs : List (SAccess Ty)} (ns : List String)
    (reads : RowEditEvents.AllRead rs)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = rs ++ (ns.map bindWrite ++ []))
    (len : (evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses e).length = ns.length)
    (writes : e.valueWrites = []) (refs : ∀ n ∈ ns, d.b.isRef n = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [e]) u := by
  have at1 := H.reads_keep rs [] (ns.map bindWrite ++ []) reads inside (by simpa using H.start)
  have held := H.held
  have quiet : RowOwners.NoWrites rs := fun a ha => by rw [reads a ha]; exact fun h => nomatch h
  rw [inside, RowWrites.held_skip quiet] at held
  generalize evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
    (d.captures pre).accesses e = W at held len
  obtain ⟨u2, at2, roots, _, _⟩ := H.binds ns (right := []) (ws := W) (rest := []) inside (by simpa using held)
    len (by simpa using at1)
  obtain rfl := finish cut' (inside.trans (by simp)) at2
  refine H.shaped_binds cut' H.mid ns roots (fun n hn => ?_) (fun n hn t hd => ?_)
  · rcases H.live_from hn with h | ⟨h, _⟩
    · rw [writes] at h
      cases h
    · exact .inr h
  · obtain ⟨t', hd'⟩ := RowOperands.isRef_decl (refs n hn)
    rw [hd] at hd'
    cases hd'

/-- A run of reads. -/
theorem Here.reads (H : Here d pre e post s prior)
    (reads : RowEditEvents.AllRead (evAccesses d.widths d.context (d.captures pre).input pre.length e))
    (empty : evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses e = []) (writes : e.valueWrites = [])
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [e]) u :=
  H.refs [] reads (by simp) (by rw [empty]; rfl) writes (fun n hn => by cases hn) cut'

theorem Here.formRef {r : String} {p : RPlace Ty} (H : Here d pre (.formRef r p) post s prior)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.formRef r p]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.formRef r p]) u := by
  refine H.refs [r] (RowEditEvents.allRead_resolveAccesses d.context (d.captures pre).input p) rfl rfl rfl
    (fun n hn => ?_) cut'
  obtain rfl := List.mem_singleton.mp hn
  have h := H.typed
  simp only [evTyped] at h
  split at h
  · rename_i hd _
    simp [Body.isRef, hd]
  · cases h

theorem Here.formEntries {r : String} {m ks : RPlace Ty} {i : Sym}
    (H : Here d pre (.formEntries r m ks i) post s prior) {u : Store} {prior' : List RowEvent}
    (cut' : d.boundary (pre ++ [.formEntries r m ks i]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.formEntries r m ks i]) u := by
  have reads : RowEditEvents.AllRead (resolveAccesses d.widths d.context (d.captures pre).input m ++
      resolveAccesses d.widths d.context (d.captures pre).input ks ++
      [(⟨.read, resolve (d.captures pre).input ks, false, some ks, none⟩ : SAccess Ty)]) :=
    .append (.append (RowEditEvents.allRead_resolveAccesses _ _ m) (RowEditEvents.allRead_resolveAccesses _ _ ks))
      fun a ha => by rw [List.mem_singleton.mp ha]
  refine H.refs [r] reads ?_ rfl rfl (fun n hn => ?_) cut'
  · simp [evAccesses, bindWrite]
  · obtain rfl := List.mem_singleton.mp hn
    have h := H.typed
    simp only [evTyped] at h
    split at h
    · rename_i hd _ _
      simp [Body.isRef, hd]
    · cases h

theorem Here.formRange {r : String} {b : RPlace Ty} {lo hi : Sym} (H : Here d pre (.formRange r b lo hi) post s prior)
    {u : Store} {prior' : List RowEvent}
    (cut' : d.boundary (pre ++ [.formRange r b lo hi]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.formRange r b lo hi]) u := by
  have h := H.typed
  simp only [evTyped] at h
  split at h
  · rename_i t tb hd ht
    have ht' : d.context.body.placeTy d.context.tc b = some tb := ht
    refine H.refs [r] (RowEditEvents.allRead_resolveAccesses (kw := d.widths) d.context (d.captures pre).input
      (b.extend [.range tb lo hi])) ?_ ?_ rfl (fun n hn => ?_) cut'
    · simp only [evAccesses, ht']
      rfl
    · simp [evWrites, ht']
    · obtain rfl := List.mem_singleton.mp hn
      simp [Body.isRef, hd]
  · cases h

theorem Here.selectRef {p : RPlace Ty} {v : Nat} {bs : List (String × Nat)}
    (H : Here d pre (.selectRef p v bs) post s prior) {u : Store} {prior' : List RowEvent}
    (cut' : d.boundary (pre ++ [.selectRef p v bs]) u prior') : WholeBoundary d.toRowRun (pre ++ [.selectRef p v bs]) u := by
  refine H.refs (bs.map Prod.fst)
    (RowEditEvents.allRead_resolveAccesses (kw := d.widths) d.context (d.captures pre).input p) ?_ ?_ rfl (fun n hn => ?_) cut'
  · simp only [evAccesses, List.append_nil, List.map_map]
    rfl
  · simp [evWrites]
  · obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp hn
    have h := H.typed
    simp only [evTyped, Bool.and_eq_true] at h
    have h2 := h.2
    split at h2
    · simp only [Bool.and_eq_true, List.all_eq_true] at h2
      have h3 := h2.2 (x, i) hx
      try dsimp only at h3
      split at h3
      · rename_i hd
        simp [Body.isRef, hd]
      · cases h3
    · cases h2

theorem Here.read {p : RPlace Ty} (H : Here d pre (.read p) post s prior) {u : Store}
    {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.read p]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.read p]) u := by
  refine H.reads (fun a ha => ?_) rfl rfl cut'
  have ha' : a ∈ resolveAccesses d.widths d.context (d.captures pre).input p ++
      valueRead d.widths d.context (d.captures pre).input p := ha
  rcases List.mem_append.mp ha' with h | h
  · exact RowEditEvents.allRead_resolveAccesses _ _ p a h
  · exact valueRead_read h

theorem Here.storeRef {r : String} {p : RPlace Ty} (H : Here d pre (.storeRef r p) post s prior)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.storeRef r p]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.storeRef r p]) u :=
  H.reads (fun a ha => by cases ha) rfl rfl cut'

/-- A whole place is below a root the stack types. -/
theorem whole_root {u : Store} {T : Ty} {Z : Place} (whole : Whole d u T Z) :
    ∃ t, RowKept.startTy d Z.root = some t := by
  rcases whole.2 with ty | ⟨_, word⟩
  · exact root_typed ty
  · obtain ⟨z, ws, _, rfl, _, base⟩ := wordPos_iff.mp word
    exact root_typed (q := z) base

/-- A cell's word, read or claimed: no whole place is in it. -/
theorem Here.decide {h : RPlace Ty} {claim : Bool} (H : Here d pre (.decide h claim) post s prior)
    {u : Store} {prior' : List RowEvent}
    (cut' : d.boundary (pre ++ [.decide h claim]) u prior') : WholeBoundary d.toRowRun (pre ++ [.decide h claim]) u := by
  have reads : RowEditEvents.AllRead (resolveAccesses d.widths d.context (d.captures pre).input h ++
      [(⟨.read, resolve (d.captures pre).input h, false, some h, none⟩ : SAccess Ty)]) :=
    .append (RowEditEvents.allRead_resolveAccesses _ _ h) fun a ha => by rw [List.mem_singleton.mp ha]
  have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.decide h claim) =
      (resolveAccesses d.widths d.context (d.captures pre).input h ++
        [⟨.read, resolve (d.captures pre).input h, false, some h, none⟩]) ++
      [⟨if claim then .write else .read, [], false, none, some (.word h claim)⟩] := by
    simp [evAccesses]
  have at1 := H.reads_keep _ [] _ reads inside (by simpa using H.start)
  obtain ⟨x, count, ev⟩ := H.access inside
  obtain rfl := before_eq count (by simpa using at1)
  obtain ⟨o, place⟩ := Access.word_of (matched_word (x.positions.2 _ _ _ ev).2.1 rfl).2.1
  obtain rfl := finish cut' inside (by rw [List.length_append]; exact after_eq count)
  refine H.shaped_of cut' (d.captures pre).input.live [] (fun n hn => ?_) (fun _ hn => hn)
    (fun n hn => by cases hn) fun T Z _ whole => Whole.same (RowOperands.advance_root x.advance _ fun _ eq => ?_) whole
  · rcases H.live_from hn with hn | ⟨hn, _⟩
    · cases hn
    · exact .inr hn
  · obtain ⟨t, typed⟩ := whole_root whole
    rw [← eq, place] at typed
    simp [RowKept.startTy, SeqRun.rootTy, stackRootTy] at typed

theorem args_keep (c : Ctx Ty) : ∀ (args : List (Arg Ty)) (a : AState Ty) (rs : List OwnRejection) {y : String},
    y ∈ a.live → y ∈ (RowEditEvents.argsFrom c args a rs).1.live ∨
      ∃ p, Leaf.use p .move ∈ ownOperands args ∧ ownRoot c p = some y
  | [], _, _, _, h => .inl h
  | .own l :: args, a, rs, y, h => by
    rw [RowEditEvents.argsFrom_own]
    rcases RowOwners.leaf_keep c a l h with h | ⟨p, rfl, hp⟩
    · rcases args_keep c args _ _ h with h | ⟨p, hp, ho⟩
      · exact .inl h
      · exact .inr ⟨p, by
          simp only [ownOperands, List.filterMap_cons] at hp ⊢
          exact List.mem_cons_of_mem _ hp, ho⟩
    · exact .inr ⟨p, by simp [ownOperands], hp⟩
  | .ref p :: args, a, rs, y, h => by
    rw [RowEditEvents.argsFrom_ref]
    rcases args_keep c args _ _ h with h | ⟨p, hp, ho⟩
    · exact .inl h
    · exact .inr ⟨p, by simp only [ownOperands, List.filterMap_cons] at hp ⊢; exact hp, ho⟩

theorem Here.tailCall {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : List String}
    (H : Here d pre (.call fn args writes dest true) post s prior) {u : Store}
    {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.call fn args writes dest true]) u prior') :
    WholeBoundary d.toRowRun (pre ++ [.call fn args writes dest true]) u := by
  have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true) =
      args.flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input) ++ [] := by
    rw [RowOperands.call_accesses, List.append_nil]
  have clean := RowOperands.args_clean d H.split
  rw [← (d.capturePositions pre).2.2.1] at clean
  obtain ⟨u1, M1, at1⟩ := H.args_step args H.mid (left := []) (rs := []) (fun l hl p m eq => by
      subst eq
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hl, rfl⟩)) inside (by simpa using H.start) clean
  have noDest : dest = [] := by
    have h := H.typed
    simp only [evTyped] at h
    split at h
    · have h := (Bool.and_eq_true_iff.mp h).2
      simpa using h
    · cases h
  subst noDest
  obtain rfl := finish cut' (inside.trans (List.append_nil _)) (by simpa using at1)
  refine H.shaped_binds cut' M1 [] (fun _ _ => rfl) (fun n hn => ?_) (fun n hn => by cases hn)
  rcases H.live_from hn with h | ⟨h, moved⟩
  · cases h
  · rcases args_keep d.context args _ [] h with h | ⟨p, hp, ho⟩
    · exact .inr h
    · exact absurd ho (moved p hp)

end Row

end Kernel.RowShape
