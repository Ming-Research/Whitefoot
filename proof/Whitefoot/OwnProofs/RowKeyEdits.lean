module

public import Whitefoot.OwnProofs.KeySetEdges
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.StatesApart

/-!
# Part L4, block D. An access keeps the key sets of a surviving reference [REF-2, PRE-1]

A location the analysis holds a reference to depend on selects a key set
under a valuation of the key set's own (`KeySets.Reads`). The judgment tests
each such location at every write and consumption of an event, for the place
itself and not only for a place above it, so an access of an event the
reference survives covers no key set the location selects, and the location
selects the same key set after it. The comparison is the one the targets use
(`rowComparisonSound`), read under the key set's valuation: the answers hold
under it (`ProvesHolds`), the entries that ground an answer name no symbol,
and the access's own location names no identity of a key set
(`SelectorIdentities`).
-/

@[expose] public section


namespace Kernel.RowKeyEdits

variable {kw : ReadWidths}

open Joins RowShares KeySets

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val v : Valuation} {s : Store} {act : ActId}

/-! ## The comparison under a key set's valuation -/

omit [DecidableEq Ty] in
theorem row_syms (e : RowPath) : ∀ i ∈ (e.place (Ty := Ty)).steps.flatMap StepR.syms, False := by
  intro i hi
  obtain ⟨x, hx, hs⟩ := List.mem_flatMap.mp hi
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  cases y <;> simp [RowStep.toStepR, StepR.syms] at hs

omit [DecidableEq Ty] in
theorem covering_vals {p q : RPlace Ty} (hp : concretize tc v s act p = concretize tc val s act p)
    (hq : concretize tc v s act q = concretize tc val s act q) :
    coveringPathsApart tc v s act p q = coveringPathsApart tc val s act p q := by
  simp only [coveringPathsApart, clearOfLength, Query.holds, hp, hq]

/-- The covering entries behind an answer name no symbol, so they ground it
under every valuation. -/
theorem ground_vals (pr : Query Ty → Bool) (b : Body Ty) (p q : RPlace Ty) :
    apartGround tc pr b v s act p q = apartGround tc pr b val s act p q := by
  have path (e : RowPath) : concretize tc v s act e.place = concretize tc val s act e.place :=
    concretize_congr _ fun i hi => (row_syms e i hi).elim
  have constant (c : String) : concretize tc v s act (⟨.constant c, []⟩ : RPlace Ty) =
      concretize tc val s act ⟨.constant c, []⟩ := rfl
  have rows (e f : RowPath) : coveringPathsApart tc v s act e.place f.place =
      coveringPathsApart tc val s act e.place f.place := covering_vals (path e) (path f)
  have mixed (e : RowPath) (c : String) : coveringPathsApart tc v s act e.place ⟨.constant c, []⟩ =
      coveringPathsApart tc val s act e.place ⟨.constant c, []⟩ := covering_vals (path e) (constant c)
  unfold apartGround
  simp only [rows, mixed]

/-- A location with no key set's identity selects the same under a key set's
valuation and under the map read at the key set. -/
theorem selects_plain {n : Nat} {l : Loc Ty} (plain : SelectorIdentities.Plain n l) (vals : KeyVals val v)
    {G : TargetMap} (q : Place) {x : Sel} (h : l.selectsUnder tc val s act G x) :
    l.selectsUnder tc v s act (G.atKey q) x := by
  have same : ∀ i ∈ l.syms, v i = val i := fun i hi => vals i (plain.1 i hi)
  refine ⟨h.1, ?_, ?_⟩
  · rw [locHolds_congr (v := v) (w := val) l _ _ (fun i hi => same i (Loc.mem_syms_of_known hi))]
    exact h.2.1
  · cases l with
    | path => trivial
    | cover a t suf _ =>
      obtain ⟨resolved, start, map, wf, walk, run, capture⟩ := h.2.2
      refine ⟨resolved, start, (atKey_other plain.2.1).trans map, wf, walk, ?_, capture⟩
      rw [TargetIdentities.stepsFrom_congr (val' := v) (val := val) start suf
        (fun i hi => same i (List.mem_append.mpr (.inr hi)))]
      exact run

omit [DecidableEq Ty] in
/-- `selects_plain` for a selection at an event boundary. -/
theorem selected_plain {n : Nat} {l : Loc Ty} (plain : SelectorIdentities.Plain n l) (vals : KeyVals val v)
    {G : TargetMap} (q : Place) {x : Sel} (h : RowComparison.Selected tc val s act G l x) :
    RowComparison.Selected tc v s act (G.atKey q) l x := by
  have same : ∀ i ∈ l.syms, v i = val i := fun i hi => vals i (plain.1 i hi)
  refine ⟨h.resolved, ?_, ?_⟩
  · rw [locHolds_congr (v := v) (w := val) l _ _ (fun i hi => same i (Loc.mem_syms_of_known hi))]
    exact h.holds
  · have mapped := h.mapped
    cases l with
    | path => trivial
    | cover a t suf _ =>
      obtain ⟨start, map, wf, walk, run, capture⟩ := mapped
      refine ⟨start, (atKey_other plain.2.1).trans map, wf, walk, ?_, capture⟩
      rw [TargetIdentities.stepsFrom_congr (val' := v) (val := val) start suf
        (fun i hi => same i (List.mem_append.mpr (.inr hi)))]
      exact run

variable {rt : Root → Option Ty} {G : TargetMap} {q : Place} {l : Loc Ty}

/-! ## A key set's location as a selection -/

omit [DecidableEq Ty] in
theorem deref_free {steps : List (StepR Ty)} (h : steps.all StepR.placed = true) : .deref ∉ steps := by
  intro mem
  have := List.all_eq_true.mp h _ mem
  cases this

omit [DecidableEq Ty] in
theorem part_free {steps : List (StepR Ty)} (h : steps.all StepR.placed = true) : PartFree steps := by
  intro t part mem
  have := List.all_eq_true.mp h _ mem
  cases this

theorem suffix_resolved (h : Reads tc v s rt act G q l) : l.suffixResolved := by
  cases l with
  | path => trivial
  | cover p t suf _ => exact deref_free (h.suffix p t suf _ rfl)

theorem suffix_parts (h : Reads tc v s rt act G q l) : SuffixPartFree l := by
  cases l with
  | path => trivial
  | cover p t suf _ => exact part_free (h.suffix p t suf _ rfl)

/-- The key set `q` as a selection at one of its locations. -/
abbrev keySelection (q : Place) (l : Loc Ty) : RowSelection Ty := ⟨.ref q [], [q], l⟩

theorem reads_selects (h : Reads tc v s rt act G q l) : l.selectsUnder tc v s act (G.atKey q) (.one q) := by
  obtain ⟨y, hy, _, _, selects⟩ := RowEditAccess.selected_reads (held := .ref q []) rfl h.selects
    (Bool.and_eq_true_iff.mp h.below).1 (deref_free h.known) (suffix_resolved h)
  obtain rfl : Sel.one q = y := Option.some.inj hy
  exact selects

theorem reads_typed (h : Reads tc v s rt act G q l) :
    ∃ t, RowEdit.addressTy tc s rt q = some t ∧ tc.selects t = true := by
  have key := h.key
  cases ht : RowEdit.addressTy tc s rt q with
  | none => simp [ht] at key
  | some t => exact ⟨t, rfl, by simpa [ht] using key⟩

/-- A selected key set lies outside every frozen value where the roots of such
values have no type. -/
theorem reads_outside (h : Reads tc v s rt act G q l) (closed : RowEdit.ClosedTypes rt) :
    (keySelection q l).Outside := by
  obtain ⟨_, typed, _⟩ := reads_typed h
  refine ⟨fun z hz => ?_, fun b hb => by simp [Held.base] at hb⟩
  rw [List.mem_singleton.mp hz]
  exact closed.outside typed

/-- A location selects the same key set in a store that agrees at every typed
root and at what the location's root reads. -/
theorem reads_store {u : Store} (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (root : rootSel u act l.known.root = rootSel s act l.known.root) (out : (keySelection q l).Outside)
    (reads : Reads tc v s rt act G q l) : Reads tc v u rt act G q l := by
  obtain ⟨known, holds⟩ := RowBinding.known_eq same root (deref_free reads.known) out.all reads.typed reads.selects
  refine ⟨reads.known, reads.suffix, holds, known, typedBelow_store same (suffix_resolved reads) reads.below, ?_⟩
  rw [RowBinding.address_eq same]
  exact reads.key

/-- A location selects the same key set under root types that agree at the
key set's root. -/
theorem reads_retype {rt' : Root → Option Ty}
    (rooted : ∀ z, rootSel s act l.known.root = some z → Rooted (selRoot z) z)
    (nf : q.root.isFrozen = false) (agree : rt' q.root = rt q.root) (reads : Reads tc v s rt act G q l) :
    Reads tc v s rt' act G q l := by
  refine ⟨reads.known, reads.suffix, reads.selects, ?_,
    typedBelow_root (suffix_resolved reads) (q0 := q) (.inl (by simp [Held.targets])) nf agree reads.below, ?_⟩
  · rw [knownTyped_root (deref_free reads.known) rooted reads.selects (q0 := q)
      (.inl (List.mem_singleton_self q)) nf agree]
    exact reads.typed
  · have key := reads.key
    unfold RowEdit.addressTy at key ⊢
    rw [agree]
    exact key

/-- A location selects the same key set in a store, and under root types, that
agree at the key set's root and at what the location's root reads. -/
theorem reads_on {u : Store} {rt' : Root → Option Ty} (wf : rangesWellFormed s = true)
    (nf : q.root.isFrozen = false) (same : u.root? q.root = s.root? q.root) (types : rt' q.root = rt q.root)
    (root : rootSel u act l.known.root = rootSel s act l.known.root) (reads : Reads tc v s rt act G q l) :
    Reads tc v u rt' act G q l := by
  classical
  let rt0 : Root → Option Ty := fun r => if r = q.root then rt r else none
  have here : rt0 q.root = rt q.root := ite_eq_left rfl
  have rooted : ∀ z, rootSel s act l.known.root = some z → Rooted (selRoot z) z := fun _ hz => start_rooted wf hz
  have before := reads_retype (rt' := rt0) rooted nf here reads
  have after := reads_store (u := u) (fun r some => by
    by_cases eq : r = q.root
    · rw [eq]
      exact same
    · rw [show rt0 r = none from ite_eq_right eq] at some
      cases some) root ⟨fun _ hz => by rw [List.mem_singleton.mp hz]; exact nf, fun _ hb => by cases hb⟩ before
  exact reads_retype (fun z hz => rooted z (root.symm.trans hz)) nf (types.trans here.symm) after

omit [DecidableEq Ty] in
/-- A place whose root has no type covers no typed place. -/
theorem untyped_misses {a : Place} {t : Ty} (untyped : rt a.root = none)
    (typed : RowEdit.addressTy tc s rt q = some t) : a.covers q = false := by
  cases hit : a.covers q with
  | false => rfl
  | true =>
    have root := (ov_covers_iff.mp hit).1
    unfold RowEdit.addressTy at typed
    rw [root, untyped] at typed
    simp at typed

/-- A place of a primitive type covers no key set: it holds nothing below
itself, and a key set's type is not primitive [PRE-1]. -/
theorem primitive_misses (law : LawfulCells tc) {a : Place} {t : Ty} (prim : tc.primitive t = true)
    (ha : RowEdit.addressTy tc s rt a = some t) (h : Reads tc v s rt act G q l) : a.covers q = false := by
  obtain ⟨_, typed, key⟩ := reads_typed h
  exact RowEditClass.primitive_no_selects law prim ha typed key

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowInput C P Ty}

theorem comparisons_under (d : RowInput C P Ty) (v : Valuation) (now : Store)
    (opened : StatesOpened d.context.body d.m.store now d.f.act) :
    RowComparisons d.context v d.m.store now d.f.act := by
  intro p q x y answer px qy
  refine groundedComparison (extra := []) opened ?_ ?_ px qy
  · rw [ground_vals (val := d.R.val d.m d.f)]
    simpa [RPlace.extend] using d.grounded p q answer
  · intro name write e u cover _
    simpa [RPlace.extend] using cover

theorem answers_under (d : RowInput C P Ty) {v : Valuation} (vals : KeyVals (d.R.val d.m d.f) v) :
    ∀ q, d.context.proves q = true → q.answerHolds d.context.tc v d.m.store d.f.act = true :=
  d.answers d.strand d.st d.f d.fn d.j d.running d.point v vals

theorem entry_held (d : RowInput C P Ty) : heldWellFormed d.m.store d.f.act = true := by
  have entryHeld := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at entryHeld
  exact entryHeld.1.2.2

/-- The comparison at a store the row reaches, under a key set's valuation. -/
theorem compare_under (d : RowInput C P Ty) {v : Valuation} (vals : KeyVals (d.R.val d.m d.f) v) {now : Store}
    (roots : ∀ name, rootSel now d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name))
    (held : heldWellFormed now d.f.act = true)
    (opened : StatesOpened d.context.body d.m.store now d.f.act) : CompareAt d.context v d.m.store now d.f.act :=
  rowComparisonSound Ty d.context v d.m.store now d.f.act (RowEditAccess.lawful d) (entry_held d) held roots
    (answers_under d vals)
    (fun p q answer => by
      rw [ground_vals (val := d.R.val d.m d.f)]
      exact d.grounded p q answer)
    (comparisons_under d v now opened)

/-! ## The location of an access names no key set's identity -/

theorem node_named (d : RowRun C P Ty) : ∀ e ∈ d.node.evs, SelectorIdentities.Named e := by
  have formed := d.reached.1
  unfold SeqRun.RealizesOn at formed
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := formed
  exact fun e he => (SelectorIdentities.bodyNamed names (List.mem_of_getElem? d.body)).events d.whole
    (List.mem_of_getElem? d.atWhole) e (d.mem_whole he)

/-- The state before an event of the row keeps the identities of key sets
apart from those of targets. -/
theorem prefix_separate (d : RowRun C P Ty) {pre : List (Ev Ty)} (hp : pre <+: d.node.evs) :
    SelectorIdentities.AllSeparate (d.j + 1) (d.j + 1) (d.captures pre).input.holders := by
  have formed := d.reached.1
  unfold SeqRun.RealizesOn at formed
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := formed
  have named := SelectorIdentities.bodyNamed names (List.mem_of_getElem? d.body)
  have start := SelectorIdentities.analysis_separate named (Realized.ins_of_stateAt d.body d.state)
  rw [(d.capturePositions pre).2.2.1]
  exact SelectorIdentities.AllSeparate.events
    (fun x hx => (start x hx).weaken (Nat.le_refl _) (Nat.le_succ _)) d.context pre
    fun e he => node_named d e (hp.subset he)

omit [Code C P] [DecidableEq Ty] in
/-- An operand's place is one the event names. -/
theorem operand_place {e : Ev Ty} {p : RPlace Ty} {m : Spell} (mem : Leaf.use p m ∈ e.operands) :
    p ∈ e.places := by
  have source {x : Src Ty} (h : Leaf.use p m ∈ x.leaves) : p ∈ x.places :=
    List.mem_filterMap.mpr ⟨_, h, rfl⟩
  have argument {args : List (Arg Ty)} (h : Leaf.use p m ∈ ownOperands args) : Arg.own (.use p m) ∈ args := by
    obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp h
    cases a with
    | own => cases eq; exact ha
    | ref => cases eq
  cases e with
  | init | share => exact source mem
  | assign => exact List.mem_cons_of_mem _ (source mem)
  | ret s r => exact List.mem_append.mpr (.inl (Src.mem_places.mpr (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)))
  | select | destructure =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton_self _
  | call => exact List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_, argument mem, rfl⟩))
  | update =>
    exact List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_, argument mem, rfl⟩))
  | start => exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  | _ => exact (List.not_mem_nil (show _ ∈ ([] : List (Leaf Ty)) from mem)).elim

/-- A non-read access at a written place, but an end take's of its window, is
at a place the event names. -/
theorem written_place (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) {sa : SAccess Ty}
    (mem : sa ∈ evAccesses kw c a k e) (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none)
    (nonread : sa.kind ≠ .read) {p : RPlace Ty} (hp : sa.place = some p) : p ∈ e.places := by
  have reads {st : AState Ty} {q : RPlace Ty} (h : sa ∈ resolveAccesses kw c st q) : False :=
    nonread (RowEditEvents.allRead_resolveAccesses c st q sa h)
  have leaf {ls : List (Leaf Ty)} {l : Leaf Ty} (hl : l ∈ ls) (h : sa ∈ leafAccesses kw c a l) :
      Leaf.use p .move ∈ ls := moved_leaf c a hl sa h nonread p hp
  by_cases ha : ∃ q s, e = .assign q s
  · obtain ⟨q, s, rfl⟩ := ha
    simp only [evAccesses, List.mem_append, List.mem_singleton] at mem
    rcases mem with ((m | m) | m) | m
    · obtain ⟨l, hl, m⟩ := List.mem_flatMap.mp m
      exact operand_place (e := .assign q s) (leaf hl m)
    · exact (reads m).elim
    · split at m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · exact (nonread rfl).elim
        · cases hp
      · simp at m
    · subst m
      cases hp
      exact List.mem_cons_self
  by_cases hu : ∃ q f args ws, e = .update q f args ws
  · obtain ⟨q, f, args, ws, rfl⟩ := hu
    simp only [evAccesses, List.mem_append, List.mem_singleton] at mem
    rcases mem with (m | m) | m
    · exact (reads m).elim
    · subst m
      cases hp
      exact List.mem_append.mpr (.inl List.mem_cons_self)
    · obtain ⟨arg, harg, m⟩ := List.mem_flatMap.mp m
      cases arg with
      | own l =>
        exact operand_place (e := .update q f args ws)
          (leaf (List.mem_filterMap.mpr ⟨.own l, harg, rfl⟩) m)
      | ref r => exact (reads m).elim
  by_cases hs : ∃ q r, e = .swap q r
  · obtain ⟨q, r, rfl⟩ := hs
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (m | m) | rfl | rfl | rfl | rfl
    · exact (reads m).elim
    · exact (reads m).elim
    · exact (nonread rfl).elim
    · exact (nonread rfl).elim
    · cases hp
      exact List.mem_cons_self
    · cases hp
      exact List.mem_cons_of_mem _ List.mem_cons_self
  by_cases take : ∃ q x, e = .pop q x
  · obtain ⟨q, x, rfl⟩ := take
    rcases popOnly q x rfl with read | none
    · exact absurd read nonread
    · rw [none] at hp
      cases hp
  exact operand_place (moved_event c a k e (fun q s h => ha ⟨q, s, h⟩) (fun q f args ws h => hu ⟨q, f, args, ws, h⟩)
    (fun q r h => hs ⟨q, r, h⟩) (fun q x h => take ⟨q, x, h⟩) sa mem nonread p hp)

/-- A location of a non-read access, but an end take's of its window, names
no key set's identity. -/
theorem access_plain {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post)
    {sa : SAccess Ty} (mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e)
    (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) (nonread : sa.kind ≠ .read)
    {l' : Loc Ty} (hl : l' ∈ sa.locs) : SelectorIdentities.Plain (d.j + 1) l' := by
  cases hp : sa.place with
  | none =>
    obtain ⟨y, rfl⟩ := RowKept.bound_event _ _ _ _ sa mem hp nonread l' hl
    exact ⟨by simp [bindingLoc, Loc.syms], trivial⟩
  | some p =>
    rw [placed_event _ _ _ _ (clean_at events) sa mem popOnly nonread p hp] at hl
    have named := node_named d.toRowRun e (by rw [events]; simp)
    exact SelectorIdentities.resolved (prefix_separate d.toRowRun ⟨e :: post, events.symm⟩)
      (SelectorIdentities.headName_place named (written_place _ _ _ e mem popOnly nonread hp)) l' hl

/-! ## One access -/

/-- What a run keeps of the place of a key set or handle: its type, and a
handle's value. -/
def Kept (d : RowRun C P Ty) (s u : Store) (q : Place) : Prop :=
  RowEdit.addressTy d.R.tc u (d.R.rootTy d.st.frames u) q = RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q ∧
    ∀ t, RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q = some t → d.R.tc.handle t = true →
      u.get? q = s.get? q

theorem Kept.refl (d : RowRun C P Ty) (s : Store) (q : Place) : Kept d s s q := ⟨rfl, fun _ _ _ => rfl⟩

theorem Kept.trans {d : RowRun C P Ty} {s t u : Store} {q : Place} (h : Kept d s t q) (rest : Kept d t u q) :
    Kept d s u q :=
  ⟨rest.1.trans h.1, fun ty typed handle =>
    (rest.2 ty (h.1.trans typed) handle).trans (h.2 ty typed handle)⟩

/-- What the access of an event leaves of a key set: it does not cover the
set, writes no binding the set's location is read from, and changes storage
the walk may follow (`RowEdit.classified`). -/
theorem reads_after (x : RowAccess d.toRowRun) {v : Valuation} {G : TargetMap} {q : Place} {l : Loc Ty}
    (reads : Reads d.R.tc v x.before (d.R.rootTy d.st.frames x.before) d.f.act G q l)
    (wf : rangesWellFormed x.before = true)
    (roots : d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before)
    (nonread : x.access.kind ≠ .read) (misses : x.access.place.covers q = false)
    (rooted : ∀ n, (l.known.root = .refParam n → x.access.place.root ≠ .binding d.f.act (entryName n)) ∧
      (l.known.root = .state n → x.access.place.root ≠ .binding d.f.act n))
    (classified : RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access
      (l.storageStep d.R.tc v x.before d.f.act (G.atKey q)))
    (edit : x.access.place.path = [] ∨
      (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t) ∨
      ∃ b i, x.access.place = b.below [i] ∧
        ∃ t, RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) b = some t) :
    Reads d.R.tc v x.after (d.R.rootTy d.st.frames x.after) d.f.act G q l ∧ Kept d.toRowRun x.before x.after q := by
  have address := RowEdit.address_kept (tc := d.R.tc) (rt := d.R.rootTy d.st.frames x.before) x.advance (.inr misses)
  refine ⟨?_, by rw [roots]; exact address,
    fun t typed handle => RowEdit.handle_kept x.advance typed handle misses edit⟩
  rw [roots]
  have tests : keepsPathTests d.strand (d.m.originOf d.strand) x.access (keySelection q l) = true := by
    have covers : ∀ z ∈ (keySelection q l).targets, x.access.place.covers z = false := by
      intro z hz
      rw [List.mem_singleton.mp hz]
      exact misses
    have base : ∀ b ∈ (keySelection q l).held.base, x.access.place.covers b = false := by
      intro b hb
      simp [Held.base] at hb
    cases hk : x.access.kind with
    | read => exact absurd hk nonread
    | write =>
      exact RowEditAccess.keeps_write (.inl hk) _ _ _
        (fun z hz => RowEditClass.proper_of_covers (covers z hz)) base
    | consume =>
      cases hm : x.access.updateTarget with
      | true =>
        exact RowEditAccess.keeps_write (.inr ⟨hk, hm⟩) _ _ _
          (fun z hz => RowEditClass.proper_of_covers (covers z hz)) base
      | false => exact RowEditAccess.keeps_consume hk hm _ _ _ covers base
  have root := RowEdit.root_kept (act := d.f.act) (r := l.root) x.advance (.inr fun n => by
    rw [RowEditAccess.loc_root_known]
    exact rooted n)
  obtain ⟨holds, typed, below⟩ := RowEdit.selection_kept (w := keySelection q l) (G := G.atKey q)
    (RowEditAccess.lawful d) wf x.advance (deref_free reads.known) (suffix_resolved reads) rfl
    (reads_outside reads fun _ => rfl) root tests
    reads.selects reads.typed reads.below classified
  refine ⟨reads.known, reads.suffix, holds, typed, below, ?_⟩
  rw [address]
  exact reads.key

/-- A typed place is of no binding a key set's location is read from. -/
theorem typed_rooted {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post)
    {s : Store} {a place : Place} {t : Ty} {l : Loc Ty} (state : l.stateIn d.b)
    (root : place.root = a.root)
    (typed : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) a = some t) :
    ∀ n, (l.known.root = .refParam n → place.root ≠ .binding d.f.act (entryName n)) ∧
      (l.known.root = .state n → place.root ≠ .binding d.f.act n) := by
  intro n
  refine ⟨fun _ eq => ?_, fun hr eq => ?_⟩
  · have none : d.b.decl? (entryName n) = none :=
      (RowEditEvents.ev_facts d events).machine _ (Creation.entry_machine n)
    exact RowEditAccess.typed_root_apart d typed (fun u hu => by rw [none] at hu; cases hu) (root.symm.trans eq)
  · obtain ⟨_, ref⟩ := RowEditEvents.atomic_ref d.toRowRun (state n hr)
    exact RowEditAccess.typed_root_apart d typed (fun u hu => by rw [ref] at hu; cases hu) (root.symm.trans eq)

/-- A whole binding an event other than a begin writes is none a key set's
location is read from. -/
theorem bound_rooted {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post)
    (notBegin : ∀ y p guard, e ≠ .atomicBegin y p guard) {y0 : String} {place : Place} {l : Loc Ty}
    (state : l.stateIn d.b) (at' : place = Place.binding d.f.act y0) (write : RowEditEvents.BindingWrite d.b e y0) :
    ∀ n, (l.known.root = .refParam n → place.root ≠ .binding d.f.act (entryName n)) ∧
      (l.known.root = .state n → place.root ≠ .binding d.f.act n) := by
  intro n
  subst at'
  refine ⟨fun _ eq => ?_, fun hr eq => ?_⟩
  · exact RowEditAccess.binding_write_entry events notBegin write n (Root.binding.inj eq).2
  · exact RowEditAccess.binding_write_apart (d := d) (by rw [events]; simp) notBegin write n (state n hr)
      (Root.binding.inj eq).2

section
variable {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent} {G : TargetMap}
  {x : RowAccess d.toRowRun} {sa : SAccess Ty} {left right : List (SAccess Ty)} {h : Holder Ty}
  {k : Loc Ty} {v : Valuation} {q : Place}

/-- An access of an event other than a begin, but an end take's of its window,
covers no key set of a reference the event leaves valid, and keeps what
selects it. -/
theorem edit_keeps (events : d.node.evs = pre ++ e :: post)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length)
    (carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h)
    (hc : Carried d pre e h) (hk : k ∈ h.supports) (state : k.stateIn d.b)
    (vals : KeyVals (d.R.val d.m d.f) v)
    (reads : Reads d.R.tc v x.before (d.R.rootTy d.st.frames x.before) d.f.act G q k)
    (nonread : x.access.kind ≠ .read) (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard)
    (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) :
    x.access.place.covers q = false ∧
      Reads d.R.tc v x.after (d.R.rootTy d.st.frames x.after) d.f.act G q k ∧ Kept d.toRowRun x.before x.after q := by
  have atEvent : x.atEvent pre e sa := ⟨post, left, right, events, inside, count⟩
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 pre e sa atEvent
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  obtain ⟨kind, mark⟩ := matched_kind facts.2.1
  have snr : sa.kind ≠ .read := fun h => nonread (kind.trans h)
  obtain ⟨evs, sv, ans⟩ := RowEditAccess.event_answers events
  have cert := ans sa mem popOnly
  have passed := fun ev (he : ev ∈ evs) => (sv h hc.2.1 hc.2.2.1 ev he).2 k hk
  have wf : rangesWellFormed x.before = true := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  by_cases word : sa.isWord = true
  · have at_ := (matched_word facts.2.1 word).2.1
    obtain ⟨_, typed, _⟩ := reads_typed reads
    obtain ⟨o, place⟩ := Access.word_of at_
    have misses : x.access.place.covers q = false := untyped_misses (word_untyped d x.before at_) typed
    exact ⟨misses, reads_after x reads wf (word_roots nonread at_) nonread misses
      (fun _ => ⟨fun _ eq => (by rw [place] at eq; cases eq), fun _ eq => (by rw [place] at eq; cases eq)⟩)
      (.inr (.inl (by rw [place]))) (.inl (by rw [place]))⟩
  have plain : sa.isWord = false := Bool.eq_false_iff.mpr word
  have compare := compare_under d vals facts.2.2.2.2.1 facts.2.2.2.2.2.1 (StatesApart.at_access d x)
  obtain ⟨l', y, hl', selects, here⟩ := select_at events inside count nonread popOnly plain carried
  have mine := selects_plain (access_plain events mem popOnly snr hl') vals q selects
  have key := reads_selects reads
  have answers := cert l' hl'
  have place := RowEditAccess.answered_place atEvent cert nonread plain
  obtain ⟨tq, typedQ, _⟩ := reads_typed reads
  have law := RowEditAccess.lawful d
  have apart : ∀ {l0 : Loc Ty} {y0 : Sel} {a : Place}, l0.selectsUnder d.R.tc v x.before d.f.act (G.atKey q) y0 →
      a ∈ y0.places → a.root.isFrozen = false →
      mayPrefixOrSelf d.R.tc d.context.proves l0 k = false → a.covers q = false :=
    fun h0 ha nf static => ov_unfrozen nf (((compare.2 _ _ _ _ _ h0 key).2.1 static).1 _ ha q (by simp [Sel.places]))
  have misses : x.access.place.covers q = false := by
    have writeLike : (sa.kind = .write ∨ (sa.kind = .consume ∧ sa.updateTarget = true)) →
        x.access.place.covers q = false := by
      intro w
      rcases answers.1 w with m | ⟨p, t, hp, ht, prim, nm⟩ | ⟨y0, hnone, hloc, cls⟩
      · exact apart mine here (x.unfrozen nonread) (passed _ m)
      · obtain ⟨_, _, _, _, typed⟩ := facts.2.2.2.1 p hp
        obtain ⟨t', ht', addr⟩ := RowEditClass.typed_address typed nonread (fun _ => nm)
        obtain rfl : t' = t := Option.some.inj (ht'.symm.trans ht)
        exact primitive_misses law prim ((x.edit_address nonread p).symm.trans addr) reads
      · subst hloc
        have whole : x.access.place = Place.binding d.f.act y0 := RowEditClass.whole_place selects here
        rcases cls with untyped | ⟨t, decl, prim⟩
        · exact untyped_misses (by rw [whole]; exact RowEditAccess.rootTy_none d _ untyped) typedQ
        · refine primitive_misses law (t := t) prim ?_ reads
          rw [whole]
          simp [RowEdit.addressTy, Place.binding, RowEdit.route, RowEditAccess.rootTy_own d _ decl]
    cases hs : sa.kind with
    | read => exact absurd hs snr
    | write => exact writeLike (.inl hs)
    | consume =>
      cases hm : sa.updateTarget with
      | true => exact writeLike (.inr ⟨hs, hm⟩)
      | false =>
        rcases answers.2.1 ⟨hs, hm⟩ with m | ⟨y1, p1, _, own, rfl, m⟩
        · exact apart mine here (x.unfrozen nonread) (passed _ m)
        · have owner := RowEditAccess.owner_covers (entry := d.m.store) (RowEditClass.ownRoot_root own) selects here
            (x.unfrozen nonread)
          have clear := apart (a := Place.binding d.f.act y1)
            (RowEditClass.bindingLoc_selects d.R.tc v x.before d.f.act (G.atKey q) y1) (by simp [Sel.places]) rfl
            (passed _ m)
          cases hit : x.access.place.covers q with
          | false => rfl
          | true =>
            rw [ov_covers_trans owner hit] at clear
            cases clear
  have event : e ∈ d.node.evs := by rw [events]; simp
  have roots := placed_roots nonread event notBegin place
  refine ⟨misses, reads_after x reads wf roots nonread misses ?_ ?_ ?_⟩
  · rcases place with ⟨t, typed⟩ | ⟨y0, whole, write⟩
    · exact typed_rooted events state rfl typed
    · exact bound_rooted events notBegin state whole write
  · rcases place with typed | ⟨y0, whole, _⟩
    · exact .inr (.inr (.inl typed))
    · exact .inr (.inl (by rw [whole]; rfl))
  · rcases place with typed | ⟨y0, whole, _⟩
    · exact .inr (.inl typed)
    · exact .inl (by rw [whole]; rfl)

/-- The window of an end take is above no key set of a reference the take
leaves valid: the judgment ended every reference that depends on a key set in
its filled slots (`RowEditEvents.pop_keys`). -/
theorem window_apart {p : RPlace Ty} {dest : String} (take : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders) (valid : h.invalid = none)
    (hk : k ∈ h.supports) (vals : KeyVals (d.R.val d.m d.f) v)
    (reads : Reads d.R.tc v s (d.R.rootTy d.st.frames s) d.f.act G q k) :
    machineRel.properPrefix take.window q = false := by
  cases nf : q.root.isFrozen with
  | true =>
    refine Bool.eq_false_iff.mpr fun hit => ?_
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq] at hit
    have window := RowPop.window_unfrozen take
    rw [hit.1.1, nf] at window
    cases window
  | false =>
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 take.len).2 _ _ _ take.lenEvent
  obtain ⟨fresh, wt, storage⟩ := RowPop.window_typed take facts.2.2.2.1
  obtain ⟨roots, held, _⟩ := facts.2.2.2.2
  rw [take.lenStore] at roots held
  have checked := RowBinding.take_checked (d := d) events
  obtain ⟨l, hl, window⟩ := RowBinding.take_location events boundary take.type roots shared fresh
    (RowPop.window_unfrozen take)
  have named := node_named d.toRowRun _ (show Ev.pop p dest ∈ d.node.evs by rw [events]; simp)
  have plain := SelectorIdentities.resolved (prefix_separate d.toRowRun boundary.1)
    (SelectorIdentities.headName_place named (List.mem_singleton_self p)) l hl
  have cells := RowEditAccess.lawful d
  have answers := answers_under d vals
  have comp := compare_under d vals roots held (StatesApart.at_boundary d boundary)
  have f : RowComparison.Facts d.R.tc d.context.proves v d.m.store s d.f.act :=
    ⟨cells, held, answers, fun _ _ _ _ ha hx hy => comp.1 _ _ _ _ ha (hx.comparedAt roots) (hy.comparedAt roots)⟩
  have test := RowEditEvents.pop_keys d.context (d.captures pre).input p dest h take.windowTy valid checked
    take.type survives l hl k hk
  obtain ⟨tq, typed, _⟩ := reads_typed reads
  have clear := RowPop.noProper_of_survival f comp roots (selects_plain plain vals q window)
    (reads_selects reads) (part_free reads.known) (suffix_parts reads) test (by
      intro i hi enclosed
      obtain ⟨a, ha, covers⟩ := enclosed.1 q (by simp [Sel.places]) nf
      obtain rfl := ov_cell_one.mp ha
      rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) typed] at covers
      contradiction)
  exact ov_unfrozen (RowPop.window_unfrozen take) (clear.1 _ (by simp [Sel.places]) q (by simp [Sel.places]))

/-- An end take's two edits of its window cover no key set of a reference the
take leaves valid, and keep what selects it. -/
theorem take_keeps {p : RPlace Ty} {dest : String} (events : d.node.evs = pre ++ .pop p dest :: post)
    (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (atEvent : x.atEvent pre (.pop p dest) sa) (snr : sa.kind ≠ .read) (placed : sa.place ≠ none)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders) (valid : h.invalid = none)
    (hk : k ∈ h.supports) (state : k.stateIn d.b) (vals : KeyVals (d.R.val d.m d.f) v)
    (start : Reads d.R.tc v s (d.R.rootTy d.st.frames s) d.f.act G q k)
    (reads : Reads d.R.tc v x.before (d.R.rootTy d.st.frames x.before) d.f.act G q k) :
    x.access.place.covers q = false ∧
      Reads d.R.tc v x.after (d.R.rootTy d.st.frames x.after) d.f.act G q k ∧ Kept d.toRowRun x.before x.after q := by
  obtain ⟨take⟩ := d.toRowRun.take_accesses pre p dest post events s prior boundary
  have window := window_apart take events boundary shared survives valid hk vals start
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 _ _ sa atEvent
  have wf : rangesWellFormed x.before = true := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  have roots := (pop_roots events boundary atEvent snr placed).1
  have targets : ∀ z ∈ (keySelection q k).targets, machineRel.properPrefix take.window z = false := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact window
  have base : ∀ b ∈ (keySelection q k).held.base, take.window.covers b = false := by
    intro b hb
    simp [Held.base] at hb
  have below {a : Place} (covers : take.window.covers a = true) (strict : take.window.path.length < a.path.length) :
      a.covers q = false := (RowPop.below_excluded targets base covers strict).1 q (List.mem_singleton_self q)
  rcases take.accesses x sa atEvent snr placed with last | shorten
  · obtain ⟨before, access⟩ := RowPop.matching_access (last.trans take.takeIndex.symm)
    have kind := (congrArg Access.kind access).trans take.takeKind
    obtain ⟨i, slot⟩ := RowPop.take_below take
    have eq := (congrArg Access.place access).trans slot
    have misses : x.access.place.covers q = false :=
      below (by rw [eq]; exact ov_covers_below _ _) (by simp [eq, Place.below])
    obtain ⟨_, _, _, _, typed⟩ := take.takeOperand (p.extend [.part take.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [take.takeKind]; decide) (by intro write; rw [take.takeKind] at write; cases write)
    replace typed := (take.take.edit_address (by rw [take.takeKind]; decide) _).symm.trans typed
    rw [← before, ← access] at typed
    exact ⟨misses, reads_after x reads wf roots (by rw [kind]; decide) misses
      (typed_rooted events state rfl typed) (.inr (.inr (.inl ⟨t, typed⟩)))
      (.inr (.inl ⟨t, typed⟩))⟩
  · obtain ⟨before, access⟩ := RowPop.matching_access (shorten.trans take.shortenIndex.symm)
    have kind := (congrArg Access.kind access).trans take.shortenKind
    have eq := (congrArg Access.place access).trans take.shortenPlace
    obtain ⟨t, storage⟩ := RowPop.shorten_storage take
    rw [← before] at storage
    have sameRoot := congrArg Place.root eq
    have misses : x.access.place.covers q = false :=
      below (by rw [eq]; exact ov_covers_below _ _) (by simp [eq, Place.below])
    exact ⟨misses, reads_after x reads wf roots (by rw [kind]; decide) misses
      (typed_rooted events state (a := take.window) sameRoot (RowEdit.storage_facts storage).1)
      (.inr (.inr (.inr ⟨take.window, t, kind, eq, storage,
        RowPop.storage_excluded (w := keySelection q k) rfl (reads_outside reads fun _ => rfl) reads.selects
          (Bool.and_eq_true_iff.mp reads.below).1 (deref_free reads.known) (suffix_resolved reads)
          ⟨fun z hz => .inl (targets z hz), base⟩⟩)))
      (.inr (.inr ⟨take.window, _, eq, t, storage⟩))⟩

/-- An access that is neither a read nor a begin's covers no key set of a
reference its event leaves valid, and keeps what selects it. -/
theorem access_keeps (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length)
    (carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h)
    (hc : Carried d pre e h) (hk : k ∈ h.supports) (state : k.stateIn d.b)
    (vals : KeyVals (d.R.val d.m d.f) v)
    (start : Reads d.R.tc v s (d.R.rootTy d.st.frames s) d.f.act G q k)
    (reads : Reads d.R.tc v x.before (d.R.rootTy d.st.frames x.before) d.f.act G q k)
    (nonread : x.access.kind ≠ .read) (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) :
    x.access.place.covers q = false ∧
      Reads d.R.tc v x.after (d.R.rootTy d.st.frames x.after) d.f.act G q k ∧ Kept d.toRowRun x.before x.after q := by
  by_cases pop : ∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none
  · obtain ⟨p, dest, rfl, snr, placed⟩ := pop
    exact take_keeps events boundary (shared_of_witnesses atBoundary) ⟨post, left, right, events, inside, count⟩
      snr placed hc.2.2.1 hc.2.1 hk state vals start reads
  · refine edit_keeps events inside count carried hc hk state vals reads nonread notBegin ?_
    intro p dest he
    by_cases read : sa.kind = .read
    · exact .inl read
    · by_cases nowhere : sa.place = none
      · exact .inr nowhere
      · exact absurd ⟨p, dest, he, read, nowhere⟩ pop

/-- A location that selects a key set before an event other than a begin
selects it at each of the event's accesses and after the last, for a
reference the event carries. -/
theorem event_keeps (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input) (hc : Carried d pre e h) (hk : k ∈ h.supports)
    (state : k.stateIn d.b) (vals : KeyVals (d.R.val d.m d.f) v)
    (start : Reads d.R.tc v s (d.R.rootTy d.st.frames s) d.f.act G q k)
    (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) :
    ∀ n, n ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + n) = some t →
        Reads d.R.tc v t (d.R.rootTy d.st.frames t) d.f.act G q k ∧ Kept d.toRowRun s t q := by
  have prefixFacts := (rowPrefixCorrespondenceFromInput C P Ty d).2.1 pre s prior boundary
  have total : (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input pre.length e).length ≤
      (RowEvent.accesses d.events).length := by
    obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
    rw [d.toRowRun.access_count, events, splitAt (e :: post), hi, hn, List.length_append]
    simp only [nodeAccessesFrom, List.length_append]
    omega
  intro n
  induction n with
  | zero =>
    intro _ t ht
    rw [Nat.add_zero] at ht
    obtain rfl : t = s := Option.some.inj (ht.symm.trans prefixFacts.2.2.2.1)
    exact ⟨start, .refl _ _ _⟩
  | succ n ih =>
    intro le t ht
    have lt : n < (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by omega
    obtain ⟨x, hx⟩ := d.toRowRun.access_at ((d.captures pre).accesses + n) (by omega)
    have before : d.snapshot ((d.captures pre).accesses + n) = some x.before := by
      rw [← hx]
      exact x.path.storeBefore
    have next := x.snapshot_after
    rw [hx] at next
    rw [← Nat.add_assoc] at ht
    obtain rfl : t = x.after := Option.some.inj (ht.symm.trans next)
    have old := ih (by omega) x.before before
    by_cases read : x.access.kind = .read
    · rw [x.advance.read_store read]
      exact old
    obtain ⟨left, sa, right, split, len⟩ := split_at _ n lt
    have count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length := by
      rw [hx, len]
    have carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h := by
      rw [len]
      exact walk (begin_obligations d G) events boundary atBoundary n (by omega) x.before before
    obtain ⟨_, next, kept⟩ :=
      access_keeps events boundary atBoundary split count carried hc hk state vals start old.1 read notBegin
    exact ⟨next, old.2.trans kept⟩

end
end
end Kernel.RowKeyEdits
