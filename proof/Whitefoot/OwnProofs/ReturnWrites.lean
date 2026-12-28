import Whitefoot.ConcurrencyProof.FrameReach
import Whitefoot.ConcurrencyProof.StepActs
import Whitefoot.OwnProofs.CountRows
import Whitefoot.OwnProofs.ReturnPlaces
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SlotOfFit
import Whitefoot.OwnProofs.WritableStates

/-!
# The place a return writes takes its result (part L4)

A return that has destinations writes its results where the caller's call or
update saved them. `result_ready` says of each that the place exists, that it
takes its result and that the strand may write it.

The waiting condition keeps the place a part of the value above it
(`pendingPosition`). That is enough where the value is an aggregate. A map's
entry is stored in another form, which takes a value without a heap flag, of
an empty variant or of one with a payload (`Sparse.pack`). The map fits its
type, so its element type is an entry's (`TypeCells.entryType`), and a result
that fits it can be stored (`put_ready`). So the write needs the fit of the
value the place lies in: a live binding of the caller, a live binding of an
older frame that an entry target of the caller names (`owner_fit`), a binding
of the entry's caller (`caller_fit`), or the state of an object a frame below
has a statement open on (`OpenStates.row_fit`). In the last case the statement's handle is not
read-only (`WritableStates.dest_writable`), so neither is the strand.
-/

namespace Kernel
namespace ReturnWrites

/-! ## A value a place takes -/

section Values
variable {Ty : Type} {tc : TypeCells Ty} {n : Nat} {t u e : Ty} {v w : Owned}

/-- A map that fits but at some parts has an entry's element type, which the
entry of an absent key fits, and its slots hold that entry where they store
none. -/
theorem keyed_entry {heap : Bool} {tag : Nat} {ps : Parts} {ex : List Path}
    (fit : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (el : tc.elem t = some e) (keyed : tc.keyed t = true) :
    tc.entryType e = true ∧ fitsF tc n e (.agg false 0 .nil) [] = true ∧
      ∀ s, (Owned.agg heap tag ps).at? [Layout.slots] = some (.keyed s) → s.numbers = false := by
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, el, keyed] at fit
  have shape := fit.2
  split at shape
  · have both := Bool.and_eq_true_iff.mp shape
    have first := Bool.and_eq_true_iff.mp both.1
    refine ⟨(Bool.and_eq_true_iff.mp first.1).2, first.2, fun s read => ?_⟩
    cases read
    exact Sparse.fits_numbers _ _ both.2
  · contradiction

/-- A slot of a value that fits its type but at places apart from the slot's
storage has an entry's type, where the storage's slots are a map's. -/
theorem entry_of_slot {s : Sparse} {j : Nat} : ∀ (l : Path) {n : Nat} {t : Ty} {v : Owned} {ex : List Path},
    fitsF tc n t v ex = true → (∀ p ∈ ex, ¬ p <+: l) → typeAtPath tc t v (l ++ [j]) = some u →
    v.at? l = some (.keyed s) → s.numbers = false ∧ tc.entryType u = true ∧ ∃ n, fitsF tc n u (.agg false 0 .nil) [] = true
  | [], n, t, v, ex, fit, free, _, read => by
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) (List.prefix_refl _)
    obtain rfl : v = .keyed s := by simpa [Owned.at?] using read
    cases n with
    | zero => simp [fitsF] at fit
    | succ n => simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte] at fit
  | i :: rest, n, t, v, ex, fit, free, typed, read => by
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
    have typed : typeAtPath tc t v (i :: (rest ++ [j])) = some u := typed
    have outer := typeAtPath_steps typed
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases v with
      | agg heap tag ps =>
        cases el : tc.elem t with
        | none =>
          obtain ⟨k, r, more⟩ : ∃ k r, rest ++ [j] = k :: r := by cases rest <;> exact ⟨_, _, rfl⟩
          rw [more] at typed
          simp only [typeAtPath, outer, el, Bool.false_eq_true, ↓reduceIte] at typed
          obtain ⟨a, field, typed⟩ := Option.bind_eq_some_iff.mp typed
          obtain ⟨c, child, typed⟩ := Option.bind_eq_some_iff.mp typed
          have kept : (pathsUnder ex i).contains [] = false :=
            Bool.eq_false_iff.mpr fun mem =>
              free _ (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)) ⟨rest, rfl⟩
          obtain ⟨c', child', fit'⟩ := part_fit_except fit top el field kept
          rw [child] at child'
          obtain rfl := Option.some.inj child'
          rw [← more] at typed
          have sub : ∀ p ∈ pathsUnder ex i, ¬ p <+: rest := by
            rintro p mem ⟨t', ht⟩
            exact free _ (mem_pathsUnder.mp mem) ⟨t', by simp [ht]⟩
          rw [show i :: rest = [i] ++ rest from rfl, ov_at?_append, child] at read
          exact entry_of_slot rest fit' sub typed read
        | some e =>
          have slots : i = Layout.slots := by
            by_cases slots : i = Layout.slots
            · exact slots
            · cases rest <;> simp [typeAtPath, outer, el, slots] at typed
          subst slots
          cases rest with
          | nil =>
            obtain rfl : e = u := by simpa [typeAtPath, outer, el] using typed
            by_cases keyed : tc.keyed t = true
            · obtain ⟨entry, absent, slots⟩ := keyed_entry fit top el keyed
              exact ⟨slots s read, entry, n, absent⟩
            · have shape := (storage_fit_except fit top el).1.resolve_left keyed
              unfold windowShapedExcept at shape
              split at shape
              · rename_i eq
                cases eq
                simp [Layout.slots, Owned.at?, Parts.get?] at read
              · contradiction
          | cons k tail =>
            have more : (tail ++ [j]).isEmpty = false := by cases tail <;> rfl
            have typed : typeAtPath tc t (.agg heap tag ps) (Layout.slots :: k :: (tail ++ [j])) = some u := typed
            simp only [typeAtPath, outer, el, more, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at typed
            obtain ⟨c, child, typed⟩ := Option.bind_eq_some_iff.mp typed
            have kept : (pathsUnder (pathsUnder ex Layout.slots) k).contains [] = false :=
              Bool.eq_false_iff.mpr fun mem =>
                free _ (mem_pathsUnder.mp (mem_pathsUnder.mp (List.contains_iff_mem.mp mem))) ⟨tail, rfl⟩
            have fit' := (storage_fit_except fit top el).2 k c child kept
            have sub : ∀ p ∈ pathsUnder (pathsUnder ex Layout.slots) k, ¬ p <+: tail := by
              rintro p mem ⟨t', ht⟩
              exact free _ (mem_pathsUnder.mp (mem_pathsUnder.mp mem)) ⟨t', by simp [ht]⟩
            rw [show Layout.slots :: k :: tail = [Layout.slots, k] ++ tail from rfl, ov_at?_append, child] at read
            exact entry_of_slot tail fit' sub typed read
      | keyed m => simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte] at fit
      | _ => simp [Owned.at?] at read

/-- What a map's element type is: that of an entry, which the entry of an
absent key fits. -/
def Entry (tc : TypeCells Ty) (u : Ty) : Prop :=
  tc.entryType u = true ∧ ∃ n, fitsF tc n u (.agg false 0 .nil) [] = true

/-- A map a place names a part of holds entries, and the part has an entry's
type, where a place above the map fits its type but at places that do not cover
the map. -/
theorem entry_of_walk {s : Store} {Z : Place} {T : Ty} {ex : List Place} {l : Path} {j : Nat} {m : Sparse}
    (fit : holdsFitExcept tc s T Z ex = true) (free : ∀ h ∈ ex, h.covers (Z.below l) = false)
    (walk : RowKept.walk tc s Z T (l ++ [j]) = some t) (parent : s.get? (Z.below l) = some (.owned (.keyed m))) :
    m.numbers = false ∧ Entry tc t := by
  have clear : ∀ p ∈ exemptUnder Z ex, ¬ p <+: l := by
    intro p mem pre
    obtain ⟨h, hh, cover⟩ := EntryOccupancy.exempt_covers mem pre
    rw [free h hh] at cover
    cases cover
  unfold holdsFitExcept at fit
  rcases Bool.or_eq_true_iff.mp fit with whole | fit
  · exact (clear [] (List.contains_iff_mem.mp whole) ⟨_, rfl⟩).elim
  split at fit
  · rename_i a base
    rw [RowKept.walk_owned base] at walk
    have read := CallFill.below base l
    rw [parent] at read
    exact entry_of_slot l fit clear walk (by simpa using read.symm)
  · cases fit

/-- A value that fits an entry's type can be stored as one. -/
theorem pack_of_fits {k i : Nat} (entry : tc.entryType u = true) (absent : fitsF tc n u (.agg false 0 .nil) [] = true)
    (fit : fitsF tc k u w [] = true) : ∃ qs, Sparse.pack false i (some w) = some qs := by
  have top : ([] : List Path).contains [] = false := rfl
  obtain ⟨a, l, vars⟩ : ∃ a l, tc.variants u = [[], a :: l] := by
    unfold TypeCells.entryType at entry
    split at entry
    · exact ⟨_, _, by assumption⟩
    · cases entry
  cases n with
  | zero => simp [fitsF] at absent
  | succ n =>
  cases k with
  | zero => simp [fitsF] at fit
  | succ k =>
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at absent
  obtain ⟨⟨⟨prim, handle⟩, _⟩, shape⟩ := absent
  have elem : tc.elem u = none := by
    cases el : tc.elem u with
    | none => rfl
    | some e => simp [el, windowShapedExcept] at shape
  cases w
  case agg heap tag ps =>
    simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, elem, vars] at fit
    obtain ⟨_, flag, body⟩ := fit
    obtain rfl : heap = false := by simpa using flag
    match tag, body with
    | 0, body =>
      have body : partsFitF (fitsF tc k) [] 0 [] ps = true := body
      cases ps with
      | nil => exact ⟨none, by simp [Sparse.pack, Sparse.packOther, Sparse.absent]⟩
      | vacant r => simp [partsFitF] at body
      | full x r => simp [partsFitF] at body
    | 1, body =>
      have body : partsFitF (fitsF tc k) [] 0 (a :: l) ps = true := body
      cases ps with
      | nil => simp [partsFitF] at body
      | vacant r => exact ⟨_, rfl⟩
      | full x r => exact ⟨_, rfl⟩
    | tag + 2, body => simp at body
  all_goals first
    | (simp [fitsF] at fit; done)
    | (simp [fitsF] at fit; simp [fit] at prim; done)
    | (simp [fitsF] at fit; simp [fit] at handle; done)

/-- A write of a part the value above it has succeeds, where that value is no
map or is a map's table of entries and the value written can be an entry's. -/
theorem put_part {s : Store} {q : Place} (last : lastPart s q = true)
    (entry : ∀ m, s.get? ⟨q.root, q.path.dropLast⟩ = some (.owned (.keyed m)) → q.path ≠ [] →
      m.numbers = false ∧ ∀ i, ∃ qs, Sparse.pack false i (some v) = some qs) :
    ∃ s', s.put q (some (.owned v)) = some s' := by
  obtain ⟨r, path⟩ := q
  rcases rel_nil_or_snoc path with rfl | ⟨l, j, rfl⟩
  · exact ⟨_, rfl⟩
  rw [RowKept.last_eq (rel_snoc_last l j).1] at last
  simp only [(rel_snoc_last l j).2] at last entry
  obtain ⟨w, parent⟩ : ∃ w, s.get? ⟨r, l⟩ = some (.owned w) := by
    generalize s.get? ⟨r, l⟩ = y at last ⊢
    cases y with
    | none => cases last
    | some z =>
      cases z with
      | owned w => exact ⟨w, rfl⟩
      | ref | range => cases last
  rw [parent] at last
  obtain ⟨a, root, read⟩ := rel_get?_owned parent
  suffices set : (w.setAt [j] (some v)).isSome = true by
    obtain ⟨a', all⟩ := Option.isSome_iff_exists.mp ((StateProof.setAt_isSome l a j (some v)).mpr ⟨w, read, set⟩)
    refine ⟨s.setRoot r (some (.owned a')), ?_⟩
    obtain ⟨i, rest, eq⟩ : ∃ i rest, l ++ [j] = i :: rest := by cases l <;> exact ⟨_, _, rfl⟩
    rw [eq] at all ⊢
    simp only [Store.put, root, all, Option.map_some]
  cases w
  case agg heap tag ps => exact StateProof.setAt_lt (c := .agg heap tag ps) (of_decide_eq_true last) _
  case keyed m =>
    obtain ⟨numbers, packs⟩ := entry m parent (by simp)
    obtain ⟨qs, packed⟩ := packs j
    simp [Owned.setAt, Sparse.set?, numbers, packed]
  all_goals simp [RowKept.inBounds] at last

/-- A place a waiting call can install its result at takes one of its type,
where the value the place lies in fits its root's type but at the place itself
and at places apart from it. -/
theorem put_ready [DecidableEq Ty] {s : Store} {rt : Root → Option Ty} {q : Place} {T : Ty} {L : List Place}
    (fixed : ∀ c, q.root ≠ .constant c) (position : pendingPosition tc s rt t q = true)
    (top : rt q.root = some T) (fit : holdsFitExcept tc s T ⟨q.root, []⟩ L = true)
    (apart : ∀ p ∈ L, p = q ∨ q.overlaps p = false) (value : fitsTy tc t v = true) :
    ∃ s', s.put q (some (.owned v)) = some s' := by
  refine put_part (pending_last position) fun m parent deep => ?_
  obtain ⟨r, path⟩ := q
  rcases rel_nil_or_snoc path with rfl | ⟨l, j, rfl⟩
  · exact (deep rfl).elim
  simp only [(rel_snoc_last l j).2] at parent
  obtain ⟨U, declared, walk⟩ := RowKept.typed_walk (Bool.and_eq_true_iff.mp position).1 fixed (by rw [top]; rfl)
  obtain rfl := Option.some.inj (top.symm.trans declared)
  have free : ∀ h ∈ L, h.covers ((⟨r, []⟩ : Place).below l) = false := by
    intro h hh
    refine Bool.eq_false_iff.mpr fun cover => ?_
    have cover : h.covers ⟨r, l⟩ = true := cover
    rcases apart h hh with rfl | no
    · have len := (ov_covers_iff.mp cover).2.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      omega
    · have over : h.covers ⟨r, l ++ [j]⟩ = true :=
        ov_covers_trans cover (ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩)
      simp [Place.overlaps, over] at no
  obtain ⟨numbers, entry, n, absent⟩ := entry_of_walk (Z := ⟨r, []⟩) fit free walk parent
  exact ⟨numbers, fun _ => pack_of_fits entry absent value⟩

end Values

/-! ## The value the place lies in -/

open ReturnStep UpdateReturn RowKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {callers fs : List (Frame P)} {g : Frame P} {y : Machine P} {q : Place} {ty : Ty} {v : Owned}

/-- A place among places of distinct roots overlaps none of the others. -/
theorem apart_of_distinct : ∀ {ds : List Place}, ds.Pairwise (fun p q => p.root ≠ q.root) → q ∈ ds →
    ∀ p ∈ ds, p = q ∨ q.overlaps p = false
  | [], _, hq, _, _ => by cases hq
  | e :: ds, distinct, hq, p, hp => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp hq with here | hq
    · rcases List.mem_cons.mp hp with same | hp
      · exact .inl (same.trans here.symm)
      · rw [here]
        exact .inr (ov_overlaps_of_root (first p hp))
    · rcases List.mem_cons.mp hp with same | hp
      · rw [same]
        exact .inr (ov_overlaps_of_root (first q hq).symm)
      · exact apart_of_distinct later hq p hp

/-- The places a waiting call's results go to have distinct roots. -/
theorem dests_distinct (before : d.R.SuspendedAgree d.m d.st.frames [] d.f (g :: fs)) :
    d.f.dests.Pairwise fun p q => p.root ≠ q.root := by
  simp only [Realized.SuspendedAgree] at before
  exact before.2.2.1.2.2

/-- The binding of a waiting frame a result is written in holds a value of its
declared type but at the place written and at places apart from it that frames
above write on their return. -/
theorem owner_fit (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (store : y.store = d.store.dropActivation d.f.act)
    (written : typedAt d.R.tc y.store (d.R.rootTy callers y.store) ty q = true) (deep : q.path ≠ []) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      WaitingWrites.Apart d.R d.m id above rest q → (∀ p ∈ holes, p = q ∨ q.overlaps p = false) →
      (d.R.valuedAt d.m).SuspendedAgree y callers holes above rest →
      ∀ k ∈ rest, ∀ x, q.root = .binding k.act x → ∃ u L, d.R.rootTy callers y.store q.root = some u ∧
        holdsFitExcept d.R.tc y.store u ⟨q.root, []⟩ L = true ∧ ∀ p ∈ L, p = q ∨ q.overlaps p = false
  | [], _, _, _, _, _, _, k, hk, _, _ => by cases hk
  | g :: rest, holes, above, suffix, place, clear, old, k, hk, x, root => by
    obtain ⟨fn, r, b, a, h, _, _⟩ := callers_here stack before suffix
    simp only [Realized.SuspendedAgree] at old
    obtain ⟨⟨fn₁, r₁, b₁, a₁, point₁, body₁, state₁, held⟩, _, pending, older⟩ := old
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point₁ body₁ state₁
    have clear' : ∀ p ∈ holes ++ above.dests, p = q ∨ q.overlaps p = false := by
      intro p hp
      rcases List.mem_append.mp hp with hole | saved
      · exact clear p hole
      · obtain ⟨_, _, _, t, _, _, _, position⟩ := pending.ready p saved
        rcases saved_apart h place saved (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1 (fun foot =>
            (EntriesTyped.typedAt_root (ended_types stack store (h.outside foot)).symm).trans written) with
          off | ⟨z, _, _, whole, _⟩
        · exact .inr off
        · exact (deep (by rw [whole]; rfl)).elim
    rcases List.mem_cons.mp hk with here | hk
    · rw [here] at root
      have live : x ∈ a₁.live := by
        by_cases live : x ∈ a₁.live
        · exact live
        · exact (WaitingKept.dead_apart h.waits place live root).elim
      obtain ⟨u, decl⟩ := h.live_own live
      unfold frameAgrees fitsIn at held
      simp only [Bool.and_eq_true] at held
      have one := List.all_eq_true.mp held.1.1.1.1 x live
      simp only [decl] at one
      refine ⟨u, holes ++ above.dests, ?_, ?_, clear'⟩
      · rw [root]
        exact (ended_types stack store (h.outside (WaitingWrites.Foot.own x))).trans (h.own_type decl)
      · rw [root]
        exact one
    · exact owner_fit stack before store written deep rest (holes ++ above.dests) g
        ((List.suffix_cons above _).trans suffix)
        (place.down h.waits (fun w hw => (h.waits.allows w hw).1) h.order) clear' older k hk x root

/-- A place outside every frame that the running frame writes on its return is
apart from the places the frames below write on theirs. -/
theorem saved_off (stack : d.st.frames = d.f :: callers) (hq : q ∈ d.f.dests)
    (out : ReturnPlaces.Outer d.R q.root) : ∀ z ∈ callers, ∀ p ∈ z.dests, q.overlaps p = false := by
  intro z hz p hp
  by_cases same : q.root = p.root
  · have apart := (ReturnPlaces.returnPlaces d.reached d.history d.st
      (List.mem_of_find?_eq_some d.running.2.2.1)).apart
    rw [stack] at apart
    exact (List.pairwise_cons.mp apart).1 z hz q hq p hp (by rw [← same]; exact out)
  · exact ov_overlaps_of_root same

/-- A binding of the entry's caller a result is written in exists and fits the
type its caller gave it but at the place written and at places apart from it. -/
theorem caller_fit (stack : d.st.frames = d.f :: callers) {results : List Owned} (ctl : d.ctl = .ret results)
    (hq : q ∈ d.f.dests) (distinct : d.f.dests.Pairwise fun p q => p.root ≠ q.root)
    {act : ActId} {x : String} (root : q.root = .binding act x) (outer : CallerAct d.R act)
    {u : Ty} (typed : d.R.rootTy callers (d.store.dropActivation d.f.act) q.root = some u) :
    (d.store.dropActivation d.f.act).rootExists q.root = true ∧
      holdsFitExcept d.R.tc (d.store.dropActivation d.f.act) u ⟨q.root, []⟩ (d.f.dests ++ callers.flatMap (·.dests)) =
        true ∧
      ∀ p ∈ d.f.dests ++ callers.flatMap (·.dests), p = q ∨ q.overlaps p = false := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have here : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  have out : ReturnPlaces.Outer d.R q.root := .inr ⟨act, x, root, outer⟩
  have away := ReturnPlaces.outer_binding d.reached mem here out
  obtain ⟨rfl, _⟩ := id outer
  have read := ReturnPlaces.dest_read d.reached d.running.2.1 mem here hq (by rw [root]; rfl)
  rw [root] at read typed away ⊢
  have top : d.st.id = [] := (show ([] : StrandId) = d.st.id from read).symm
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · have there := (FrameReach.lends_reaches d.reached.2.2.1 outer).2.1
    have acts : d.store.acts = d.m.store.acts := by
      have exec := d.ran
      unfold Realized.result at exec
      exact (PlaceFrame.rowFrame exec).1
    have other : (([], 0) : ActId) ≠ d.f.act := fun same => away x (by rw [same])
    simp only [Store.rootExists, Store.dropActivation, acts]
    exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨there, by simpa using other⟩)
  · have given : d.R.nodeOf.callerTy (callerRoot x) = some u :=
      (ReturnPlaces.caller_type d.reached mem (fun k hk => by rw [stack]; exact List.mem_cons_of_mem _ hk) outer
        _ x).symm.trans typed
    have kept := ReturnPlaces.callerFit d.reached d.history d.st mem
    rw [Strand.awaited_run d.running.2.2.2.2.1] at kept
    have fit := ReturnPlaces.row_caller d.reached d.history kept d.running stack d.ran top x u given
    rw [ctl, stack] at fit
    simp only [Control.pendingDest, List.nil_append, List.flatMap_cons] at fit
    exact OpenStates.fit_same (RootKept.dropActivation_same d.store d.f.act away) fit
  · rcases List.mem_append.mp hp with hp | hp
    · exact apart_of_distinct distinct hq p hp
    · obtain ⟨z, hz, hp⟩ := List.mem_flatMap.mp hp
      exact .inr (saved_off stack hq out z hz p hp)

/-- The state a result is written in fits the type of the statement open on it
but at the place written and at places apart from it, and the strand may write
it. -/
theorem state_fit (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (headers : HeadersMatchTheirStatements d.R) (stack : d.st.frames = d.f :: callers) {results : List Owned}
    (ctl : d.ctl = .ret results) (hq : q ∈ d.f.dests)
    (distinct : d.f.dests.Pairwise fun p q => p.root ≠ q.root) {o : ObjId} (root : q.root = .state o) :
    d.st.writes.contains o = true ∧ ∃ T L,
      d.R.rootTy callers (d.store.dropActivation d.f.act) q.root = some T ∧
      holdsFitExcept d.R.tc (d.store.dropActivation d.f.act) T ⟨q.root, []⟩ L = true ∧
      ∀ p ∈ L, p = q ∨ q.overlaps p = false := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨k, hk, fnk, jk, bk, x, point, body, label, writable⟩ :=
    WritableStates.dest_writable readOnly d.reached d.running stack hq root
  have binder : x ∈ bk.atomicBinders := BinderSet.label_binder jk (Pr.label_lt label) x label
  have atomic : bk.hasAtomic = true := StateLanding.atomic_of_binder binder
  obtain ⟨T, decl⟩ := Guards.binder_ref d.reached.1.2.2.2.1 body binder
  have opened : d.R.OpenAs k T := ⟨fnk, jk, bk, x, point, body, atomic, label, decl⟩
  have held : o ∈ d.st.holding := by
    have read := ReturnPlaces.dest_read d.reached d.running.2.1 mem (k := d.f)
      (by rw [stack]; exact List.mem_cons_self) hq (by rw [root]; rfl)
    rw [root] at read
    exact read
  have free : d.st.readOnly = false := by
    cases ro : d.st.readOnly with
    | false => rfl
    | true =>
      have no := OpenStates.openReadOnly headers d.history mem ro (g := k)
        (by rw [stack]; exact List.mem_cons_of_mem _ hk) ⟨fnk, jk, point, body, atomic, label⟩
      rw [writable] at no
      cases no
  constructor
  · have some_ : d.st.holding.isEmpty = false := by
      cases h : d.st.holding with
      | nil => rw [h] at held; cases held
      | cons => rfl
    simp only [Strand.writes, Strand.reach, some_, StrandReach.writeHolding, free, Bool.false_eq_true, ↓reduceIte]
    refine List.contains_iff_mem.mpr ?_
    rcases ((reached_strands d.reached.1 d.reached.2.2.1).2.2 d.st mem).holding with none_ | ⟨o', one⟩
    · rw [none_] at held
      cases held
    · rw [one] at held ⊢
      exact held
  obtain ⟨younger, older, split⟩ := List.append_of_mem hk
  have whole : d.st.frames = (d.f :: younger) ++ k :: older := by rw [stack, split]; rfl
  refine ⟨T, d.f.dests ++ younger.flatMap (·.dests), ?_, ?_, ?_⟩
  · rw [drop_types stack fun _ hx => hx, row_types stack fun _ hx => hx, root]
    exact OpenStates.state_type d.reached mem ((Hold.hold_inv d.reached).sh d.st mem)
      (fun z hz => by rw [stack]; exact List.mem_cons_of_mem _ hz) hk whole opened held
  · have fit := OpenStates.row_fit d.reached d.history d.history.fits d.running stack
      d.ran (d.f :: younger) k older whole T opened o held
    rw [ctl] at fit
    have fit : holdsFitExcept d.R.tc d.store T ⟨.state o, []⟩ (d.f.dests ++ younger.flatMap (·.dests)) = true := fit
    rw [root]
    exact OpenStates.fit_same (RootKept.dropActivation_same d.store d.f.act fun _ eq => nomatch eq) fit
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact apart_of_distinct distinct hq p hp
    refine .inr ?_
    obtain ⟨z, hz, hp⟩ := List.mem_flatMap.mp hp
    exact saved_off stack hq (.inl ⟨o, root⟩) z (by rw [split]; exact List.mem_append_left _ hz) p hp

/-! ## The place -/

/-- After the row of a return each place a result goes to exists, admits the
strand's write and takes that result. -/
theorem result_ready (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (headers : HeadersMatchTheirStatements d.R) (stack : d.st.frames = d.f :: g :: fs) {results : List Owned}
    (ctl : d.ctl = .ret results) {i : Nat} (hd : d.f.dests[i]? = some q) (hv : results[i]? = some v) :
    ({ kind := .write, place := q } : Access).defined (d.store.dropActivation d.f.act) d.st.writes = true ∧
      ∃ s, (d.store.dropActivation d.f.act).put q (some (.owned v)) = some s := by
  have found := d.running.2.2.1
  have hq : q ∈ d.f.dests := List.mem_of_getElem? hd
  obtain ⟨_, before⟩ := OpenStates.running_agrees d.history d.running stack
  have wf := reachableWellFormed C P d.R.code d.R.env d.m d.reached.2.2.1
  have clean : Reachability.Clean d.store := by
    have exec := d.ran
    unfold Realized.result at exec
    exact Reachability.Clean.row _ ⟨wf.2.1, activationIds_nodup d.reached.2.2.1⟩ exec
  obtain ⟨head, ⟨_, ready, distinct⟩, older⟩ := popped stack ctl before clean.1
  obtain ⟨fa, ja, ba, t, pointA, bodyA, result, position⟩ := ready i q hd
  have pointA : d.R.nodeOf d.f.point = some (fa, ja) := pointA
  have bodyA : d.R.prog[fa]? = some ba := bodyA
  have position : pendingPosition d.R.tc (d.store.dropActivation d.f.act)
      (d.R.rootTy (g :: fs) (d.store.dropActivation d.f.act)) t q = true := position
  have typed := (Bool.and_eq_true_iff.mp position).1
  have fit : fitsTy d.R.tc t v = true :=
    CountRows.return_fits d.reached d.running (by rw [← ctl]; exact d.ran) (by rw [pointA]; rfl) bodyA (v, t)
      (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hv, result⟩))
  have clear := apart_of_distinct distinct hq
  obtain ⟨fi, next, b, a, here, _, L, agree⟩ :=
    callers_here (above := d.f) (g := g) (rest := fs) stack before (by rw [stack]; exact List.suffix_refl _)
  have wf' : heldWellFormed d.m.store g.act = true := by
    unfold frameAgrees at agree
    simp only [Bool.and_eq_true] at agree
    exact agree.1.2.2
  have src : UpdateReturn.Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q :=
    dest_source stack here.waits.point here.waits.body here.waits.state
      (fun _ _ param row => entry_reference agree param row) hq
  have fixed := source_fixed stack before (a := a) here.waits.point here.waits.body src
  have last : lastPart (d.store.dropActivation d.f.act) q = true :=
    pending_last position
  suffices all : (d.store.dropActivation d.f.act).rootExists q.root = true ∧
      ({ kind := .write, place := q } : Access).admitted d.st.writes = true ∧
      (q.path ≠ [] → ∃ T L, d.R.rootTy (g :: fs) (d.store.dropActivation d.f.act) q.root = some T ∧
        holdsFitExcept d.R.tc (d.store.dropActivation d.f.act) T ⟨q.root, []⟩ L = true ∧
        ∀ p ∈ L, p = q ∨ q.overlaps p = false) by
    obtain ⟨root, admitted, owner⟩ := all
    constructor
    · simp only [Access.defined, CallFill.exists_of_last root last, admitted, beq_self_eq_true, Bool.true_or,
        Bool.and_self]
    · by_cases deep : q.path = []
      · obtain ⟨r, path⟩ := q
        obtain rfl : path = [] := deep
        exact ⟨_, rfl⟩
      · obtain ⟨T, L, top, held, apart⟩ := owner deep
        exact put_ready fixed position top held apart fit
  cases root : q.root with
  | constant c => exact (fixed c root).elim
  | frozen o =>
    have nf := pending_unfrozen position
    rw [root] at nf
    cases nf
  | word o => simp [typedAt, root, Realized.rootTy, stackRootTy] at typed
  | state o =>
    obtain ⟨writes, fits⟩ := state_fit readOnly headers stack ctl hq distinct root
    rw [root] at fits
    exact ⟨rfl, by simpa only [Access.admitted, root] using writes, fun _ => fits⟩
  | binding act x =>
    rcases CountRows.return_act d.reached d.history d.running stack rfl hq root with hold | outer
    rotate_left
    · have admitted : ({ kind := .write, place := q } : Access).admitted d.st.writes = true := by
        simp only [Access.admitted, root]
      obtain ⟨u, top⟩ : ∃ u, d.R.rootTy (g :: fs) (d.store.dropActivation d.f.act) q.root = some u := by
        cases top : d.R.rootTy (g :: fs) (d.store.dropActivation d.f.act) q.root with
        | none =>
          rw [root] at top
          simp [typedAt, root, top] at typed
        | some u => exact ⟨u, rfl⟩
      obtain ⟨there, fits, apart⟩ := caller_fit stack ctl hq distinct root outer top
      rw [← root]
      exact ⟨there, admitted, fun _ => ⟨u, _, top, fits, apart⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hold
    have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some found
    refine ⟨?_, by simp only [Access.admitted, root], fun deep => ?_⟩
    · have there := frameActivationsExist C P d.R.code d.R.env d.m d.strand d.st d.reached.2.2.1 found k
        (by rw [stack]; exact List.mem_cons_of_mem _ hk)
      have acts : d.store.acts = d.m.store.acts := by
        have exec := d.ran
        unfold Realized.result at exec
        exact (PlaceFrame.rowFrame exec).1
      have other := OpenStates.lower_act d.reached mem stack hk
      simp only [Store.rootExists, Store.dropActivation, acts]
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨there, by simpa using other⟩)
    · rw [← root]
      rcases List.mem_cons.mp hk with rfl | hk
      · have alive : x ∈ a.live := by
          by_cases alive : x ∈ a.live
          · exact alive
          · exact (source_live here src typed wf' alive root).elim
        obtain ⟨u, decl⟩ := here.live_own alive
        obtain ⟨fi₁, next₁, b₁, a₁, point₁, body₁, state₁, held⟩ := head
        obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point₁ body₁ state₁
        unfold frameAgrees fitsIn at held
        simp only [Bool.and_eq_true] at held
        have one := List.all_eq_true.mp held.1.1.1.1 x alive
        simp only [decl] at one
        refine ⟨u, d.f.dests, ?_, ?_, clear⟩
        · rw [root]
          exact (ended_types (y := dropped d) stack rfl (here.outside (WaitingWrites.Foot.own x))).trans
            (here.own_type decl)
        · rw [root]
          exact one
      · exact owner_fit (y := dropped d) stack before rfl typed deep fs d.f.dests g
          (by rw [stack]; exact List.suffix_cons _ _) (source_apart here src) clear older k hk
          x root

end ReturnWrites
end Kernel
