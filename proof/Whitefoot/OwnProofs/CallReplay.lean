module

public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.StateProof.Basics
public import Whitefoot.RelProofs

/-!
# Reading a call argument before an earlier consumption (L4, block F, part 3)

A successful subscript after a take reads a descriptor outside the
cleared subtree. If the take is inside that storage it edits a slot.
The same argument works for a segment because putting the saved value
back is also a slot edit. A subscript into a captured range needs no
descriptor at all.
-/

@[expose] public section


namespace Kernel.CallReplay

variable {Ty : Type}

private theorem restorePart {ps qs : Parts} {i : Nat} {old : Owned} {w : Option Owned}
    (get : ps.get? i = some (some old)) (put : ps.set? i w = some qs) :
    qs.set? i (some old) = some ps := by
  induction i generalizing ps qs with
  | zero =>
    cases ps <;> simp [Parts.get?] at get
    subst old
    cases w <;> simp [Parts.set?] at put <;> subst qs <;> rfl
  | succ i ih =>
    cases ps <;> simp [Parts.get?] at get
    all_goals
      simp only [Parts.set?] at put
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp put
      simp only [Parts.set?, ih get hr, Option.map_some]

/-- Clearing a proper part and replacing its saved value recovers the
entire enclosing value, including the tags on the way to the part. -/
private theorem restoreValue {v t old : Owned} {path : Path}
    (get : v.at? path = some old) (clear : v.setAt path none = some t) :
    t.setAt path (some old) = some v := by
  induction path generalizing v t with
  | nil => simp [Owned.setAt] at clear
  | cons i rest ih =>
    by_cases hk : ∃ e, v = .keyed e
    · obtain ⟨e, rfl⟩ := hk
      obtain ⟨x, set, edit⟩ := RowKept.edit_keyed clear
      unfold Sparse.set? at set
      obtain ⟨pw, hpw, rfl⟩ := Option.map_eq_some_iff.mp set
      have back (a : Owned) (part : e.get i = some a) :
          (e.put i pw).set? i (some a) = some (.keyed e) := by
        have undone : (e.put i pw).set? i (e.get i) = some (.keyed e) := by
          simp [Sparse.set?, Sparse.get, Sparse.numbers_put, Sparse.pack_unpack, Sparse.put_put]
        rwa [part] at undone
      rcases edit with ⟨rfl, _⟩ | ⟨a, b, part, rfl, changed⟩
      · have part : e.get i = some old := by
          cases h : e.get i with
          | none => simp [Owned.at?, h] at get
          | some a =>
            have eq : a = old := by simpa [Owned.at?, h] using get
            rw [eq]
        rw [Owned.setAt]
        simp only [List.isEmpty_nil, ↓reduceIte]
        exact back old part
      · have sub : a.at? rest = some old := by simpa only [Owned.at?, part] using get
        have undo := ih sub changed
        have next : (e.put i pw).get i = some b := by
          simp only [Sparse.get, Sparse.find_put, Sparse.numbers_put, ↓reduceIte]
          exact Sparse.unpack_pack hpw
        cases rest with
        | nil => simp [Owned.setAt] at changed
        | cons j js =>
          rw [Owned.setAt]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, next, undo]
          exact back a part
    obtain ⟨hp, tag, ps, qs, x, rfl, rfl, put, edit⟩ :=
      RowKept.edit_part clear (fun e h => hk ⟨e, h⟩)
    rcases edit with ⟨rfl, rfl⟩ | ⟨a, b, part, rfl, changed⟩
    · have part : ps.get? i = some (some old) := by
        cases h : ps.get? i with
        | none => simp [Owned.at?, h] at get
        | some c =>
          cases c with
          | none => simp [Owned.at?, h] at get
          | some a =>
            have eq : a = old := by simpa [Owned.at?, h] using get
            rw [eq]
      rw [Owned.setAt]
      simp only [List.isEmpty_nil, ↓reduceIte, restorePart part put, Option.map_some]
    · have sub : a.at? rest = some old := by simpa only [Owned.at?, part] using get
      have undo := ih sub changed
      have next := WinFacts.get?_set?_self _ _ _ _ put
      have back := restorePart part put
      cases rest with
      | nil => simp [Owned.setAt] at changed
      | cons j js =>
        rw [Owned.setAt]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, next, undo, back, Option.map_some]

/-- Replacing a root can change the order of the store's association
list. The two observations used at a call are its activations and the
value at each place. -/
theorem restoreTake {s t : Store} {d : Place} {old : Owned}
    (get : s.get? d = some (.owned old)) (clear : s.put d none = some t) :
    ∃ u, t.put d (some (.owned old)) = some u ∧ u.acts = s.acts ∧
      ∀ q, u.get? q = s.get? q := by
  have finish (r : Root) (h : Option Held) (v : Owned) (root : s.root? r = some (.owned v)) :
      let u := (s.setRoot r h).setRoot r (some (.owned v))
      u.acts = s.acts ∧ ∀ q, u.get? q = s.get? q := by
    refine ⟨by cases h <;> rfl, fun q => ?_⟩
    by_cases hr : q.root = r
    · simp only [Store.get?, hr, Store.root?_setRoot_self, root]
    · rw [Store.get?_setRoot_other _ _ hr, Store.get?_setRoot_other _ _ hr]
  obtain ⟨r, path⟩ := d
  cases path with
  | nil =>
    rw [Store.put_root] at clear
    obtain rfl := Option.some.inj clear
    exact ⟨_, Store.put_root _ _ _, finish r none old get⟩
  | cons i rest =>
    cases root : s.root? r with
    | none => simp [Store.get?, root] at get
    | some h =>
      cases h with
      | ref | range => simp [Store.get?, root] at get
      | owned v =>
        simp only [Store.get?, root] at get
        obtain ⟨w, read, eq⟩ := Option.map_eq_some_iff.mp get
        cases eq
        simp only [Store.put, root] at clear
        obtain ⟨t', edit, rfl⟩ := Option.map_eq_some_iff.mp clear
        refine ⟨_, ?_, finish r (some (.owned t')) v root⟩
        simp only [Store.put, Store.root?_setRoot_self, restoreValue read edit, Option.map_some]

variable {tc : TypeCells Ty} {val : Valuation} {rt : Root → Option Ty}
  {s u : Store} {d q : Place} {x y z : Sel} {a : StepR Ty} {ss : List (StepR Ty)}

/-- An ordinary move consumes a whole binding. For the first argument
of an update a typed interior take is also possible. -/
structure Clear (tc : TypeCells Ty) (rt : Root → Option Ty) (s u : Store) (d : Place) : Prop where
  put : s.put d none = some u
  source : d.path = [] ∨ ∃ w t, s.get? d = some (.owned w) ∧ RowEdit.addressTy tc s rt d = some t

/-- A successful read cannot be in the cleared subtree. -/
theorem uncovered {w : Owned} (put : s.put d none = some u) (get : u.get? q = some (.owned w)) :
    d.covers q = false := by
  apply Bool.eq_false_iff.mpr
  intro under
  obtain ⟨hr, l, path⟩ := ov_covers_iff.mp under
  obtain ⟨v, root, read⟩ := rel_get?_owned (r := q.root) (path := q.path) get
  rw [hr] at root
  rw [← path, ov_at?_append] at read
  obtain ⟨b, atD, _⟩ := Option.bind_eq_some_iff.mp read
  have here : u.get? d = some (.owned b) := rel_get?_of_root root atD
  rw [StateProof.get?_put_self put] at here
  contradiction

private theorem slot_uncovered (put : s.put d none = some u)
    (ok : formationStep tc val u (.one q) a = some y) (slot : a.isSlot = true) :
    d.covers q = false := by
  have reads : (∃ v, u.get? q = some (.owned v)) ∨ ∃ n h c, descriptor u q = some (n, h, c) := by
    cases hd : descriptor u q with
    | some v => exact .inr ⟨v.1, v.2.1, v.2.2, rfl⟩
    | none =>
      unfold formationStep at ok
      split at ok
      · cases a with
        | segment =>
          cases hg : u.get? q with
          | none => simp [selStep, hg] at ok
          | some v => cases v <;> simp [selStep, hg, hd] at ok
        | key _ | keys _ =>
          left
          cases hg : u.get? q with
          | none => simp [selStep, hg] at ok
          | some v =>
            cases v with
            | owned w => exact ⟨w, rfl⟩
            | _ => simp [selStep, hg] at ok
        | _ => first | cases slot; done | simp [selStep, hd] at ok
      · contradiction
  rcases reads with ⟨_, get⟩ | ⟨_, _, _, hd⟩
  · exact uncovered put get
  have word := (ov_desc_words hd).1
  unfold wordAt at word
  split at word
  · rename_i _ _ _ read
    have outside := uncovered put read
    exact Bool.eq_false_iff.mpr fun h =>
      Bool.eq_false_iff.mp outside (ov_covers_trans h (ov_covers_below q _))
  · contradiction

/-- A take leaves a handle that the store after it still holds. -/
private theorem handle_kept {o : ObjId} (put : s.put d none = some u)
    (get : u.get? q = some (.owned (.handle o))) : s.get? q = u.get? q := by
  have edit : RowKept.Edit s u d := .inr ⟨_, put⟩
  have head := edit.head (q := q) (Bool.eq_false_iff.mp (uncovered put get))
  rw [get] at head ⊢
  generalize s.get? q = w at head ⊢
  cases head
  rfl

private theorem handle_before (put : s.put d none = some u)
    (ok : formationStep tc val u (.one q) (.content : StepR Ty) = some y) : s.get? q = u.get? q := by
  have read : ∃ o, u.get? q = some (.owned (.handle o)) := by
    unfold formationStep at ok
    split at ok
    · simp only [selStep] at ok
      split at ok
      · rename_i o get
        exact ⟨o, get⟩
      · cases ok
    · cases ok
  obtain ⟨o, get⟩ := read
  exact handle_kept put get

/-- An ordinary move cannot be inside a descriptor-bearing parent.
No address type is needed in this case. -/
private theorem whole_observed (put : s.put d none = some u) (whole : d.path = [])
    (safe : d.covers q = false) (ok : formationStep tc val u (.one q) a = some y) :
    RowEdit.Observed u s q a := by
  have ne : q.root ≠ d.root := by
    intro eq
    have bad : d.covers q = true := ov_covers_iff.mpr ⟨eq, q.path, by simp [whole]⟩
    simp [safe] at bad
  have same (p : Place) (hp : p.root = q.root) : u.get? p = s.get? p := by
    apply StateProof.get?_put_apart put
    simp [Place.overlaps, Place.covers, hp, ne, Ne.symm ne]
  have word (i) : wordAt s q i = wordAt u q i := by
    rw [wordAt, wordAt, same (q.below [i]) rfl]
  refine ⟨word _, word _, word _, ?_, ?_⟩
  · cases a with
    | key i | keys i =>
      unfold formationStep at ok
      split at ok
      · cases hg : u.get? q with
        | none => simp [selStep, hg] at ok
        | some v =>
          cases v with
          | owned w =>
            cases w with
            | agg h t ps =>
              exact show ∃ h t ps ps', u.get? q = some (.owned (.agg h t ps)) ∧
                  s.get? q = some (.owned (.agg h t ps')) from
                ⟨h, t, ps, ps, hg, (same q rfl).symm.trans hg⟩
            | _ => simp [selStep, hg] at ok
          | _ => simp [selStep, hg] at ok
      · contradiction
    | _ => exact True.intro
  · rintro t i rfl
    obtain ⟨_, v, hv⟩ := RowEdit.segment_before ok
    exact ⟨v, v, hv, (same q rfl).symm.trans hv, .inl rfl⟩

/-- The plain end-of-row selection can also be carried back over a
later whole move, before recovering the checks at formation. -/
theorem steps_before_move (law : LawfulCells tc) (put : s.put d none = some u) (whole : d.path = [])
    (nd : .deref ∉ ss) (ok : stepsFrom tc val u x ss = some y) :
    stepsFrom tc val s x ss = some y := by
  induction ss generalizing x with
  | nil => exact ok
  | cons a ss ih =>
    unfold stepsFrom at ok ⊢
    simp only [List.foldl_cons, Option.bind_some] at ok ⊢
    cases first : formationStep tc val u x a with
    | none => rw [first, ov_formation_none] at ok; contradiction
    | some z =>
      have before := RowEdit.replay_step (u := s) law first (by rintro rfl; simp at nd)
        (fun e q eq => by
          subst x e
          exact handle_before put first)
        (fun q eq slot => by
          subst x
          exact whole_observed put whole (slot_uncovered put first slot) first)
      rw [before]
      rw [first] at ok
      exact ih (fun h => nd (List.mem_cons_of_mem _ h)) ok

/-- Facts needed for the new projections of an argument. An offset
within an already selected range reads no descriptor. -/
structure Projection [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (x : Sel) (a : StepR Ty) (y : Sel) : Prop where
  formed : formationStep tc val s x a = some y
  direct : a ≠ .deref
  storage : ∀ q, x = .one q → a.isSlot = true → ∃ t, RowEdit.storageAt tc s rt q = some t
  variant : ∀ tag i, a = .payload tag i →
    ∃ q hp ps, x = .one q ∧ s.get? q = some (.owned (.agg hp tag ps))
  length : ∀ i b es, a = .measure i → x = .elems b es →
    RowEdit.lengthPlace tc s rt (b.below [Layout.lengths, es.length]) = true
  fits : RowEdit.parentFits tc s rt x a = true

theorem projection [DecidableEq Ty] (fresh : RowEdit.freshStep tc val s rt x a = some y) :
    Projection tc val s rt x a y := by
  unfold RowEdit.freshStep at fresh
  split at fresh
  · rename_i parent
    refine ⟨fresh, ?_, ?_, ?_, ?_, parent⟩
    · rintro rfl
      cases x <;> simp [RowEdit.parentFits] at parent
    · rintro q rfl slot
      have h : RowEdit.slotBase tc s rt (.one q) a = true := by
        cases a <;> first | exact parent | cases slot
      have keyed (hk : (RowEdit.storageAt tc s rt q).any tc.keyed = true) :
          ∃ t, RowEdit.storageAt tc s rt q = some t := by
        cases eq : RowEdit.storageAt tc s rt q with
        | none => simp [eq] at hk
        | some t => exact ⟨t, rfl⟩
      rcases ov_baseTy_of_isSlot slot with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨t, ht⟩
      · exact keyed h
      · exact keyed h
      · refine ⟨t, ?_⟩
        cases a with
        | key _ | keys _ => cases ht
        | _ => first | simpa [RowEdit.slotBase, ht, beq_iff_eq] using h | cases ht
    · rintro tag i rfl
      cases x with
      | elems => simp [formationStep, selStep] at fresh
      | one q =>
        simp only [RowEdit.parentFits] at parent
        split at parent
        · rename_i t v ty get
          cases v with
          | agg hp actual ps =>
            have tagEq : tag = actual := beq_iff_eq.mp (Bool.and_eq_true_iff.mp parent).2
            subst actual
            exact ⟨q, hp, ps, rfl, get⟩
          | _ => simp at parent
        · contradiction
    · rintro i b es rfl rfl
      exact measure_length parent
  · contradiction

private theorem same_tag {hp tag ps} (put : s.put d none = some u)
    (get : u.get? q = some (.owned (.agg hp tag ps))) :
    ∃ before, s.get? q = some (.owned (.agg hp tag before)) := by
  have edit : RowKept.Edit s u d := .inr ⟨_, put⟩
  have head := edit.head (q := q) (Bool.eq_false_iff.mp (uncovered put get))
  rw [get] at head
  generalize s.get? q = h at head ⊢
  cases head <;> exact ⟨_, rfl⟩

/-- A take leaves a length it does not cover, and what tells it. -/
private theorem length_before (put : s.put d none = some u) (h : RowEdit.lengthPlace tc u rt q = true) :
    RowEdit.lengthPlace tc s rt q = true := by
  obtain ⟨b, n, t, rfl, storage, keyed, value⟩ := lengthPlace_iff.mp h
  have safe := uncovered put value
  refine lengthPlace_iff.mpr ⟨b, n, t, rfl, ?_, keyed, ?_⟩
  · rw [← storage]
    refine (RowEdit.storageAt_put put fun cover => ?_).symm
    rw [ov_covers_trans cover (ov_covers_below b _)] at safe
    cases safe
  · have edit : RowKept.Edit s u d := .inr ⟨_, put⟩
    have head := edit.head (q := b.below [Layout.lengths, n]) (Bool.eq_false_iff.mp safe)
    rw [value] at head
    generalize s.get? (b.below [Layout.lengths, n]) = w at head ⊢
    cases head
    rfl

/-- The walk to a place that the store after a take still types reads no parent
in the cleared subtree, so the place had that type before. -/
private theorem route_before (put : s.put d none = some u) : ∀ (l : Path) (q : Place) (t : Ty) {r : Ty},
    RowEdit.route tc u q t l = some r → RowEdit.route tc s q t l = some r
  | [], _, _, _, h => h
  | i :: rest, q, t, r, h => by
    simp only [RowEdit.route] at h ⊢
    by_cases leaf : (tc.primitive t || tc.handle t) = true
    · simp [leaf] at h
    · simp only [leaf, Bool.false_eq_true, ite_false] at h ⊢
      cases el : tc.elem t with
      | none =>
        simp only [el] at h ⊢
        cases get : u.get? q with
        | none => simp [get] at h
        | some w =>
          cases w with
          | owned v =>
            simp only [get] at h
            obtain ⟨a, part, below⟩ := Option.bind_eq_some_iff.mp h
            have same := RowEdit.partAt_put (tc := tc) put (uncovered put get) t i
            simp only [RowEdit.partAt, get] at same
            cases old : s.get? q with
            | none => simp [old, part] at same
            | some w' =>
              cases w' with
              | owned v' =>
                simp only [old] at same
                exact Option.bind_eq_some_iff.mpr ⟨a, same.symm.trans part, route_before put rest _ _ below⟩
              | _ => simp [old, part] at same
          | _ => simp [get] at h
      | some e =>
        simp only [el] at h ⊢
        cases rest with
        | nil => cases h
        | cons j tail =>
          by_cases slots : (i == Layout.slots) = true
          · simp only [slots, ite_true] at h ⊢
            exact route_before put tail _ _ h
          · simp [slots] at h
termination_by l => l.length

theorem addressTy_before {t : Ty} (put : s.put d none = some u) (h : RowEdit.addressTy tc u rt q = some t) :
    RowEdit.addressTy tc s rt q = some t := by
  unfold RowEdit.addressTy at h ⊢
  obtain ⟨T, root, walk⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨T, root, route_before put _ _ _ walk⟩

theorem storageAt_before {t : Ty} (put : s.put d none = some u) (h : RowEdit.storageAt tc u rt q = some t) :
    RowEdit.storageAt tc s rt q = some t := by
  unfold RowEdit.storageAt at h ⊢
  obtain ⟨T, addr, storage⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨T, addressTy_before put addr, storage⟩

private theorem any_before {α : Type} {o o' : Option α} {f : α → Bool} (keep : ∀ t, o = some t → o' = some t)
    (h : o.any f = true) : o'.any f = true := by
  cases o with
  | none => cases h
  | some t =>
    rw [keep t rfl]
    exact h

private theorem slotBase_before [DecidableEq Ty] (put : s.put d none = some u)
    (h : RowEdit.slotBase tc u rt x a = true) : RowEdit.slotBase tc s rt x a = true := by
  cases a with
  | key _ | keys _ =>
    cases x with
    | one q => exact any_before (fun _ => storageAt_before put) h
    | elems => cases h
  | measure _ =>
    cases x with
    | one q => rfl
    | elems b es => exact any_before (fun _ => storageAt_before put) h
  | content =>
    cases x with
    | one q => exact any_before (fun _ => addressTy_before put) h
    | elems => cases h
  | deref | field _ | payload _ _ => rfl
  | _ =>
    cases x with
    | one q =>
      simp only [RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] at h ⊢
      exact storageAt_before put h
    | elems b es =>
      simp only [RowEdit.slotBase, StepR.baseTy?] at h ⊢
      exact any_before (fun _ => storageAt_before put) h

/-- What a step the store after a take allows leaves was so before it. -/
theorem parentFits_before [DecidableEq Ty] (put : s.put d none = some u)
    (h : RowEdit.parentFits tc u rt x a = true) : RowEdit.parentFits tc s rt x a = true := by
  cases x with
  | elems b es =>
    cases a with
    | measure i => exact length_before put h
    | content | deref => cases h
    | _ => simp only [RowEdit.parentFits] at h ⊢; exact slotBase_before put h
  | one q =>
    cases a with
    | deref => cases h
    | field i | payload k i =>
      simp only [RowEdit.parentFits] at h ⊢
      split at h
      · rename_i t v ty get
        cases v with
        | agg hp tag ps =>
          obtain ⟨_, read⟩ := same_tag put get
          rw [addressTy_before put ty, read]
          exact h
        | _ => simp at h
      · cases h
    | measure i =>
      have h : (((RowEdit.addressTy tc u rt q).any fun t => wordPath tc t [i]) ||
        (RowEdit.storageAt tc u rt q).any fun t => tc.boundsPart t i) = true := h
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp
        (any_before fun _ => addressTy_before put) (any_before fun _ => storageAt_before put))
    | content =>
      have h : (((RowEdit.addressTy tc u rt q).any fun t =>
          tc.handle t && (stepTy tc t (.content : StepR Ty)).isSome) &&
          match u.get? q with
          | some (.owned (.handle _)) => true
          | _ => false) = true := h
      obtain ⟨slot, value⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨any_before (fun _ => addressTy_before put) slot, ?_⟩
      split at value
      · rename_i o get
        rw [handle_kept put get, get]
      · cases value
    | _ => simp only [RowEdit.parentFits] at h ⊢; exact slotBase_before put h

theorem Projection.before [DecidableEq Ty] (law : LawfulCells tc) (take : Clear tc rt s u d)
    (h : Projection tc val u rt x a y) : Projection tc val s rt x a y := by
  refine ⟨RowEdit.replay_step law h.formed h.direct ?_ ?_, h.direct, ?_, ?_,
    fun i b es ha hx => length_before take.put (h.length i b es ha hx), parentFits_before take.put h.fits⟩
  · rintro rfl q rfl
    exact handle_before take.put h.formed
  · rintro q rfl slot
    have safe := slot_uncovered take.put h.formed slot
    rcases take.source with whole | ⟨w, t, read, typed⟩
    · exact whole_observed take.put whole safe h.formed
    obtain ⟨_, put, _, same⟩ := restoreTake read take.put
    obtain ⟨_, base⟩ := h.storage q rfl slot
    have addr : RowEdit.addressTy tc u rt d = some t := by
      rw [RowEdit.addressTy_put (q := d) take.put (fun _ => Nat.le_refl _), typed]
    exact RowEdit.observed_restore law base addr safe put same h.formed
  · rintro q rfl slot
    have safe := slot_uncovered take.put h.formed slot
    have eq : RowEdit.storageAt tc u rt q = RowEdit.storageAt tc s rt q :=
      RowEdit.storageAt_put take.put (fun hc => False.elim (Bool.eq_false_iff.mp safe hc))
    rw [← eq]
    exact h.storage q rfl slot
  · intro tag i ha
    obtain ⟨q, hp, _, hq, get⟩ := h.variant tag i ha
    obtain ⟨ps, read⟩ := same_tag take.put get
    exact ⟨q, hp, ps, hq, read⟩

/-- A successful suffix after a holder, or the entire direct path.
The intermediate selections are kept even for an empty range. -/
inductive Walk [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) :
    Sel → List (StepR Ty) → Sel → Prop where
  | nil (x : Sel) : Walk tc val s rt x [] x
  | cons {x y z : Sel} {a : StepR Ty} {ss : List (StepR Ty)}
      (head : Projection tc val s rt x a y) (rest : Walk tc val s rt y ss z) :
      Walk tc val s rt x (a :: ss) z

theorem Walk.of_fresh [DecidableEq Ty] (h : ss.foldl
    (fun (o : Option Sel) a => o.bind fun z => RowEdit.freshStep tc val s rt z a) (some x) = some y) :
    Walk tc val s rt x ss y := by
  induction ss generalizing x with
  | nil =>
    have eq : x = y := Option.some.inj h
    subst x
    exact .nil y
  | cons a ss ih =>
    simp only [List.foldl_cons, Option.bind_some] at h
    cases he : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [he] at h
      have absent := RowEdit.fresh_fold ss none h
      rw [ov_formation_none] at absent
      contradiction
    | some z =>
      rw [he] at h
      exact .cons (projection he) (ih h)

theorem Walk.steps [DecidableEq Ty] (h : Walk tc val s rt x ss y) : stepsFrom tc val s x ss = some y := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [stepsFrom, List.foldl_cons, Option.bind_some, head.formed]
    exact ih

/-- A walk is checked in its store: a fresh resolution takes it there. -/
theorem Walk.fresh [DecidableEq Ty] (h : Walk tc val s rt x ss y) : ss.foldl
    (fun (o : Option Sel) a => o.bind fun z => RowEdit.freshStep tc val s rt z a) (some x) = some y := by
  induction h with
  | nil => rfl
  | @cons x y z a ss head _ ih =>
    have step : RowEdit.freshStep tc val s rt x a = some y := by
      unfold RowEdit.freshStep
      rw [ite_eq_left head.fits]
      exact head.formed
    simp only [List.foldl_cons, Option.bind_some, step]
    exact ih

theorem Walk.before [DecidableEq Ty] (law : LawfulCells tc) (take : Clear tc rt s u d)
    (h : Walk tc val u rt x ss y) : Walk tc val s rt x ss y := by
  induction h with
  | nil => exact .nil _
  | cons head _ ih => exact .cons (head.before law take) ih

/-- Each measure `p` takes of selected entries is at a place that holds their
number. -/
def LengthsHeld (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (p : RPlace Ty) : Prop :=
  ∀ (n i : Nat) b es, p.steps[n]? = some (.measure i) →
    concretize tc val s act (p.take n) = some (.elems b es) →
    RowEdit.lengthPlace tc s rt (b.below [Layout.lengths, es.length]) = true

/-- The checked prefix before each newly selected field or slot.
Comparing rows also uses the exact selection, via `Walk.steps`. -/
structure Checked (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (p : RPlace Ty) (x : Sel) : Prop where
  concrete : concretize tc val s act p = some x
  bounds : boundsHold tc val s act p = true
  shape : shapedAlong tc val s act p = true
  variants : variantsProved (fun q => q.holds tc val s act) p = true
  lengths : LengthsHeld tc val s rt act p

variable {act : ActId} {p : RPlace Ty}

theorem Checked.snoc [DecidableEq Ty] (h : Checked tc val s rt act p x) (step : Projection tc val s rt x a y) :
    Checked tc val s rt act (p.extend [a]) y := by
  obtain ⟨bound, shape⟩ := RowComparison.snoc_bound h.concrete step.formed h.bounds h.shape
  refine ⟨?_, bound, shape, ?_, ?_⟩
  · rw [show p.extend [a] = ⟨p.root, p.steps ++ [a]⟩ from rfl, ov_conc_snoc, h.concrete]
    exact (formation_ok step.formed).1
  · simp only [variantsProved, List.all_eq_true, List.mem_range]
    intro i hi
    by_cases lt : i < p.steps.length
    · have cut : (p.extend [a]).take i = p.take i := by
        simp [RPlace.take, RPlace.extend, List.take_append_of_le_length (Nat.le_of_lt lt)]
      rw [show (p.extend [a]).steps[i]? = p.steps[i]? from List.getElem?_append_left lt, cut]
      exact List.all_eq_true.mp h.variants i (List.mem_range.mpr lt)
    · have eq : i = p.steps.length := by simp [RPlace.extend] at hi; omega
      subst i
      have last : (p.extend [a]).take p.steps.length = p := by
        simp [RPlace.take, RPlace.extend]
      rw [show (p.extend [a]).steps[p.steps.length]? = some a by simp [RPlace.extend], last]
      cases a with
      | payload tag j =>
        obtain ⟨q, hp, ps, hx, get⟩ := step.variant tag j rfl
        simp [Query.holds, h.concrete, hx, get]
      | _ => rfl
  · intro i m b es at' pick
    by_cases lt : i < p.steps.length
    · have cut : (p.extend [a]).take i = p.take i := by
        simp [RPlace.take, RPlace.extend, List.take_append_of_le_length (Nat.le_of_lt lt)]
      rw [cut] at pick
      exact h.lengths i m b es ((List.getElem?_append_left lt).symm.trans at') pick
    · have hi := (List.getElem?_eq_some_iff.mp at').1
      have eq : i = p.steps.length := by simp [RPlace.extend] at hi; omega
      subst i
      have last : (p.extend [a]).take p.steps.length = p := by
        simp [RPlace.take, RPlace.extend]
      rw [last, h.concrete] at pick
      have step' : a = .measure m := by simpa [RPlace.extend] using at'
      exact step.length m b es step' (Option.some.inj pick)

theorem Walk.checked [DecidableEq Ty] (h : Walk tc val s rt x ss y) (start : Checked tc val s rt act p x) :
    Checked tc val s rt act (p.extend ss) y := by
  induction h generalizing p with
  | nil => simpa [RPlace.extend] using start
  | cons head _ ih => simpa [RPlace.extend] using ih (start.snoc head)

section
variable {C P : Type} [Code C P] [DecidableEq Ty] {r : RowDone C P Ty}
  {i j : Nat}

/-- Two actual access cuts in the same realized row. In particular
the upper cut can be the end of the row. -/
structure Interval (r : RowDone C P Ty) (i j : Nat) (s u : Store) : Prop where
  lo : r.snapshot i = some s
  hi : r.snapshot j = some u
  order : i ≤ j
  within : j ≤ (RowEvent.accesses r.events).length

def During (r : RowDone C P Ty) (i j : Nat) (test : RowAccess r.toRowRun → Prop) : Prop :=
  ∀ a : RowAccess r.toRowRun, i ≤ (RowEvent.accesses a.prior).length → (RowEvent.accesses a.prior).length < j → test a

theorem Interval.forward (h : Interval r i j s u) (prop : Store → Prop) (start : prop s)
    (advance : During r i j (fun a => prop a.before → prop a.after)) : prop u := by
  have walk (n : Nat) (toCut : i + n ≤ j) : ∀ t, r.snapshot (i + n) = some t → prop t := by
    induction n with
    | zero =>
      intro t ht
      have eq := Option.some.inj (ht.symm.trans h.lo)
      exact eq.symm ▸ start
    | succ n ih =>
      intro t ht
      have within := h.within
      obtain ⟨a, atIndex⟩ := r.access_at (i + n) (by omega)
      have after := a.snapshot_after
      rw [atIndex] at after
      have eq : t = a.after := Option.some.inj (ht.symm.trans after)
      rw [eq]
      apply advance a (by omega) (by omega)
      apply ih (by omega)
      rw [← atIndex]
      exact a.path.storeBefore
  have eq := Nat.add_sub_of_le h.order
  exact walk (j - i) (Nat.le_of_eq eq) u (by rw [eq]; exact h.hi)

theorem Interval.backward (h : Interval r i j s u) (prop : Store → Prop) (last : prop u)
    (back : During r i j (fun a => prop a.after → prop a.before)) : prop s :=
  h.forward (fun t => prop t → prop s) id (fun a lo hi prev now => prev (back a lo hi now)) last

/-- Earlier arguments, including the marked take, precede the
formation whose physical checks are available. -/
theorem Interval.earlier (h : Interval r i j s u) (law : LawfulCells tc)
    (access : During r i j (fun a => a.before = a.after ∨ Clear tc rt a.before a.after a.access.place))
    (formed : Walk tc val u rt x ss y) : Walk tc val s rt x ss y := by
  apply h.backward (fun t => Walk tc val t rt x ss y) formed
  intro a lo hi rest
  rcases access a lo hi with eq | take
  · exact eq.symm ▸ rest
  · exact rest.before law take

/-- After the argument's formation, a move can only clear a whole
binding. The end-of-row check determines the exact selection here. -/
theorem Interval.later (h : Interval r i j s u) (law : LawfulCells tc)
    (access : During r i j (fun a => a.before = a.after ∨
      (a.access.place.path = [] ∧ a.before.put a.access.place none = some a.after)))
    (nd : .deref ∉ ss) (formed : stepsFrom tc val u x ss = some y) :
    stepsFrom tc val s x ss = some y := by
  apply h.backward (fun t => stepsFrom tc val t x ss = some y) formed
  intro a lo hi rest
  rcases access a lo hi with eq | ⟨whole, put⟩
  · exact eq.symm ▸ rest
  · exact steps_before_move law put whole nd rest

private theorem clear_holder {root : Root} (put : s.put d none = some u)
    (found : (u.root? root).bind Held.sel? = some x) :
    (s.root? root).bind Held.sel? = some x := by
  have set {w : Option Held} (eq : u = s.setRoot d.root w) (no : w.bind Held.sel? = none) :
      (s.root? root).bind Held.sel? = some x := by
    rw [eq] at found
    by_cases h : root = d.root
    · rw [h, Store.root?_setRoot_self, no] at found
      contradiction
    rw [Store.root?_setRoot_other _ _ h] at found
    exact found
  unfold Store.put at put
  split at put
  · exact set (Option.some.inj put).symm rfl
  · split at put <;> try contradiction
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp put
    exact set eq.symm rfl

private theorem clear_reference {root : Root} {held : Held} (put : s.put d none = some u)
    (found : u.root? root = some held) (ref : held.sel? ≠ none) : s.root? root = some held := by
  have set {w : Option Held} (eq : u = s.setRoot d.root w) (no : w.bind Held.sel? = none) :
      s.root? root = some held := by
    rw [eq] at found
    by_cases h : root = d.root
    · rw [h, Store.root?_setRoot_self] at found
      rw [found] at no
      exact absurd no ref
    rw [Store.root?_setRoot_other _ _ h] at found
    exact found
  unfold Store.put at put
  split at put
  · exact set (Option.some.inj put).symm rfl
  · split at put <;> try contradiction
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp put
    exact set eq.symm rfl

/-- Clearing values installs no reference, so a binding that holds one after
the interval held the same one before it. -/
theorem Interval.reference (h : Interval r i j s u) {root : Root} {held : Held}
    (access : During r i j (fun a => a.before = a.after ∨ a.before.put a.access.place none = some a.after))
    (found : u.root? root = some held) (ref : held.sel? ≠ none) : s.root? root = some held := by
  apply h.backward (fun t => t.root? root = some held) found
  intro a lo hi rest
  rcases access a lo hi with eq | put
  · exact eq.symm ▸ rest
  · exact clear_reference put rest ref

theorem Interval.holder (h : Interval r i j s u) {root : Root}
    (access : During r i j (fun a => a.before = a.after ∨ a.before.put a.access.place none = some a.after))
    (found : (u.root? root).bind Held.sel? = some x) :
    (s.root? root).bind Held.sel? = some x := by
  apply h.backward (fun t => (t.root? root).bind Held.sel? = some x) found
  intro a lo hi rest
  rcases access a lo hi with eq | put
  · exact eq.symm ▸ rest
  · exact clear_holder put rest

/-- Split only at the actual's snapshot. The target of an update
can be a proper part, while every subsequent move is whole. -/
structure Evaluation (r : RowDone C P Ty) (rt : Root → Option Ty)
    (i j k : Nat) (s now u : Store) : Prop where
  first : Interval r i j s now
  last : Interval r j k now u
  preceding : During r i j (fun a => a.before = a.after ∨ Clear r.R.tc rt a.before a.after a.access.place)
  following : During r j k (fun a => a.before = a.after ∨
    (a.access.place.path = [] ∧ a.before.put a.access.place none = some a.after))

variable {k : Nat} {now : Store}

theorem Evaluation.holder (e : Evaluation r rt i j k s now u) {root : Root}
    (found : (u.root? root).bind Held.sel? = some x) :
    (s.root? root).bind Held.sel? = some x ∧ (now.root? root).bind Held.sel? = some x := by
  have middle := e.last.holder (fun a lo hi => (e.following a lo hi).imp_right And.right) found
  exact ⟨e.first.holder (fun a lo hi => (e.preceding a lo hi).imp_right Clear.put) middle, middle⟩

theorem Evaluation.walk (e : Evaluation r rt i j k s now u) (law : LawfulCells r.R.tc)
    (nd : .deref ∉ ss)
    (fresh : ss.foldl (fun (o : Option Sel) a => o.bind fun w =>
      RowEdit.freshStep r.R.tc val now rt w a) (some x) = some z)
    (finalSel : stepsFrom r.R.tc val u x ss = some y) :
    z = y ∧ Walk r.R.tc val s rt x ss y := by
  have path := Walk.of_fresh fresh
  have same := Option.some.inj (path.steps.symm.trans (e.last.later law e.following nd finalSel))
  subst z
  exact ⟨rfl, e.first.earlier law e.preceding path⟩

/-- The place a prefix of an argument's steps selects where the call is made,
it selected at the earlier cut. A step into a frozen value follows it: only
then is that place told by itself. -/
theorem Evaluation.crossing (e : Evaluation r rt i j k s now u) (law : LawfulCells r.R.tc)
    {front rest : List (StepR Ty)} (nd : .deref ∉ front ++ rest)
    (fresh : (front ++ rest).foldl (fun (o : Option Sel) a => o.bind fun w =>
      RowEdit.freshStep r.R.tc val now rt w a) (some x) = some z)
    (finalSel : stepsFrom r.R.tc val u x (front ++ rest) = some y) {q : Place}
    (mid : front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep r.R.tc val u w a) (some x) =
      some (.one q)) :
    front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep r.R.tc val s w a) (some x) = some (.one q) := by
  unfold stepsFrom at finalSel
  rw [List.foldl_append] at fresh finalSel
  rcases hf : front.foldl (fun (o : Option Sel) a => o.bind fun w =>
      RowEdit.freshStep r.R.tc val now rt w a) (some x) with _ | m
  · rw [hf, RowEdit.freshFold_none] at fresh
    cases fresh
  rcases hu : front.foldl (fun (o : Option Sel) a => o.bind fun w =>
      formationStep r.R.tc val u w a) (some x) with _ | m'
  · rw [hu, ov_formation_none] at finalSel
    cases finalSel
  obtain ⟨_, path⟩ := e.walk (x := x) (ss := front) (val := val) law
    (fun h => nd (List.mem_append_left _ h)) hf hu
  obtain rfl : m' = .one q := Option.some.inj ((RowBinding.formation_raw front (some x) hu).symm.trans mid)
  exact RowBinding.formation_raw front (some x) path.steps

/-- What the evaluation of an argument tells of its walk at the earlier cut:
the walk starts there where it starts at the call, is checked there, and a
place it leaves by a step, it leaves there too. -/
def Replayed (r : RowDone C P Ty) (val : Valuation) (rt : Root → Option Ty) (s u : Store) (p : RPlace Ty)
    (y : Sel) : Prop :=
  ∃ x, RowOperands.startSel r.context u r.f.act [] p = some x ∧ RowOperands.startSel r.context s r.f.act [] p = some x ∧
    (writtenSteps r.context p).2.foldl (fun (o : Option Sel) a => o.bind fun w =>
      RowEdit.freshStep r.R.tc val s rt w a) (some x) = some y ∧
    ∀ (front rest : List (StepR Ty)) (q : Place), (writtenSteps r.context p).2 = front ++ rest →
      front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep r.R.tc val u w a) (some x) = some (.one q) →
      front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep r.R.tc val s w a) (some x) = some (.one q)

variable {pre : List (Ev Ty)} {name : String}

/-- A direct argument starts at a binding or a named constant. -/
theorem Evaluation.direct (e : Evaluation r rt i j k s now u) (law : LawfulCells r.R.tc)
    (nd : .deref ∉ p.steps) (root : ∀ st, rootSel st r.f.act p.root = some x)
    (fresh : RowEdit.fresh r.context val r.m.store now rt r.f.act (r.captures pre).refs p = some z)
    (finalSel : resolveFormation r.context val u r.f.act [] p = some y) :
    z = y ∧ resolveFormation r.context val s r.f.act [] p = some y ∧
      Checked r.R.tc val s rt r.f.act p y ∧ Replayed r val rt s u p y := by
  unfold RowEdit.fresh at fresh
  unfold resolveFormation at finalSel ⊢
  rw [RowBinding.direct_resolution nd, root] at fresh finalSel ⊢
  obtain ⟨eq, path⟩ := e.walk (x := x) (ss := p.steps) (val := val) law nd fresh finalSel
  have none_ : holderOf r.context p = none := by
    rcases p with ⟨base, steps⟩
    unfold holderOf
    split
    · rename_i eq
      exact absurd (show .deref ∈ steps by rw [show steps = _ from eq]; exact List.mem_cons_self) nd
    · rfl
  have written : (writtenSteps r.context p).2 = p.steps := by
    unfold writtenSteps
    rw [none_]
  have start (st : Store) : RowOperands.startSel r.context st r.f.act [] p = some x := by
    unfold RowOperands.startSel
    rw [none_]
    exact root st
  refine ⟨eq, path.steps, path.checked (p := ⟨p.root, []⟩) ⟨root s, rfl, rfl, rfl, fun _ _ _ _ no => by cases no⟩,
    x, start u, start s, by rw [written]; exact path.fresh, fun front rest q cut mid => ?_⟩
  rw [written] at cut
  exact e.crossing law (cut ▸ nd) (cut ▸ fresh) (cut ▸ finalSel) mid

omit [DecidableEq Ty] in
theorem held_start (tc : TypeCells Ty) (val : Valuation) (rt : Root → Option Ty) (act : ActId)
    (held : (s.root? (.binding act name)).bind Held.sel? = some x) :
    Checked tc val s rt act ⟨.binding name, [.deref]⟩ x := by
  refine ⟨?_, rfl, rfl, rfl, fun n _ _ _ no => by
    cases n with
    | zero => cases no
    | succ n => cases n <;> cases no⟩
  obtain ⟨v, hv, picked⟩ := Option.bind_eq_some_iff.mp held
  cases v with
  | owned => cases picked
  | ref | range =>
    simp only [concretize, rootSel, List.foldl_cons, Option.bind_some, List.foldl_nil,
      selStep, Place.binding, Store.get?_root, hv]
    exact picked

/-- A holder can have been rebound earlier in this node, and can
be invalidated by the call. Use its capture only at the earlier cut. -/
theorem Evaluation.through (e : Evaluation r rt i j k s now u) (law : LawfulCells r.R.tc)
    {prior : List RowEvent} (cut : r.boundary pre s prior)
    (ref : r.b.isRef name = true) (nd : .deref ∉ ss)
    (fresh : RowEdit.fresh r.context val r.m.store now rt r.f.act (r.captures pre).refs
      ⟨.binding name, .deref :: ss⟩ = some z)
    (finalSel : resolveFormation r.context val u r.f.act [] ⟨.binding name, .deref :: ss⟩ = some y) :
    z = y ∧ resolveFormation r.context val s r.f.act [] ⟨.binding name, .deref :: ss⟩ = some y ∧
      Checked r.R.tc val s rt r.f.act ⟨.binding name, .deref :: ss⟩ y ∧
      Replayed r val rt s u ⟨.binding name, .deref :: ss⟩ y := by
  have hr : r.context.body.isRef name = true := ref
  simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup] at finalSel
  cases he : (u.root? (.binding r.f.act name)).bind Held.sel? with
  | none =>
    rw [he, ov_formation_none] at finalSel
    contradiction
  | some start =>
    rw [he] at finalSel
    obtain ⟨before, middle⟩ := e.holder he
    have atSource : ss.foldl (fun (o : Option Sel) a => o.bind fun w =>
        RowEdit.freshStep r.R.tc val now rt w a) (some start) = some z := by
      rcases RowBinding.boundary_lookup (d := r.toRowContext.toInput) cut before with absent | captured
      · simp only [RowEdit.fresh, resolvePlaceWith, formationStore, hr, ↓reduceIte, absent, middle] at fresh
        exact fresh
      · simp only [RowEdit.fresh, resolvePlaceWith, hr, ↓reduceIte, captured] at fresh
        exact fresh
    obtain ⟨eq, path⟩ := e.walk (ss := ss) (val := val) law nd atSource finalSel
    have holder : holderOf r.context ⟨.binding name, .deref :: ss⟩ = some name := by simp only [holderOf, hr, ↓reduceIte]
    have written : (writtenSteps r.context ⟨.binding name, .deref :: ss⟩).2 = ss := by
      unfold writtenSteps
      rw [holder]
    refine ⟨eq, ?_, path.checked (held_start r.R.tc val rt r.f.act before), start, ?_, ?_,
      by rw [written]; exact path.fresh, fun front rest q cut mid => ?_⟩
    · simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup, before]
      exact path.steps
    · unfold RowOperands.startSel
      rw [holder]
      exact he
    · unfold RowOperands.startSel
      rw [holder]
      exact before
    · rw [written] at cut
      exact e.crossing law (cut ▸ nd) (cut ▸ atSource) (cut ▸ finalSel) mid

end

end Kernel.CallReplay
