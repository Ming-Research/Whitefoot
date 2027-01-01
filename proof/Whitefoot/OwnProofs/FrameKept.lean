module

public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.FrozenBindings
public import Whitefoot.OwnProofs.KeySetEdits
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.RowEditClass
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.StoreEdits

/-!
# What a chain of edits keeps of a waiting frame

A frame that waits agrees with its state in one store, and a chain of edits
(`StoreEdits.Chain`) leads to another. `Carries` states what the edits must
respect for the frame to agree in the second store as well: they keep the live
bindings, the entry targets its row reaches, what its valid references
select and the key sets and handles those depend on, they leave a location of
each such reference selecting it, and they are in no binding that is not live. `Carries.agrees` is the
agreement in the second store. The row of an ordinary node and the write a
return makes to an update's target both go through it.
-/

@[expose] public section


namespace Kernel
namespace WaitingKept

open StoreEdits RowKept

/-! ## Bindings with machine names -/

section Names
variable {Ty : Type} [DecidableEq Ty] {s t : Store} {b : Body Ty} {act : ActId}

/-- The stores agree on the bindings of `act` the machine names: its entry copies. -/
def SameMachine (s t : Store) (act : ActId) : Prop :=
  ∀ n, machineName n = true → t.root? (.binding act n) = s.root? (.binding act n)

theorem SameMachine.at (h : SameMachine s t act) (y : String) :
    t.root? (.binding act (entryName y)) = s.root? (.binding act (entryName y)) := h _ (Creation.entry_machine y)

omit [DecidableEq Ty] in
theorem rows_same (h : SameMachine s t act) : rowsApartHeld t b act = rowsApartHeld s b act := by
  simp only [rowsApartHeld, h.at]

omit [DecidableEq Ty] in
theorem writes_same (h : SameMachine s t act) : writeEntryPlaces t b act = writeEntryPlaces s b act := by
  simp only [writeEntryPlaces, h.at]

omit [DecidableEq Ty] in
theorem passed_same (h : SameMachine s t act) (nd : (t.roots.map (·.1)).Nodup)
    (outside : passedRefsOutside s act = true) : passedRefsOutside t act = true := by
  unfold passedRefsOutside at outside ⊢
  apply List.all_eq_true.mpr
  rintro ⟨r, v⟩ mem
  cases r with
  | binding a n =>
    by_cases ha : a = act
    · subst ha
      cases special : machineName n with
      | false =>
        simp [passedOutside, RowPrefixReferencesProof.name_not_special special]
      | true =>
        have root := h n special
        rw [Store.root?_of_mem nd mem] at root
        exact List.all_eq_true.mp outside _ (ov_root?_mem root.symm)
    · simp [passedOutside, ha]
  | _ => rfl

/-- A location rooted at a statement's state selects through a reference the
statement's binding holds. -/
theorem state_held {tc : TypeCells Ty} {val : Valuation} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    {x : String} {r : Root} (resolved : Joins.Resolved l) (holds : locHolds tc val s act l ts base = true)
    (root : l.root = .state x) (sel : ExitHistory.Selects ts base r) :
    ∃ q ks, s.root? (.binding act x) = some (.ref q ks) := by
  have encl := Joins.enclosed_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclosed_prefix _ _ resolved encl
  rw [Joins.known_root, root] at atRoot
  have found : rootSel s act (.state x) ≠ none := by
    intro empty
    rw [empty] at atRoot
    have covers {q : Place} (h : Joins.Covered s none q) : False := by
      rcases h with ⟨p, hp, _⟩ | ⟨p, hp, _⟩
      · exact ov_cell_none hp
      · exact ov_reach_none hp
    rcases sel with ⟨q, hq, _⟩ | ⟨q, hq, _⟩
    · exact covers (atRoot.1 q hq)
    · rcases atRoot.2 q hq with under | ⟨_, es, eq, _, _⟩
      · exact covers under
      · cases eq
  simp only [rootSel] at found
  split at found
  · rename_i held
    exact ⟨_, _, held⟩
  · exact (found rfl).elim

end Names

/-! ## The frame -/

variable {Ty : Type} [DecidableEq Ty] {k : Limits} {tc : TypeCells Ty} {val : Valuation}
  {rt rt' : Root → Option Ty} {s t : Store} {tr tr' : History} {b : Body Ty} {act : ActId} {a : AState Ty}
  {L L' : List Place}

/-- Edits in no binding that may hold a reference are in none a reference is
read through: its own, an entry copy or an open statement's. -/
theorem still_read (still : ∀ x, ReferenceNames.ReadUnder b x → k.still (.binding act x))
    (named : ∀ x q ks, s.root? (.binding act x) = some (.ref q ks) → ReferenceNames.ReadUnder b x)
    {z : Holder Ty} {w : RowSelection Ty} (resolved : Joins.Resolved w.loc)
    (known : w.Known tc val act s rt b z) : ∀ n ∈ readThrough z.name w.loc.root, k.still (.binding act n) := by
  obtain ⟨u, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
  have here := still _ (.inl ⟨u, decl⟩)
  intro n hn
  cases lr : w.loc.root with
  | binding x =>
    simp only [lr, readThrough, List.mem_singleton] at hn
    rw [hn]
    exact here
  | constant c =>
    simp only [lr, readThrough, List.mem_singleton] at hn
    rw [hn]
    exact here
  | refParam x =>
    simp only [lr, readThrough, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact here
    · exact still _ (.inr ⟨x, rfl⟩)
  | state x =>
    simp only [lr, readThrough, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact here
    · obtain ⟨_, sel⟩ := ReferenceNames.selects_some known.2.1
      obtain ⟨q, ks, held⟩ := state_held resolved known.2.2.2.1 lr sel
      exact still _ (named _ q ks held)

/-- What a valid reference selected in the first store it selects in the
second, where the edits are in no binding that may hold a reference. -/
theorem known_after (law : LawfulCells tc) (chain : Chain k tc rt s t)
    (still : ∀ x, ReferenceNames.ReadUnder b x → k.still (.binding act x))
    (named : ∀ x q ks, s.root? (.binding act x) = some (.ref q ks) → ReferenceNames.ReadUnder b x)
    {z : Holder Ty} (resolved : ∀ l ∈ z.targets, Joins.Resolved l) {w : RowSelection Ty}
    (known : w.Known tc val act s rt b z) (targets : ∀ q ∈ w.targets, k.kept q)
    (base : ∀ q ∈ w.held.base, k.kept (q.below [Layout.slots])) : w.Known tc val act t rt b z := by
  have resolved := resolved w.loc known.2.2.1
  exact chain.known law (fun bad => resolved _ bad rfl) (still_read still named resolved known) targets base known

/-- Where the reference of a valid holder stands in the store `s`: at a
selection outside every frozen value, or in a frozen value that a handle it
records leads to [SHARE-1]. -/
def Stands (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId)
    (z : Holder Ty) : Prop :=
  (∃ w : RowSelection Ty, w.Known tc val act s rt b z) ∨
    ∃ G v, s.root? (.binding act z.name) = some v ∧ v.intoFrozen = true ∧ b.isRef z.name = true ∧
      FrozenAt tc val s rt b act G z v

/-- A location of such a holder selects what its binding holds. -/
theorem Stands.holds {z : Holder Ty} (h : Stands tc val s rt b act z) : ∃ v ts u,
    s.root? (.binding act z.name) = some v ∧ v.targets = some ts ∧ b.decl? z.name = some (u, .ref) ∧
      ∃ l ∈ z.targets, locHolds tc val s act l ts v.base = true := by
  rcases h with ⟨w, known⟩ | ⟨G, v, root, inside, ref, l, hl, holds, _⟩
  · obtain ⟨u, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
    exact ⟨_, _, u, known.1, known.2.1, decl, w.loc, known.2.2.1, known.2.2.2.1⟩
  · obtain ⟨u, decl⟩ := RowOperands.isRef_decl ref
    cases v with
    | owned => cases inside
    | ref p ks => exact ⟨_, _, u, root, rfl, decl, l, hl, holds⟩
    | range c es ks => exact ⟨_, _, u, root, rfl, decl, l, hl, holds⟩

omit [DecidableEq Ty] in
/-- A reference into a frozen value selects places. -/
theorem targets_of_frozen {v : Held} (inside : v.intoFrozen = true) : ∃ ts, v.targets = some ts := by
  cases v with
  | owned => cases inside
  | ref | range => exact ⟨_, rfl⟩

omit [DecidableEq Ty] in
/-- A reference into a frozen value selects only places of frozen values. -/
theorem frozen_places {r : Root} {v : Held} (wf : rangesWellFormed s = true) (root : s.root? r = some v)
    (inside : v.intoFrozen = true) :
    (∀ q ∈ v.targets.getD [], q.root.isFrozen = true) ∧ ∀ q ∈ v.base, q.root.isFrozen = true := by
  cases v with
  | owned => cases inside
  | ref p ks =>
    refine ⟨fun q hq => ?_, fun q hq => by cases hq⟩
    rw [List.mem_singleton.mp hq]
    exact inside
  | range c es ks =>
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨n, at_⟩ := (Kernel.ov_root_range wf root).1 q hq
      rw [at_]
      exact inside
    · obtain rfl := Option.some.inj hq
      exact inside

omit [DecidableEq Ty] in
/-- A reference into a frozen object cannot select inside the destination
of a write, even when that destination is its handle. -/
theorem frozen_clear {held : Held} {q : Place} (inside : held.intoFrozen = true) (nf : q.root.isFrozen = false) :
    held.selectsInside q = false := by
  have miss {p : Place} (h : p.root.isFrozen = true) : q.covers p = false := by
    refine Bool.eq_false_iff.mpr fun hit => ?_
    rw [ov_frozen_covers hit, nf] at h
    cases h
  cases held with
  | owned => rfl
  | ref p ks => exact Bool.and_eq_false_iff.mpr (.inl (miss (p := p) inside))
  | range base es ks => exact miss (p := base.toPlace) inside

/-- A chain of edits that keeps each key set and handle a reference into a
frozen value depends on leaves it standing in that value: no edit writes a
frozen value [SHARE-1]. -/
theorem frozen_after (law : LawfulCells tc) (chain : Chain k tc rt s t) (wf : rangesWellFormed s = true)
    (still : ∀ x, ReferenceNames.ReadUnder b x → k.still (.binding act x))
    (binders : ∀ n ∈ b.atomicBinders, ReferenceNames.ReadUnder b n) {G : TargetMap} {z : Holder Ty} {v : Held}
    (resolved : ∀ l ∈ z.targets, Joins.Resolved l) (keys : ∀ y ∈ v.selectors, k.kept (y.below [Layout.slots]))
    (old : FrozenAt tc val s rt b act G z v) : FrozenAt tc val t rt b act G z v := by
  refine FrozenBindings.frozenAt_kept wf (.of_all (RowEdit.frozen_root (KeySets.chain_frozen chain)))
    (fun name => by simp only [rootSel, chain.root (still _ (.inr ⟨name, rfl⟩))])
    (fun l hl m => resolved l hl _ m rfl) (fun k' _ state q hq reads handle => ?_) old
  have now := KeySets.chain_handle chain (keys q hq) handle
  exact ⟨KeySets.chain_reads law chain (keys q hq)
    (fun n => ⟨fun _ => still _ (.inr ⟨n, rfl⟩), fun eq => still _ (binders n (state n eq))⟩) reads, now.1, now.2⟩

/-- What a chain of edits from the store `s` to `t` must respect for the
activation `act` of body `b`, which agrees with its state `a` in `s` but at the
places `L`, to agree with it in `t` but at `L'`. The declared types of the
roots are `rt` before and `rt'` after. -/
structure Carries (k : Limits) (tc : TypeCells Ty) (val : Valuation) (rt rt' : Root → Option Ty) (s t : Store)
    (tr tr' : History) (b : Body Ty) (act : ActId) (a : AState Ty) (L L' : List Place) : Prop where
  law : LawfulCells tc
  chain : Chain k tc rt s t
  nd : (t.roots.map (·.1)).Nodup
  ranges : rangesWellFormed t = true
  own : ∀ x ∈ a.live, ∃ u, b.decl? x = some (u, .own)
  machine : ∀ x, machineName x = true → x ∉ a.live
  declared : ∀ x u, b.decl? x = some (u, .own) → rt (.binding act x) = some u
  still : ∀ x, x ∉ a.live → k.still (.binding act x)
  live : ∀ x ∈ a.live, k.kept (Place.binding act x)
  entries : ∀ x, b.inRow x = true → ∀ v, s.root? (.binding act (entryName x)) = some v →
    ∀ z ∈ v.targets.getD [], k.kept z
  entryTypes : ∀ (i : Nat) (x : String) (u : Ty), b.params[i]? = some (x, u, .ref) →
    ∀ v, s.root? (.binding act (entryName x)) = some v → ∀ z ∈ v.targets.getD [], rt' z.root = rt z.root
  resolved : ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l
  named : ∀ x q ks, s.root? (.binding act x) = some (.ref q ks) → ReferenceNames.ReadUnder b x
  holders : ∀ z ∈ a.holders, z.invalid = none → ∃ v ts u, s.root? (.binding act z.name) = some v ∧
    v.targets = some ts ∧ b.decl? z.name = some (u, .ref) ∧ (∀ q ∈ ts, k.kept q ∧ rt' q.root = rt q.root) ∧
    ∃ l ∈ z.targets, locHolds tc val t act l ts v.base = true
  keys : ∀ z ∈ a.holders, z.invalid = none → ∀ v, s.root? (.binding act z.name) = some v →
    ∀ y ∈ v.selectors, k.kept (y.below [Layout.slots])
  valid : ∀ z ∈ a.holders, z.invalid = none → refValid tr (.binding act z.name) = true →
    refValid tr' (.binding act z.name) = true
  fit : ∀ z u, k.kept z → typedAt tc s rt u z = true → holdsFitExcept tc s u z L = true →
    holdsFitExcept tc t u z L' = true
  word : ∀ z u, k.kept z → wordTyped tc s rt u z = true → holdsFitExcept tc s u z L = true →
    holdsFitExcept tc t u z L' = true
  quiet : ∀ q ∈ L', ∀ x, q.root = .binding act x → ∀ v, t.get? q = some v → v.releaseWork = false

namespace Carries

variable (h : Carries k tc val rt rt' s t tr tr' b act a L L')
include h

theorem ref_dead {x : String} (ref : ReferenceNames.ReadUnder b x) : x ∉ a.live := by
  rcases ref with ⟨u, decl⟩ | ⟨y, rfl⟩
  · intro live
    obtain ⟨v, own⟩ := h.own _ live
    rw [decl] at own
    cases own
  · exact h.machine _ (Creation.entry_machine y)

theorem same {x : String} (dead : x ∉ a.live) : t.root? (.binding act x) = s.root? (.binding act x) :=
  h.chain.root (h.still x dead)

theorem sameMachine : SameMachine s t act := fun _ machine => h.same (h.machine _ machine)

/-- A reference to kept places of its type's shape still selects such places. -/
private theorem sel_fits {x : String} {u : Ty} {v : Held} (root : s.root? (.binding act x) = some v)
    (typed : bindingTyped tc s rt act u x = true ∨ bindingWord tc s rt act u x = true) (kept : ∀ q ∈ v.targets.getD [], k.kept q)
    (fit : selFitsExcept tc s L u v.sel? = true) : selFitsExcept tc t L' u v.sel? = true := by
  rcases typed with typed | word
  case inr =>
    obtain ⟨q, _, held, word⟩ := bindingWord_iff.mp word
    obtain rfl := Option.some.inj (root.symm.trans held)
    exact h.word q u (kept q (by simp [Held.targets])) word fit
  simp only [bindingTyped, root] at typed
  cases v with
  | owned o => simp [Held.sel?, selFitsExcept] at fit
  | ref q => exact h.fit q u (kept q (by simp [Held.targets])) typed fit
  | range o es =>
    simp only [Held.sel?, selFitsExcept] at fit ⊢
    cases el : tc.rangeElem? u with
    | none => simp [el] at fit
    | some e =>
      simp only [el, List.all_eq_true] at fit ⊢
      simp only [EntriesTyped.elem_of_rangeElem el, List.all_eq_true] at typed
      exact fun q hq => h.fit q e (kept q (by simpa [Held.targets] using hq)) (typed q hq) (fit q hq)

private theorem binding_typed {x : String} {u : Ty} (dead : x ∉ a.live)
    (kept : ∀ v, s.root? (.binding act x) = some v → ∀ q ∈ v.targets.getD [], k.kept q ∧ rt' q.root = rt q.root)
    (old : bindingTyped tc s rt act u x = true) : bindingTyped tc t rt' act u x = true := by
  have move : ∀ q e, k.kept q ∧ rt' q.root = rt q.root → typedAt tc s rt e q = true →
      typedAt tc t rt' e q = true := by
    intro q e each typed
    rw [EntriesTyped.typedAt_root each.2]
    exact h.chain.typed each.1 typed
  unfold bindingTyped at old ⊢
  rw [h.same dead]
  cases root : s.root? (.binding act x) with
  | none => rfl
  | some v =>
    simp only [root] at old
    have each := kept v root
    cases v with
    | owned o => rfl
    | ref q => exact move q u (each q (by simp [Held.targets])) old
    | range o es =>
      cases el : tc.elem u with
      | none => simp [el] at old
      | some e =>
        simp only [el, List.all_eq_true] at old ⊢
        exact fun q hq => move q e (each q (by simpa [Held.targets] using hq)) (old q hq)

private theorem binding_word {x : String} {u : Ty} (dead : x ∉ a.live)
    (kept : ∀ v, s.root? (.binding act x) = some v → ∀ q ∈ v.targets.getD [], k.kept q ∧ rt' q.root = rt q.root)
    (old : bindingWord tc s rt act u x = true) : bindingWord tc t rt' act u x = true := by
  obtain ⟨q, ks, root, word⟩ := bindingWord_iff.mp old
  obtain ⟨keptQ, same⟩ := kept _ root q (by simp [Held.targets])
  exact bindingWord_iff.mpr ⟨q, ks, (h.same dead).trans root,
    (wordTyped_congr same rfl).trans (h.chain.word keptQ word)⟩

/-- The live bindings and entry targets keep their shapes. -/
private theorem fits (entries : entriesTyped tc s rt b act = true) (old : fitsIn tc s b act L a = true) :
    fitsIn tc t b act L' a = true := by
  simp only [fitsIn, Bool.and_eq_true] at old ⊢
  obtain ⟨live, passed⟩ := old
  refine ⟨?_, ?_⟩
  · refine List.all_eq_true.mpr fun x hx => ?_
    have was := List.all_eq_true.mp live x hx
    obtain ⟨u, decl⟩ := h.own x hx
    simp only [decl] at was ⊢
    exact h.fit _ u (h.live x hx)
      (by simp [typedAt, Place.binding, h.declared x u decl, typeUnder, Place.covers]) was
  · refine List.all_eq_true.mpr ?_
    rintro ⟨x, u, mode⟩ mem
    have was := List.all_eq_true.mp passed _ mem
    cases mode with
    | own => rfl
    | ref =>
      cases row : b.inRow x with
      | false => simp [row]
      | true =>
        have sel : ∀ s : Store, rootSel s act (.refParam x) =
            (s.root? (.binding act (entryName x))).bind Held.sel? := by
          intro s
          simp only [rootSel]
          cases s.root? (.binding act (entryName x)) with
          | none => rfl
          | some v => cases v <;> rfl
        simp only [row, Bool.not_true, Bool.or_false, sel] at was ⊢
        rw [h.sameMachine _ (Creation.entry_machine x)]
        cases root : s.root? (.binding act (entryName x)) with
        | none => simp [root, selFitsExcept] at was
        | some v =>
          rw [root, Option.bind_some] at was
          rw [Option.bind_some]
          have was : selFitsExcept tc s L u v.sel? = true := by simpa using was
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
          have one := List.all_eq_true.mp entries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
          simp only [hi, row, Bool.not_true, Bool.false_or] at one
          rw [h.sel_fits root ((Bool.or_eq_true_iff.mp one).imp id fun word => (Bool.and_eq_true_iff.mp word).2) (h.entries x row v root) was, Bool.or_true]

/-- Only live bindings hold release work, and no
place written later does. -/
private theorem owners (old : ownersLive s b act L [] a = true) : ownersLive t b act L' [] a = true := by
  refine RowOwners.owners_of ?_ h.quiet
  intro x v root work
  by_cases live : x ∈ a.live
  · obtain ⟨u, decl⟩ := h.own x live
    exact .inl ⟨u, decl, live⟩
  · rw [h.same live] at root
    exact RowOwners.seed_cases old root work

private theorem references (old : refsTyped tc s rt b act a = true) : refsTyped tc t rt' b act a = true := by
  simp only [refsTyped, Bool.and_eq_true] at old ⊢
  refine ⟨List.all_eq_true.mpr fun i hi => ?_, List.all_eq_true.mpr fun z mem => ?_⟩
  · have was := List.all_eq_true.mp old.1 i hi
    cases param : b.params[i]? with
    | none => rfl
    | some pr =>
      obtain ⟨x, u, mode⟩ := pr
      cases mode with
      | own => rfl
      | ref =>
        cases row : b.inRow x with
        | false => simp [row]
        | true =>
          simp only [param, row, Bool.not_true, Bool.false_or] at was ⊢
          have each := fun v root q hq =>
            And.intro (h.entries x row v root q hq) (h.entryTypes i x u param v root q hq)
          refine Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp was).imp
            (h.binding_typed (h.machine _ (Creation.entry_machine x)) each) fun word => ?_)
          obtain ⟨unwritten, word⟩ := Bool.and_eq_true_iff.mp word
          exact Bool.and_eq_true_iff.mpr
            ⟨unwritten, h.binding_word (h.machine _ (Creation.entry_machine x)) each word⟩
  · have was := List.all_eq_true.mp old.2 z mem
    cases valid : z.invalid with
    | some i => rfl
    | none =>
      simp only [valid, Option.isSome_none, Bool.false_or] at was ⊢
      obtain ⟨v0, ts, u, held, targets, decl, kept, _⟩ := h.holders z mem valid
      unfold holderTyped at was ⊢
      simp only [decl] at was ⊢
      have dead := h.ref_dead (.inl ⟨u, decl⟩)
      have each : ∀ v, s.root? (.binding act z.name) = some v → ∀ q ∈ v.targets.getD [],
          k.kept q ∧ rt' q.root = rt q.root := by
        intro v root q hq
        obtain rfl := Option.some.inj (held.symm.trans root)
        exact kept q (by simpa [targets] using hq)
      refine Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp was).imp (h.binding_typed dead each) fun word => ?_)
      obtain ⟨mark, word⟩ := Bool.and_eq_true_iff.mp word
      exact Bool.and_eq_true_iff.mpr ⟨mark, h.binding_word dead each word⟩

/-- The frame agrees with its state in the second store. -/
theorem agrees {lent : ObjId → Bool} (old : frameAgrees lent tc val s tr rt b act L [] a = true) :
    frameAgrees lent tc val t tr' rt' b act L' [] a = true := by
  have holder := fun (z : Holder Ty) (mem : z ∈ a.holders) (valid : z.invalid = none) =>
    holder_of_frameAgrees old mem valid
  unfold frameAgrees at old ⊢
  simp only [Bool.and_eq_true] at old ⊢
  obtain ⟨⟨⟨fit, own⟩, ⟨rows, typed⟩, wf⟩, _⟩ := old
  have typedParts := typed
  simp only [refsTyped, Bool.and_eq_true] at typedParts
  have wf' : heldWellFormed t act = true :=
    Bool.and_eq_true_iff.mpr ⟨passed_same h.sameMachine h.nd (Bool.and_eq_true_iff.mp wf).1, h.ranges⟩
  refine ⟨⟨⟨h.fits typedParts.1 fit, h.owners own⟩,
    ⟨by rw [rows_same h.sameMachine]; exact rows, h.references typed⟩, wf'⟩, ?_⟩
  refine List.all_eq_true.mpr fun z mem => ?_
  cases valid : z.invalid with
  | some i => rfl
  | none =>
    obtain ⟨v, ts, root, targets, _, exist, ref, fits⟩ := holder z mem valid
    obtain ⟨v', ts', u, root', targets', decl, keptTargets, l, hl, holds⟩ := h.holders z mem valid
    obtain rfl := Option.some.inj (root'.symm.trans root)
    obtain rfl := Option.some.inj (targets'.symm.trans targets)
    have now := (h.same (h.ref_dead (.inl ⟨u, decl⟩))).trans root
    have typedZ : bindingTyped tc s rt act u z.name = true ∨ bindingWord tc s rt act u z.name = true := by
      have was := List.all_eq_true.mp typedParts.2 z mem
      simp only [valid, Option.isSome_none, Bool.false_or, holderTyped, decl] at was
      exact (Bool.or_eq_true_iff.mp was).imp id fun word => (Bool.and_eq_true_iff.mp word).2
    have both : selFitsExcept tc s L u v'.sel? = true ∧ selectorRootsLive lent s v' = true := by
      simpa [heldFits, decl] using fits
    have fits' : selFitsExcept tc t L' u v'.sel? = true :=
      h.sel_fits root typedZ (fun q hq => (keptTargets q (by simpa [targets] using hq)).1)
        both.1
    have live : selectorRootsLive lent t v' = true := Anchors.live_moved
      (fun y hy => h.chain.sameHead (h.keys z mem valid _ root y hy) (ov_covers_below y _) below_lt
        (Q := fun x => selectorBacked x = true) fun same old => same.backed_eq.trans old)
      (fun y hy _ o => h.chain.sameHead (h.keys z mem valid _ root y hy) (ov_covers_below y _) below_lt
        (Q := fun x => x = some (.owned (.handle o))) fun same old => same.handle old)
      (.of_roots (KeySets.chain_frozen h.chain)) both.2
    simp only [Option.isSome_none, Bool.false_or, now, targets, Bool.and_eq_true]
    refine ⟨⟨⟨List.any_eq_true.mpr ⟨l, hl, holds⟩, ?_⟩, h.valid z mem valid ref⟩, ?_⟩
    · exact List.all_eq_true.mpr fun q hq =>
        h.chain.existsAt (keptTargets q hq).1 (List.all_eq_true.mp exist q hq)
    · simp only [heldFits, decl, referentHoles]
      exact Bool.and_eq_true_iff.mpr ⟨fits', live⟩

end Carries

end WaitingKept
end Kernel
