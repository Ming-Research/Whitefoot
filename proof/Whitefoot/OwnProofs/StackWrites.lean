module

public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.Suspended

/-!
# Writing a value where a stack of frames expects one (#1674, #1797, #1876)

A returned result and what the host gives are owned values written to a ready
place (`Write`). The write is one edit, a chain of length one
(`StoreEdits.Chain`), so `WaitingKept.Carries` gives a frame's agreement after
it, and `CallFill.fill` gives the shape of what is written.

A frame asks four facts of the place (`Site`): it is in no binding of the frame
that is not live, it is no proper ancestor of an entry target the frame's row
reaches, no valid reference of the frame selects a place strictly inside it, and
it covers no key set such a reference depends on. A write at one place keeps
these facts of another (`Write.site`) and what the frame's agreement rests on
(`Write.facts`), so several values are written one after the other.

`Write.frame` is the agreement of one frame after the write, and `below_write`
that of the frames that wait below it in a stack.
-/

@[expose] public section


namespace Kernel
namespace UpdateReturn

open StoreEdits RowKept WaitingWrites WaitingKept

/-! ## The write -/

section Edit
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {rt : Root → Option Ty} {s t : Store}
  {tr tr' : History} {q z : Place} {ty : Ty} {v : Owned}

/-- An edit at `q` keeps what it is no proper ancestor of. -/
def around (q : Place) : Limits where
  kept := Protected q
  apart z := q.overlaps z = false
  under := [q]

/-- The result `v` of type `ty` is written to the ready place `q`. -/
structure Write (tc : TypeCells Ty) (rt : Root → Option Ty) (s t : Store) (tr tr' : History) (q : Place)
    (ty : Ty) (v : Owned) : Prop where
  law : LawfulCells tc
  put : s.put q (some (.owned v)) = some t
  fixed : ∀ c, q.root ≠ .constant c
  position : pendingPosition tc s rt ty q = true
  fit : fitsTy tc ty v = true
  ranges : rangesWellFormed s = true
  nd : (t.roots.map (·.1)).Nodup
  closed : RowEdit.ClosedTypes rt
  recorded : ∀ r w ts, s.root? r = some w → w.targets = some ts → ∃ i, lastBind tr r = some (i, ts, w.support)
  trace : ∃ x a, tr' = tr.push ⟨x, Creation.written q, a, false⟩

omit [DecidableEq Ty] in
/-- A place an edit is at or above, and is no proper ancestor of, is the
edited one. -/
theorem same_of_protected (cover : q.covers z = true) (kept : Protected q z) : z = q := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
  have len : z.path.length ≤ q.path.length :=
    Nat.le_of_not_lt fun lt => kept q cover lt (ov_covers_refl q)
  exact covers_antisymm (ov_covers_iff.mpr ⟨root.symm, by
    rw [pre.eq_of_length (Nat.le_antisymm pre.length_le len)]; exact List.prefix_refl _⟩) cover

omit [DecidableEq Ty] in
theorem still_around {r : Root} (ne : q.root ≠ r) : (around q).still r :=
  .inl (ov_overlaps_of_root ne)

omit [DecidableEq Ty] in
/-- No step of a storage's type ends at its slots component. -/
theorem slots_untyped {o : Place} {T A : Ty} (storage : RowEdit.storageAt tc s rt o = some T)
    (address : RowEdit.addressTy tc s rt (o.below [Layout.slots]) = some A) : False := by
  obtain ⟨at', _, el, elem⟩ := RowEdit.storage_facts storage
  unfold RowEdit.addressTy at at' address
  cases top : rt o.root with
  | none => simp [top] at at'
  | some U =>
    have short : RowEdit.route tc s ⟨o.root, []⟩ U o.path = some T := by simpa [top] using at'
    have long : RowEdit.route tc s ⟨o.root, []⟩ U (o.path ++ [Layout.slots]) = some A := by
      simpa [Place.below, top] using address
    have bad := RowEdit.route_cut short long
    simp [RowEdit.route, elem] at bad

/-- A place that covers a live key set or handle holds release work: the set's
own storage or the handle. -/
theorem selector_work {y : Place} (live : selectorBacked (s.get? y) = true) (cover : q.covers y = true) :
    ∃ w, s.get? q = some w ∧ w.releaseWork = true := by
  obtain ⟨o, get, work⟩ : ∃ o, s.get? y = some (.owned o) ∧ o.releaseWork = true := by
    unfold selectorBacked at live
    split at live
    · rename_i ps get
      refine ⟨_, get, ?_⟩
      cases h : (Owned.agg true 0 ps).releaseWork with
      | true => rfl
      | false => cases (RowOwners.empty_agg.mp h).1
    · rename_i x get
      exact ⟨_, get, by simp [Owned.releaseWork, Owned.handles]⟩
    · cases live
  have above : ∀ {u w : Owned} {l : Path}, u.at? l = some w → w.releaseWork = true → u.releaseWork = true := by
    intro u w l part full
    cases h : u.releaseWork with
    | true => rfl
    | false =>
      rw [RowOwners.empty_at h part] at full
      cases full
  obtain ⟨same, rest, path⟩ := ov_covers_iff.mp cover
  obtain ⟨qr, qp⟩ := q
  obtain ⟨yr, yp⟩ := y
  dsimp only at same path
  subst same
  subst path
  cases rest with
  | nil =>
    rw [List.append_nil] at get
    exact ⟨_, get, work⟩
  | cons i l =>
    cases root : s.root? yr with
    | none => cases qp <;> simp [Store.get?, root] at get
    | some h =>
      cases h with
      | owned v =>
        cases qp with
        | nil =>
          refine ⟨.owned v, root, ?_⟩
          simp only [Store.get?, root, List.nil_append] at get
          obtain ⟨w, part, eq⟩ := Option.map_eq_some_iff.mp get
          cases eq
          exact above part work
        | cons j m =>
          simp only [Store.get?, root, List.cons_append] at get
          obtain ⟨w, part, eq⟩ := Option.map_eq_some_iff.mp get
          cases eq
          rw [← List.cons_append, ov_at?_append] at part
          obtain ⟨u, found, part⟩ := Option.bind_eq_some_iff.mp part
          exact ⟨.owned u, by simp [Store.get?, root, found], above part work⟩
      | _ => cases qp <;> simp [Store.get?, root] at get

/-- A reference that selects nothing strictly inside a typed place selects
places a write there keeps. -/
theorem clear_targets {b : Body Ty} {act : ActId} {val : Valuation} {h : Holder Ty} {w : RowSelection Ty}
    (ranges : rangesWellFormed s = true) (known : w.Known tc val act s rt b h)
    (address : RowEdit.addressTy tc s rt q = some ty) (clear : w.held.selectsInside q = false) :
    (∀ x ∈ w.targets, Protected q x) ∧ (∀ o ∈ w.held.base, Protected q (o.below [Layout.slots])) ∧
      ∀ o ∈ w.held.base, q.covers o = false := by
  obtain ⟨root, targets, _, _, qualified, _⟩ := known
  obtain ⟨_, base⟩ := RowEditAccess.targets_typed targets qualified
  cases held : w.held with
  | owned o => rw [held] at targets; cases targets
  | ref x =>
    rw [held] at targets clear
    refine ⟨fun y hy => ?_, fun o ho => (by cases ho), fun o ho => (by cases ho)⟩
    rw [← Option.some.inj targets] at hy
    obtain rfl := List.mem_singleton.mp hy
    refine protect fun cover => ?_
    simp only [Held.selectsInside, cover, Bool.true_and, bne_eq_false_iff_eq] at clear
    rw [clear]
    exact Nat.le_refl _
  | range o es =>
    rw [held] at targets clear root
    have off : q.covers o = false := clear
    obtain ⟨T, storage⟩ := base o (by rw [held]; rfl)
    refine ⟨fun y hy => ?_, fun o' ho => ?_, fun o' ho => ?_⟩
    · rw [← Option.some.inj targets] at hy
      obtain ⟨k, rfl⟩ := (ov_root_range ranges root).1 y hy
      refine protect fun cover => ?_
      rcases EntryOccupancy.cover_two cover with above | slots | here
      · rw [off] at above; cases above
      · rw [slots] at address
        exact (slots_untyped storage address).elim
      · rw [here]; exact Nat.le_refl _
    · obtain rfl : o = o' := Option.some.inj ho
      refine protect fun cover => ?_
      rcases cover_one cover with above | here
      · rw [off] at above; cases above
      · rw [here]; exact Nat.le_refl _
    · obtain rfl : o = o' := Option.some.inj ho
      exact off

/-- A place a control writes later, in a binding of a frame that agrees, holds
no release work. -/
theorem hole_owned {val : Valuation} {b : Body Ty} {a : AState Ty} {L : List Place}
    {act : ActId} {releasing : List Place} {x : String} {w : Held}
    (agree : frameAgrees tc val s tr rt b act L releasing a = true) (hole : q ∈ L) (root : q.root = .binding act x)
    (value : s.get? q = some w) : w.releaseWork = false := by
  unfold frameAgrees at agree
  simp only [Bool.and_eq_true] at agree
  have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp agree.1.1.2).2 q hole
  simpa [root, value] using was

/-- What the agreement of activation `act` of body `b` with its state `a` rests on
in the store `s`: what is live is an
own-mode binding of its declared type, a reference is held under a name that
may hold one, and each valid reference selects what a location the
state gives it selects. -/
structure Facts (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (b : Body Ty)
    (act : ActId) (a : AState Ty) : Prop where
  own : ∀ x ∈ a.live, ∃ u, b.decl? x = some (u, .own)
  machine : ∀ x, machineName x = true → x ∉ a.live
  declared : ∀ x u, b.decl? x = some (u, .own) → rt (.binding act x) = some u
  resolved : ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l
  named : ∀ x p ks, s.root? (.binding act x) = some (.ref p ks) → ReferenceNames.ReadUnder b x
  binders : ∀ n ∈ b.atomicBinders, ReferenceNames.ReadUnder b n
  stands : ∀ z ∈ a.holders, z.invalid = none → Stands tc val s rt b act z

/-- What a frame asks of a place a value is written to: it is in none of the
frame's bindings that is not live and no proper ancestor of an entry target
the row reaches or of what a valid reference selects, and covers no key set such
a reference depends on. -/
structure Site (s : Store) (b : Body Ty) (act : ActId) (a : AState Ty) (q : Place) : Prop where
  dead : ∀ x, x ∉ a.live → q.root ≠ .binding act x
  entries : ∀ x, b.inRow x = true → ∀ w, s.root? (.binding act (entryName x)) = some w →
    ∀ z ∈ w.targets.getD [], Protected q z
  clear : ∀ z ∈ a.holders, z.invalid = none → ∀ w, s.root? (.binding act z.name) = some w →
    w.selectsInside q = false
  keys : ∀ z ∈ a.holders, z.invalid = none → ∀ w, s.root? (.binding act z.name) = some w →
    ∀ o ∈ w.selectors, q.covers o = false

section Facts
variable {val : Valuation} {b : Body Ty} {act : ActId} {a : AState Ty}

theorem Facts.ref_dead (facts : Facts tc val s rt b act a) {x : String} (ref : ReferenceNames.ReadUnder b x) :
    x ∉ a.live := by
  rcases ref with ⟨u, decl⟩ | ⟨y, rfl⟩
  · intro live
    obtain ⟨v, own⟩ := facts.own _ live
    rw [decl] at own
    cases own
  · exact facts.machine _ (Creation.entry_machine y)

/-- A valid reference is held by a binding that is not live. -/
theorem Facts.holder_dead (facts : Facts tc val s rt b act a) {z : Holder Ty} (mem : z ∈ a.holders)
    (valid : z.invalid = none) : z.name ∉ a.live := by
  obtain ⟨_, _, u, _, _, decl, _⟩ := (facts.stands z mem valid).holds
  exact facts.ref_dead (.inl ⟨u, decl⟩)

end Facts

/-- What a place a frame saves for its own return, or a later step writes, asks
of a write: the write is no proper ancestor of it, and leaves no release work in
it. -/
def Settled (q : Place) (t : Store) (p : Place) : Prop :=
  Protected q p ∧ (q.overlaps p = false ∨ ∀ w, t.get? p = some w → w.releaseWork = false)

theorem protected_apart {p : Place} (away : q.overlaps p = false) : Protected q p := by
  intro r cover _ hit
  unfold Place.overlaps at away
  rw [ov_covers_trans hit cover] at away
  cases away

/-- What a frame knows of the place `p` it saves for a return, or of one a later
step writes, where a value of type `ty` is written at `q`: the two lie apart, or
are one place of a primitive type. -/
def Aside (tc : TypeCells Ty) (ty : Ty) (q p : Place) : Prop :=
  q.overlaps p = false ∨ p = q ∧ tc.primitive ty = true

namespace Write
variable (h : Write tc rt s t tr tr' q ty v)
include h

theorem typed : typedAt tc s rt ty q = true := (Bool.and_eq_true_iff.mp h.position).1

theorem unfrozen : q.root.isFrozen = false := pending_unfrozen h.position

theorem address : RowEdit.addressTy tc s rt q = some ty :=
  CallFill.address_of_typed h.fixed (RowEdit.typedAt_some h.fixed h.unfrozen h.typed) h.typed

theorem value : t.get? q = some (.owned v) := StateProof.get?_put_self h.put

theorem settled {p : Place} (aside : Aside tc ty q p) : Settled q t p := by
  rcases aside with away | ⟨rfl, prim⟩
  · exact ⟨protected_apart away, .inl away⟩
  · refine ⟨protect fun _ => Nat.le_refl _, .inr fun w hw => ?_⟩
    rw [h.value] at hw
    obtain rfl := Option.some.inj hw
    exact RowOwners.primitive_quiet h.law prim h.fit

theorem chain : Chain (around q) tc rt s t :=
  .step .refl {
    edit := .inr ⟨_, h.put⟩
    wf := h.ranges
    fixed := h.fixed
    protect := fun _ kept => kept
    clear := fun _ apart => apart
    under := fun _ _ _ => ⟨q, List.mem_singleton_self _, ov_covers_refl q, ty, h.typed⟩
    form := .inr (.inl ⟨ty, h.address⟩)
    closed := h.closed
    unfrozen := h.unfrozen }

theorem root_kept {r : Root} (ne : q.root ≠ r) : t.root? r = s.root? r := h.chain.root (still_around ne)

theorem ranges_kept : rangesWellFormed t = true := by
  obtain ⟨w, rfl⟩ := resultRoot h.put
  apply List.all_eq_true.mpr
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  · exact List.all_eq_true.mp h.ranges z (List.mem_filter.mp hz).1

/-- A kept place keeps the shape of its value, and the write closes its hole. -/
theorem fits {u : Ty} {L : List Place} (kept : Protected q z) (typed : typedAt tc s rt u z = true)
    (old : holdsFitExcept tc s u z (q :: L) = true) : holdsFitExcept tc t u z L = true := by
  refine CallFill.fill (.inr ⟨_, h.put⟩) h.fixed h.position h.value h.fit typed (fun cover _ => ?_)
    (fun cover => same_of_protected cover kept) old
  have root := (ov_covers_iff.mp cover).1
  have plain : ∀ c, z.root ≠ .constant c := fun c eq => h.fixed c (root.trans eq)
  exact CallFill.address_of_typed plain
    (RowEdit.typedAt_some plain (by rw [← root]; exact h.unfrozen) typed) typed

/-- A kept descriptor word keeps its value: the write is at a part of a type. -/
theorem word_fits {u : Ty} {L : List Place} (kept : Protected q z) (word : wordTyped tc s rt u z = true)
    (old : holdsFitExcept tc s u z (q :: L) = true) : holdsFitExcept tc t u z L = true := by
  cases ended : (exemptUnder z L).contains [] with
  | true => exact holdsFit_of_exempt ended
  | false =>
  have off : q.covers z = false := by
    refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain rfl := same_of_protected cover kept
    have none := RowEdit.wordPos_untyped (RowHeldFit.wordPos_of_typed h.fixed word)
    rw [h.address] at none
    cases none
  have open' : (exemptUnder z (q :: L)).contains [] = false := by
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨l, mem, cover⟩ := RowHeldFit.covers_of_exempt bad
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [off] at cover
      cases cover
    · rw [RowKept.exempt mem cover] at ended
      cases ended
  obtain rfl := wordTyped_ty word
  obtain ⟨w, value, leaf⟩ := RowHeldFit.word_head_same h.law old open'
  have head := RowKept.Edit.head (.inr ⟨_, h.put⟩) (q := z) (by rw [off]; simp)
  rw [value] at head
  have value' := leaf _ head
  have moved := RowHeldFit.word_fit_any h.law L old open'
  unfold holdsFitExcept at moved ⊢
  rw [value] at moved
  rw [value']
  exact moved

/-- A reference stays valid where the write is above none of what it selects
and covers no key set it depends on. -/
theorem valid {r : Root} {w : Held} {ts : List Place} (held : s.root? r = some w) (targets : w.targets = some ts)
    (kept : ∀ x ∈ ts, Protected q x) (base : ∀ o ∈ w.base, q.covers o = false)
    (keys : ∀ o ∈ w.selectors, q.covers o = false) (old : refValid tr r = true) :
    refValid tr' r = true := by
  obtain ⟨i, last⟩ := h.recorded r w ts held targets
  obtain ⟨x, a, rfl⟩ := h.trace
  refine Creation.valid_push last old _ (by simp [Creation.last_push, Creation.written]) ?_
  intro ev he
  change some (.write q : InvEv Place Root) = some ev at he
  cases he
  refine ⟨List.any_eq_false.mpr fun y hy hit => ?_, ?_, rfl⟩
  · simp only [invalidates, machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at hit
    exact kept y hy q (ov_covers_iff.mpr ⟨hit.1.1.symm, hit.2⟩) hit.1.2 (ov_covers_refl q)
  · change w.support.places.any (rangePathEnds (.write q)) = false
    refine List.any_eq_false.mpr fun o ho hit => ?_
    have no : q.covers o = false := by
      rcases List.mem_append.mp ho with range | key
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp range
        exact base b (Option.mem_toList.mp hb)
      · exact keys o key
    have off : rangePathEnds (.write q : InvEv Place Root) o = false := by
      simpa [rangePathEnds, invalidates, rangePathRel] using no
    rw [off] at hit
    cases hit

variable {val : Valuation} {b : Body Ty} {act : ActId} {a : AState Ty}

omit [DecidableEq Ty] h in
/-- The write keeps each key set and handle a valid reference of the frame depends on. -/
theorem keys_kept (site : Site s b act a q) {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none)
    {w : Held} (root : s.root? (.binding act z.name) = some w) :
    ∀ o ∈ w.selectors, Protected q (o.below [Layout.slots]) := fun o ho => protect fun cover => by
  rcases cover_one cover with above | here
  · rw [site.keys z mem valid w root o ho] at above
    cases above
  · rw [here]
    exact Nat.le_refl _

/-- A valid reference of the frame stands after the write where it did. -/
theorem stands (facts : Facts tc val s rt b act a) (site : Site s b act a q) {z : Holder Ty} (mem : z ∈ a.holders)
    (valid : z.invalid = none) : Stands tc val t rt b act z := by
  rcases facts.stands z mem valid with ⟨w, known⟩ | ⟨G, v, root, inside, ref, frozen⟩
  · obtain ⟨kept, base, _⟩ := clear_targets h.ranges known h.address (site.clear z mem valid _ known.1)
    exact .inl ⟨w, WaitingKept.known_after h.law h.chain (fun x ref => still_around (site.dead x (facts.ref_dead ref)))
      facts.named (facts.resolved z mem) known kept base⟩
  · exact .inr ⟨G, v, (h.root_kept (site.dead _ (facts.holder_dead mem valid))).trans root, inside, ref,
      frozen_after h.law h.chain h.ranges (fun x may => still_around (site.dead x (facts.ref_dead may))) facts.binders
        (facts.resolved z mem) (keys_kept site mem valid root) frozen⟩

/-- The write is no proper ancestor of what such a reference selects, and covers no base of one. -/
theorem targets_kept (facts : Facts tc val s rt b act a) (site : Site s b act a q) {z : Holder Ty}
    (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held} {ts : List Place}
    (root : s.root? (.binding act z.name) = some v) (targets : v.targets = some ts) :
    (∀ x ∈ ts, Protected q x) ∧ ∀ o ∈ v.base, q.covers o = false := by
  rcases facts.stands z mem valid with ⟨w, known⟩ | ⟨G, v', root', inside, _⟩
  · obtain rfl := Option.some.inj (known.1.symm.trans root)
    obtain rfl := Option.some.inj (known.2.1.symm.trans targets)
    obtain ⟨kept, _, base⟩ := clear_targets h.ranges known h.address (site.clear z mem valid _ known.1)
    exact ⟨kept, base⟩
  · obtain rfl := Option.some.inj (root'.symm.trans root)
    obtain ⟨places, bases⟩ := frozen_places h.ranges root inside
    have ne {x : Root} (frozen : x.isFrozen = true) : q.root ≠ x := fun eq => by
      rw [← eq, h.unfrozen] at frozen
      cases frozen
    refine ⟨fun x hx => protect fun cover => ?_, fun o ho => Bool.eq_false_iff.mpr fun cover => ?_⟩
    · exact absurd (ov_covers_iff.mp cover).1.symm (ne (places x (by rw [targets]; exact hx)))
    · exact absurd (ov_covers_iff.mp cover).1.symm (ne (bases o ho))

/-- What a frame keeps across the write, where it bears it (`Site`). -/
theorem carries (facts : Facts tc val s rt b act a) (site : Site s b act a q) {L₀ L : List Place}
    (sub : ∀ p ∈ L₀, p ∈ q :: L)
    (quiet : ∀ p ∈ L, ∀ x, p.root = .binding act x → ∀ w, t.get? p = some w → w.releaseWork = false) :
    WaitingKept.Carries (around q) tc val rt rt s t tr tr' b act a L₀ L where
  law := h.law
  chain := h.chain
  nd := h.nd
  ranges := h.ranges_kept
  own := facts.own
  machine := facts.machine
  declared := facts.declared
  still x out := still_around (site.dead x out)
  live x _ := fun _ _ lt => absurd lt (Nat.not_lt_zero _)
  entries := site.entries
  entryTypes _ _ _ _ _ _ _ _ := rfl
  resolved := facts.resolved
  named := facts.named
  holders z mem valid := by
    obtain ⟨v, ts, u, now, targets, decl, l, hl, holds⟩ := (h.stands facts site mem valid).holds
    have root := (h.root_kept (site.dead _ (facts.holder_dead mem valid))).symm.trans now
    exact ⟨v, ts, u, root, targets, decl, fun x hx => ⟨(h.targets_kept facts site mem valid root targets).1 x hx, rfl⟩,
      l, hl, holds⟩
  keys z mem valid w root := keys_kept site mem valid root
  valid z mem valid ref := by
    obtain ⟨v, ts, _, root, targets, _⟩ := (facts.stands z mem valid).holds
    obtain ⟨kept, base⟩ := h.targets_kept facts site mem valid root targets
    exact h.valid root targets kept base (site.keys z mem valid _ root) ref
  fit _ _ kept typed old := h.fits kept typed (holdsFit_mono sub old)
  word _ _ kept word old := h.word_fits kept word (holdsFit_mono sub old)
  quiet := quiet

/-- What the frame's agreement rests on, it rests on after the write. -/
theorem facts (facts : Facts tc val s rt b act a) (site : Site s b act a q) : Facts tc val t rt b act a where
  own := facts.own
  machine := facts.machine
  declared := facts.declared
  resolved := facts.resolved
  named x p ks held := by
    by_cases same : q.root = .binding act x
    · obtain ⟨w, rfl⟩ := resultRoot h.put
      rw [same, Store.root?_setRoot_self] at held
      cases held
    · rw [h.root_kept same] at held
      exact facts.named x p ks held
  binders := facts.binders
  stands _ mem valid := h.stands facts site mem valid

/-- A place the frame bears a write at, it bears one at after a write at another. -/
theorem site (facts : Facts tc val s rt b act a) (site : Site s b act a q) {q' : Place}
    (other : Site s b act a q') : Site t b act a q' where
  dead := other.dead
  entries x row w root := other.entries x row w
    ((h.root_kept (site.dead _ (facts.machine _ (Creation.entry_machine x)))).symm.trans root)
  clear z mem valid w root := other.clear z mem valid w
    ((h.root_kept (site.dead _ (facts.holder_dead mem valid))).symm.trans root)
  keys z mem valid w root := other.keys z mem valid w
    ((h.root_kept (site.dead _ (facts.holder_dead mem valid))).symm.trans root)

/-- The frame agrees after the write, but at the places written later: before
it, it agreed but at those and perhaps at the place written. -/
theorem frame (facts : Facts tc val s rt b act a) (site : Site s b act a q) {L₀ L : List Place}
    (sub : ∀ p ∈ L₀, p ∈ q :: L) (sup : ∀ p ∈ L, p ∈ L₀) (settled : ∀ p ∈ L, Settled q t p)
    (old : frameAgrees tc val s tr rt b act L₀ [] a = true) : frameAgrees tc val t tr' rt b act L [] a = true := by
  refine (h.carries facts site sub fun p hp x root w value => ?_).agrees old
  rcases (settled p hp).2 with away | quiet
  · rw [h.chain.value away] at value
    exact hole_owned old (sup p hp) root value
  · exact quiet w value

end Write
end Edit

/-! ## The frames that wait in a stack -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {y y' : Machine P}
  {gs full : List (Frame P)} {q : Place} {ty : Ty} {v : Owned}

/-- Frame `g`, below the frame `above`, bears a write at `q` that leaves the
store `t`: its own agreement does, and each place `above` saves for its return
is settled, of a root whose type the frames from `g` down declare as `gs` do. -/
def Bears (R : SeqRun C P Ty) (y : Machine P) (gs : List (Frame P)) (q : Place) (t : Store) (above g : Frame P)
    (rest : List (Frame P)) : Prop :=
  ∃ fn r b a, R.nodeOf g.point = some (fn, r) ∧ R.prog[fn]? = some b ∧ R.stateAt fn r = some a ∧
    Facts R.tc (R.val y g) y.store (R.rootTy gs y.store) b g.act a ∧ Site y.store b g.act a q ∧
    ∀ p ∈ above.dests, ∀ u, typedAt R.tc y.store (R.rootTy (g :: rest) y.store) u p = true →
      Settled q t p ∧ R.rootTy gs y.store p.root = R.rootTy (g :: rest) y.store p.root

omit [Code C P] in
/-- Every frame below keeps the places the frames above it save clear of what
its valid references select. -/
theorem pending_clear {N : Machine P} {frames : List (Frame P)} {d : Place} :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), d ∈ holes ++ above.dests →
      R.SuspendedAgree N frames holes above rest → ∀ g ∈ rest, ∃ fn j b a,
        R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
          ∀ z ∈ a.holders, z.invalid = none → ∀ x, N.store.root? (.binding g.act z.name) = some x →
            x.selectsInside d = false
  | [], _, _, _, _ => fun g hg => by cases hg
  | h :: rest, holes, above, mem, agree => by
    simp only [SeqRun.SuspendedAgree] at agree
    obtain ⟨_, _, ⟨⟨fn, j, b, a, point, body, state, clear⟩, _⟩, below⟩ := agree
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨fn, j, b, a, point, body, state, fun z hz valid x root => ?_⟩
      have is := List.all_eq_true.mp (clear z hz valid x root) d mem
      simpa using is
    · exact pending_clear rest _ h (List.mem_append_left _ mem) below g hg

omit [Code C P] [DecidableEq Ty] in
/-- A frame with another above it in a stack is not its first. -/
theorem mem_below {above top g : Frame P} {rest below : List (Frame P)}
    (suf : (above :: g :: rest) <:+ (top :: below)) : g ∈ below := by
  rcases List.suffix_cons_iff.mp suf with eq | suf
  · rw [← (List.cons.inj eq).2]
    exact List.mem_cons_self
  · exact suf.subset (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The frames that wait agree after a write each of them bears. -/
theorem below_write (w : Write R.tc (R.rootTy gs y.store) y.store y'.store y.trace y'.trace q ty v)
    (vals : R.val y' = R.val y) (types : R.rootTy gs y'.store = R.rootTy gs y.store)
    (low : ∀ above g rest, (above :: g :: rest) <:+ full → R.rootTy (g :: rest) y'.store = R.rootTy (g :: rest) y.store)
    (bears : ∀ above g rest, (above :: g :: rest) <:+ full → Bears R y gs q y'.store above g rest) :
    ∀ (rest : List (Frame P)) (holes₀ holes : List Place) (above : Frame P), (above :: rest) <:+ full →
      (∀ p ∈ holes₀, p ∈ q :: holes) → (∀ p ∈ holes, p ∈ holes₀) →
      SameMachine y.store y'.store above.act → (∀ p ∈ holes, Settled q y'.store p) →
      R.SuspendedAgree y gs holes₀ above rest → R.SuspendedAgree y' gs holes above rest
  | [], _, _, _, _, _, _, _, _, _ => by simp [SeqRun.SuspendedAgree]
  | g :: rest, holes₀, holes, above, suffix, sub, sup, same, settled, old => by
    obtain ⟨fn, r, b, a, point, body, state, facts, site, saved⟩ := bears above g rest suffix
    have suf : (g :: rest) <:+ full := (List.suffix_cons above _).trans suffix
    simp only [SeqRun.SuspendedAgree] at old ⊢
    obtain ⟨⟨fn₁, r₁, b₁, a₁, point₁, body₁, state₁, held⟩, waiting,
      pending, older⟩ := old
    have some_ := pending.ready
    obtain ⟨⟨fn₂, r₂, b₂, a₂, point₂, body₂, state₂, inner⟩, ready, distinct⟩ := pending
    rw [point] at point₁ point₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point₂)
    rw [body] at body₁ body₂
    obtain rfl := Option.some.inj body₁
    obtain rfl := Option.some.inj body₂
    rw [state] at state₁ state₂
    obtain rfl := Option.some.inj state₁
    obtain rfl := Option.some.inj state₂
    have kept : ∀ x, x ∉ a.live → y'.store.root? (.binding g.act x) = y.store.root? (.binding g.act x) :=
      fun x out => w.root_kept (site.dead x out)
    have same' : SameMachine y.store y'.store g.act := fun n special => kept n (facts.machine n special)
    have sub' : ∀ p ∈ holes₀ ++ above.dests, p ∈ q :: (holes ++ above.dests) := by
      intro p hp
      rcases List.mem_append.mp hp with hole | dest
      · rcases List.mem_cons.mp (sub p hole) with rfl | hole
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hole)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ dest)
    have sup' : ∀ p ∈ holes ++ above.dests, p ∈ holes₀ ++ above.dests := by
      intro p hp
      rcases List.mem_append.mp hp with hole | dest
      · exact List.mem_append_left _ (sup p hole)
      · exact List.mem_append_right _ dest
    have settled' : ∀ p ∈ holes ++ above.dests, Settled q y'.store p := by
      intro p hp
      rcases List.mem_append.mp hp with hole | dest
      · exact settled p hole
      · obtain ⟨_, _, _, u, _, _, _, position⟩ := some_ p dest
        exact (saved p dest u (Bool.and_eq_true_iff.mp position).1).1
    refine ⟨⟨fn, r, b, a, point, body, state, ?_⟩, ?_, ⟨⟨fn, r, b, a, point, body, state, ?_⟩, ?_, distinct⟩, ?_⟩
    · rw [types, vals]
      exact w.frame facts site sub' sup' settled' held
    · obtain ⟨fn₃, r₃, fa, ja, point₃, pointA, waits⟩ := waiting
      rw [point] at point₃
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point₃)
      refine ⟨fn, r, fa, ja, point, pointA, ?_⟩
      cases bodyA : R.prog[fa]? with
      | none => simp [waitsHeld, body, bodyA] at waits
      | some ba =>
        refine waits_same body bodyA (Realized.ins_of_stateAt body state) same'
          (fun z mem valid => kept z.name (facts.holder_dead mem valid)) ?_ ?_ waits
        · rw [writes_same (b := ba) same]
          exact fun x hx => ⟨x, hx, ov_covers_refl x⟩
        · rw [writes_same (b := ba.structuralRow R.tc) same]
          exact fun x hx => ⟨x, hx, ov_covers_refl x⟩
    · intro z mem valid x root
      rw [kept z.name (facts.holder_dead mem valid)] at root
      have all := List.all_eq_true.mp (inner z mem valid x root)
      exact List.all_eq_true.mpr fun p hp => all p (sup' p hp)
    · intro i p hp
      obtain ⟨fa, ja, ba, u, pointA, bodyA, result, position⟩ := ready i p hp
      refine ⟨fa, ja, ba, u, pointA, bodyA, result, ?_⟩
      rw [low above g rest suffix]
      obtain ⟨typed, both⟩ := Bool.and_eq_true_iff.mp position
      obtain ⟨filled, both⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨last, nf⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨⟨safe, _⟩, eq⟩ := saved p (List.mem_of_getElem? hp) u typed
      refine Bool.and_eq_true_iff.mpr ⟨w.chain.typed safe typed,
        Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨(w.chain.last safe).trans last, nf⟩⟩⟩
      rw [← filled_root eq, w.chain.filled safe, filled_root eq]
      exact filled
    · exact below_write w vals types low bears rest (holes₀ ++ above.dests) (holes ++ above.dests) g suf sub' sup'
        same' settled' older

end UpdateReturn
end Kernel
