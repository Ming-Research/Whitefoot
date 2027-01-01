module

public import Whitefoot.DescribeProof.Expressions.UpdateKept
public import Whitefoot.OwnProofs.LaterAccesses
public import Whitefoot.OwnProofs.ReferenceReads

/-!
# A reference that a row reads is valid in the trace (part L8, #2033)

An act that reads a root whose place holds a reference asks that the root's
binding is valid (`holderValid`), and an act through a reference value that a
valid binding holds it. This file proves that where a row reads the binding of
a reference, the trace has the binding valid (`read_valid`), so an arrival with
the row's validity has it too (`ValidWith`).

A read that finds a reference in a binding is one that the resolution of a
written place makes (`reference_named`). The place goes through the variable,
by its own path or by a map's key, or a captured subscript is read from it.
The judgment holds each variable of the first kind valid where the event
evaluates the place, and the trace does too: after reads alone (`bare_valid`),
after operands (`operand_valid`, `assign_valid`) and after an update's target
(`update_valid`). A captured subscript is read from no reference variable
(`programPlacesNamed`), so a read of its binding finds an owned value
(`Inside.subscripts_owned`). A row that takes a binding finds an owned value
there too: the same lemmas say it, since a place's own access is of either kind.
-/

@[expose] public section


namespace Kernel
namespace PlaceReads

/-- No captured value of `p`, other than a map's key, is read from a reference
variable. -/
def SubscriptsOwned {Ty : Type} (c : Ctx Ty) (p : RPlace Ty) : Prop :=
  ∀ x, SubscriptOf c p x → c.body.isRef x = false

end PlaceReads

namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
  {left right : List (SAccess Ty)} {sa : SAccess Ty} {acc : Access} {value : Option Held} {x : String} {h : Held}

/-- What is shown of a read of the binding `x`, which holds `h`: `h` is no
reference, or the binding is valid in the trace. -/
abbrev HoldsValid (d : RowPart C P Ty) (x : String) (h : Held) : Prop :=
  h.targets = none ∨ refValid (logged d d.events) (.binding d.f.act x) = true

/-- The row attempts to read or to take the binding `x`, which holds `h`. -/
structure ReadsBinding (d : RowPart C P Ty) (acc : Access) (x : String) (h : Held) : Prop where
  kind : acc.kind ≠ .write
  at_ : acc.place = Place.binding d.f.act x
  holds : d.store.get? (Place.binding d.f.act x) = some h

/-! ## Which bindings a read finds a reference in -/

/-- A program's form gives an event's subscripts no reference variable. -/
theorem Inside.subscripts_owned (I : Inside d pre post e) : ∀ p ∈ e.places, SubscriptsOwned d.context p := by
  rintro p hp x ⟨s, hs, plain, i, hi, y, found⟩
  have names := RowOwners.evs_check _ I.named d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split
  have offset : i ∈ s.offsets := by
    cases s <;> first | exact hi | exact absurd rfl (plain _).1 | exact absurd rfl (plain _).2
  have mem : i ∈ e.offsets := List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨p, List.mem_append_left _ hp, List.mem_flatMap.mpr ⟨s, hs, offset⟩⟩)
  have found : d.b.syms.find? (·.1 == i) = some (y, x) := found
  have ref := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp names).1).2 i mem
  rw [found, Option.all_some, Bool.not_eq_true'] at ref
  exact ref

section Places
variable {I : Inside d pre post e} {b : AState Ty} {gone taken : List String} {K : List Place} {p : RPlace Ty}
  (U : Usable I b gone taken K p)
include U

/-- A place whose own access is made holds an owned value. -/
theorem Usable.reads_owned {kind : AccessKind} {mark : Bool} (R : ReadsBinding d acc x h)
    (inside : (⟨kind, resolve (d.after pre) p, mark, some p, none⟩ : SAccess Ty) ∈ accs d pre e)
    (T : Tries d acc value ⟨kind, resolve (d.after pre) p, mark, some p, none⟩)
    (beside : ∀ g ∈ K, g.covers acc.place = false) : h.targets = none := by
  obtain ⟨_, ⟨w, get⟩, _⟩ := U.itself (I.under inside) T.matched T.held beside
  rw [R.at_, R.holds] at get
  obtain rfl := Option.some.inj get
  rfl

/-- A binding that a captured value of the place is read from holds an owned
value, or is a reference variable that the analysis holds valid before the
event. -/
theorem Usable.captured_holds (R : ReadsBinding d acc x h) (cap : Captured d.context p x) :
    h.targets = none ∨ FirstEvent.Valid (d.after pre).holders x := by
  obtain ⟨readable, no, apart⟩ := U.captured x cap
  unfold AState.readable at readable
  rcases Bool.or_eq_true_iff.mp readable with alive | valid
  · have alive := List.contains_iff_mem.mp alive
    obtain ⟨t, decl⟩ := own_decl (I.inv.own _ alive)
    have active : d.f.act ∈ I.s₁.acts := (I.B.ready I.inside).active
    have sound := U.carries.sound (Place.binding d.f.act x) (fun y mem eq => no ((Root.binding.inj eq).2 ▸ mem))
      (root_good rfl fun u ty => ⟨binding_there active _,
        live_fit I.B.live alive (CutRow.own_of_type (d := d) (u := I.s₁) ty)⟩)
      ⟨t, type_of_decl d d.store decl⟩ apart
    have typed : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (Place.binding d.f.act x) =
        some t := by
      simpa [RowEdit.addressTy, RowEdit.route, Place.binding] using type_of_decl d d.store decl
    have uncovered : (exemptUnder (Place.binding d.f.act x) K).contains [] = false := by
      refine Bool.eq_false_iff.mpr fun covered => ?_
      obtain ⟨g, hg, covers⟩ := RowHeldFit.covers_of_exempt covered
      rw [apart g hg] at covers
      cases covers
    obtain ⟨w, get, _⟩ := holdsFit_get (sound.2.part t typed).2 uncovered
    rw [R.holds] at get
    obtain rfl := Option.some.inj get
    exact .inl rfl
  · obtain ⟨g, found, ok⟩ := any_witness valid
    exact .inr ⟨g, found, Option.isNone_iff_eq_none.mp ok⟩

/-- A read of the resolution of the place finds an owned value, or a reference
that the analysis holds valid before the event and that the place goes through
or a subscript of it is read from. -/
theorem Usable.direct_named (R : ReadsBinding d acc x h) (T : Tries d acc value sa)
    (inside : sa ∈ accs d pre e) (beside : ∀ g ∈ K, g.covers acc.place = false)
    (mem : sa ∈ directAccesses d.widths d.context (d.after pre) p) :
    h.targets = none ∨ FirstEvent.Valid (d.after pre).holders x ∧
      (Through d.context p x ∨ SubscriptOf d.context p x) := by
  cases targets : h.targets with
  | none => exact .inl rfl
  | some ts =>
    refine .inr ?_
    have named := reference_named (c := d.context) R.at_ (by rw [R.holds]; simp) (fun v get => by
      rw [R.holds] at get
      obtain rfl := Option.some.inj get
      simp [Held.targets] at targets) U.named.root U.named.keyed mem T.matched T.held
        (law d) (roots_exist d) U.parts U.named.direct beside
        (fun byte => ground_at I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured beside
          (U.resolution_stands (OffsetReads.direct mem) (I.under inside) T.matched T.held byte))
    refine ⟨?_, named⟩
    rcases named with through | sub
    · exact U.valid x through
    · obtain ⟨s, hs, _, i, hi, y, found⟩ := sub
      refine (U.captured_holds R ⟨s, hs, i, hi, _, found, rfl⟩).resolve_left fun none_ => ?_
      rw [targets] at none_
      cases none_

/-- Classify the actual supplier, including a selector's final value read. -/
theorem Usable.reads_named (R : ReadsBinding d acc x h) (T : Tries d acc value sa)
    (mem : sa ∈ resolveAccesses d.widths d.context (d.after pre) p)
    (inside : sa ∈ accs d pre e) (beside : ∀ g ∈ K, g.covers acc.place = false)
    (inner : ∀ q ∈ p.innerPlaces d.b, Usable I b gone taken K q) :
    h.targets = none ∨ FirstEvent.Valid (d.after pre).holders x ∧
      ∃ q ∈ p :: p.innerPlaces d.b, Through d.context q x ∨ SubscriptOf d.context q x := by
  rcases (OffsetReads.resolution d.widths d.context (d.after pre) p).mem mem with direct | ⟨q, hq, src⟩
  · exact (U.direct_named R T inside beside direct).imp_right fun v => ⟨v.1, p, .head _, v.2⟩
  rcases List.mem_append.mp src with direct | val
  · exact ((inner q hq).direct_named R T inside beside direct).imp_right fun v => ⟨v.1, q, .tail _ hq, v.2⟩
  obtain rfl := valueRead_mem val
  exact .inl ((inner q hq).reads_owned R inside T beside)

/-- No simple offset of either the place or a nested operand names a reference. -/
theorem Usable.reads_through (R : ReadsBinding d acc x h) (T : Tries d acc value sa)
    (mem : sa ∈ resolveAccesses d.widths d.context (d.after pre) p) (owned : SubscriptsOwned d.context p)
    (hp : p ∈ e.places) (inside : sa ∈ accs d pre e) (beside : ∀ g ∈ K, g.covers acc.place = false)
    (inner : ∀ q ∈ p.innerPlaces d.b, Usable I b gone taken K q) :
    h.targets = none ∨ UsesHolder d.context p x := by
  rcases U.reads_named R T mem inside beside inner with none_ | ⟨valid, q, hq, through | sub⟩
  · exact .inl none_
  · exact .inr ⟨q, hq, through⟩
  · have no : d.context.body.isRef x = false := by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact owned x sub
      obtain ⟨s, hs, plain, i, hi, y, found⟩ := sub
      have offset : i ∈ s.offsets := by
        cases s <;> first | exact hi | exact absurd rfl (plain _).1 | exact absurd rfl (plain _).2
      have named := (I.judged.named p hp).inner q hq
      have ref := List.all_eq_true.mp (Bool.and_eq_true_iff.mp named).2 i (List.mem_flatMap.mpr ⟨s, hs, offset⟩)
      rw [found, Option.all_some, Bool.not_eq_true'] at ref
      exact ref
    obtain ⟨g, found, _⟩ := valid
    have ref := I.inv.declared g (List.mem_of_find?_eq_some found)
    have name : g.name = x := by simpa using List.find?_some found
    rw [name, no] at ref
    cases ref

end Places

/-! ## Each kind of event -/

/-- A read that comes after reads alone, or that is an operand's, finds a valid
reference. -/
theorem ReadsBinding.handles (R : ReadsBinding d acc x h) (I : Inside d pre post e)
    (owned : ∀ p ∈ e.places, SubscriptsOwned d.context p) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa) :
    Handles d.widths d.context (d.after pre) e left sa (HoldsValid d x h) where
  writes := by
    rintro ⟨write, _⟩
    exact absurd ((matched_kind T.matched).1.trans write) R.kind
  operands := by
    intro xs rest right' made clean places inside
    obtain ⟨l, y, r, left', p, hx, before, reads, hp, at_⟩ := attempted_operand inside
    obtain ⟨b, U, inner⟩ := operand_usable I made clean places eq count hx before reads hp
    rcases at_ with res | ⟨kind, _, rfl⟩
    · have member := places y (by rw [hx]; simp) p hp
      exact (U.reads_through R T res (owned p member) member (by rw [eq]; simp) (by simp)
        (U.nested inner)).imp_right fun through =>
        operand_valid I clean places eq count hx before reads hp through
    · exact .inl (U.reads_owned R (by rw [eq]; simp) T (by simp))
  resolves := fun _ ready parts named reads mem => by
    have U := bare_usable I eq count reads ready parts named
    exact (U.reads_named R T mem (by rw [eq]; simp) (by simp)
      (U.nested (bare_inner U.operands named))).imp_right fun valid => bare_valid I eq count reads valid.1
  takes := by
    rintro p kind mark _ ready parts named reads rfl
    exact .inl ((bare_usable I eq count reads ready parts named).reads_owned R (by rw [eq]; simp) T (by simp))
  words := by
    rintro kind handle claim _ rfl _
    have word := (matched_word T.matched rfl).2.1
    rw [Access.off_binding (act := d.f.act) (x := x) (congrArg Place.root R.at_)] at word
    cases word

/-- Each reference that the target of an assignment goes through is valid in the
trace after the operands. -/
theorem assign_valid {p : RPlace Ty} {s : Src Ty} (I : Inside d pre post (.assign p s))
    (eq : accs d pre (.assign p s) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {left' : List (SAccess Ty)}
    (before : left = (s.leaves.map Arg.own).flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left')
    (reads : ∀ s ∈ left', s.kind = .read) (through : UsesHolder d.context p x) :
    refValid (logged d d.events) (.binding d.f.act x) = true := by
  obtain ⟨clean, places, after, _⟩ := assign_operands I.judged
  have accepted := d.clean I.split
  have rooted : ∀ y ∈ s.leaves.map Arg.own, Rooted y := by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  obtain ⟨O, owns⟩ := operands_all _ (.start I.inv I.good.liveNodup) rooted clean
  rw [List.nil_append] at O
  obtain ⟨keys, same⟩ := args_keep (c := d.context) (s.leaves.map .own) (d.after pre) []
    (selectors_live d I.inside)
  have valid : FirstEvent.Valid
      (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1.holders x := by
    rw [← after]
    exact through.valid (RowOwners.assign_after accepted).1 (assign_check accepted)
  obtain ⟨g, found, ok⟩ := valid
  have mem := List.mem_of_find?_eq_some found
  obtain rfl : g.name = x := by simpa using List.find?_some found
  refine valid_since I (same g mem ok) ok (apart_from O keys mem ok) (fun i t low high at_ nonread => ?_) ?_
  · have ht := I.since eq count low high at_
    rw [before] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨takes_, plain⟩ := operand_takes ht nonread
      obtain ⟨z, taken, strikes⟩ := operand_strikes ht nonread (owns u hu)
      exact ⟨takes_, plain, z, List.mem_flatMap.mpr ⟨u, hu, taken⟩, strikes⟩
    · exact absurd (reads t ht) nonread
  · rw [I.count₁, count]
    exact Nat.le_add_right _ _

/-- What an assignment does after its operands: the reads of its target's
resolution, then accesses of which only the first may be a read, that of the
old value where the assignment displaces it. -/
theorem assign_shape {p : RPlace Ty} {s : Src Ty} (I : Inside d pre post (.assign p s)) :
    ∃ tail : Nat → List (SAccess Ty), (∀ kw k, evAccesses kw d.context (d.after pre) k (.assign p s) =
        (s.leaves.map Arg.own).flatMap (RowOperands.argAccesses kw d.context (d.after pre)) ++
          (resolveAccesses kw d.context (d.after pre) p ++ tail k)) ∧
      ∀ k l t r, tail k = l ++ t :: r → t.kind ≠ .write →
        l = [] ∧ t = ⟨.read, resolve (d.after pre) p, false, some p, none⟩ ∧
          targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p = .displaces := by
  obtain ⟨_, _, _, same⟩ := assign_operands I.judged
  have lone : ∀ (l : List (SAccess Ty)) t r,
      [(⟨.write, resolve (d.after pre) p, false, some p, none⟩ : SAccess Ty)] = l ++ t :: r → t.kind = .write := by
    intro l t r shape
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at shape
      obtain ⟨rfl, _⟩ := shape
      rfl
    | cons y l => simp at shape
  cases judged : targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p with
  | displaces =>
    refine ⟨fun k => [⟨.read, resolve (d.after pre) p, false, some p, none⟩,
      ⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩,
      ⟨.write, resolve (d.after pre) p, false, some p, none⟩], fun kw k => ?_, fun k l t r shape read => ?_⟩
    · rw [← leaves_accesses]
      simp only [evAccesses, judged, same, resolve_same same, List.append_assoc, List.cons_append, List.nil_append]
    · rcases l with _ | ⟨y, _ | ⟨z, l⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at shape
        exact ⟨rfl, shape.1.symm, rfl⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at shape
        obtain ⟨_, rfl, _⟩ := shape
        exact absurd rfl read
      · simp only [List.cons_append, List.cons.injEq] at shape
        exact absurd (lone l t r shape.2.2) read
  | reinit y =>
    refine ⟨fun _ => [⟨.write, resolve (d.after pre) p, false, some p, none⟩], fun kw k => ?_,
      fun k l t r shape read => absurd (lone l t r shape) read⟩
    rw [← leaves_accesses]
    simp only [evAccesses, judged, same, resolve_same same, List.append_assoc, List.nil_append]
  | rejected y =>
    refine ⟨fun _ => [⟨.write, resolve (d.after pre) p, false, some p, none⟩], fun kw k => ?_,
      fun k l t r shape read => absurd (lone l t r shape) read⟩
    rw [← leaves_accesses]
    simp only [evAccesses, judged, same, resolve_same same, List.append_assoc, List.nil_append]

/-- A read of an assignment finds a valid reference. -/
theorem assign_reads {p : RPlace Ty} {s : Src Ty} (I : Inside d pre post (.assign p s))
    (owned : ∀ q ∈ (Ev.assign p s).places, SubscriptsOwned d.context q)
    (eq : accs d pre (.assign p s) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (R : ReadsBinding d acc x h) : HoldsValid d x h := by
  obtain ⟨clean, places, after, _⟩ := assign_operands I.judged
  obtain ⟨tail, made, first⟩ := assign_shape I
  have accepted := d.clean I.split
  have H := R.handles I owned eq count T
  rcases args_split (s.leaves.map .own) _ made clean places eq H with done | ⟨l, before, rest⟩
  · exact done
  have parts : namesPart p = false := by
    have typed := I.typed.1
    simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
    exact typed.1
  have valid := (RowOwners.assign_after accepted).1
  have usable := fun (judged : targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p = .displaces)
      (reads : ∀ t ∈ l, t.kind = .read) =>
    (after_usable (more := []) I made clean places eq count before
      (fun t ht nonread => absurd (reads t ht) nonread) (by simp) List.mem_cons_self
      (by rw [← after]; exact ⟨valid, fun y hy => RowOwners.displaces_live judged hy⟩)
      (by rw [← after]; exact assign_keys accepted) parts
      (fun sb hsb => List.mem_append_left _ hsb)).1
  have mem : sa ∈ accs d pre (.assign p s) := by rw [eq]; simp
  have kind : sa.kind ≠ .write := fun write => R.kind ((matched_kind T.matched).1.trans write)
  rcases split_append _ _ rest with ⟨r, inside⟩ | ⟨l', rfl, last⟩
  · have res : sa ∈ resolveAccesses d.widths d.context (d.after pre) p := by rw [inside]; simp
    have reads : ∀ t ∈ l, t.kind = .read := fun t ht => resolveAccesses_read (inside ▸ List.mem_append_left _ ht)
    cases judged : targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p with
    | rejected r => exact absurd judged ((RowOwners.assign_after accepted).2.1 r)
    | reinit y =>
      -- a whole binding given a value again has no resolution
      exfalso
      have whole := ExitPlaces.reinit_whole judged
      rcases p with ⟨r, steps⟩
      cases r <;> cases steps <;> simp [RPlace.wholeBinding] at whole
      simp [resolveAccesses, resolveWith, writtenSteps, holderOf] at res
    | displaces =>
      have U := usable judged reads
      rw [List.append_nil] at U
      have check : keyRejection d.context
          (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1 p = none := by
        rw [← after]
        exact assign_check accepted
      have inner := I.judged.inner_after (lead := []) U.operands (by rw [List.nil_append]; exact made oneRead 0)
        List.mem_cons_self check (fun sb hsb => List.mem_append_left _ hsb)
      exact (U.reads_through R T res (owned p List.mem_cons_self) List.mem_cons_self mem (by simp)
        (U.nested inner)).imp_right fun through =>
        assign_valid I eq count before reads through
  · obtain ⟨rfl, rfl, judged⟩ := first _ _ _ _ last kind
    refine .inl ((usable judged fun t ht => ?_).reads_owned R mem T (by simp))
    rw [List.append_nil] at ht
    exact resolveAccesses_read ht

/-- A read of an in-place update finds a valid reference. -/
theorem update_reads {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (I : Inside d pre post (.update p f args ws))
    (owned : ∀ q ∈ (Ev.update p f args ws).places, SubscriptsOwned d.context q)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (R : ReadsBinding d acc x h) : HoldsValid d x h := by
  have ok := RowShares.update_checked (d.clean I.split)
  have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p ::
      args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
    rw [← eq]
    exact (List.append_assoc _ [targetAccess d.context (d.after pre) p] _).symm
  rcases take_split (FirstEvent.access ok) (no_part ok) (I.typed.2 p List.mem_cons_self) (l₀ := [])
    (by split <;> simp) rfl (by simp) whole (R.handles I owned eq count T) with done | ⟨l₁, before₁, rest⟩
  · exact done
  obtain ⟨l, y, r, left', q, hx, before, reads, hq, at_⟩ := argument_split before₁ rest
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  obtain ⟨b, K, U, inner, beside⟩ : ∃ b K, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) K q ∧
      (∀ u ∈ q.innerPlaces d.b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) K u) ∧
      ∀ g ∈ K, g.covers acc.place = false := by
    by_cases take : targetConsumed d.context p = true
    · obtain ⟨b, a, U, inner, _, apart⟩ := taken_left I take eq count hx before reads hq at_ T
      refine ⟨b, [a.place], U, inner, fun g hg => ?_⟩
      rw [List.mem_singleton.mp hg]
      exact (Bool.or_eq_false_iff.mp apart).1
    · obtain ⟨b, U, inner⟩ := read_left I take eq count hx before reads hq
      exact ⟨b, [], U, U.nested inner, by simp⟩
  rcases at_ with res | ⟨kind, _, rfl⟩
  · have member := (update_judged I.judged).1 y (by rw [hx]; simp) q hq
    exact (U.reads_through R T res (owned q member) member mem beside inner).imp_right fun through =>
      update_valid I eq count hx before reads hq through
  · exact .inl (U.reads_owned R mem T beside)

/-- A read of an exchange finds a valid reference. -/
theorem swap_reads {p q : RPlace Ty} (I : Inside d pre post (.swap p q))
    (owned : ∀ z ∈ (Ev.swap p q).places, SubscriptsOwned d.context z)
    (eq : accs d pre (.swap p q) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (R : ReadsBinding d acc x h) : HoldsValid d x h := by
  obtain ⟨⟨readyp, partsp, namedp, _⟩, ⟨readyq, partsq, namedq, _⟩, _⟩ := exchange_ready I
  have H := R.handles I owned eq count T
  have kind : sa.kind ≠ .write := fun write => R.kind ((matched_kind T.matched).1.trans write)
  have whole : resolveAccesses d.widths d.context (d.after pre) p ++
      (resolveAccesses d.widths d.context (d.after pre) q ++
      [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) =
      left ++ sa :: right := (List.append_assoc _ _ _).symm.trans eq
  rcases resolve_split readyp partsp namedp (l₀ := []) rfl (by simp) whole H with done | ⟨l, before, second⟩
  · exact done
  rcases resolve_split readyq partsq namedq before (fun s hs => resolveAccesses_read hs) second H with
    done | ⟨l', rfl, rest⟩
  · exact done
  have quiet : (∀ s ∈ l', s.kind = .read) → ∀ s ∈ left, s.kind = .read := by
    intro all s hs
    rw [before] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    · exact all s hs
  rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l'⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  · exact H.takes p .read false (by simp) readyp partsp namedp (quiet (by simp)) rest.1.symm
  · obtain ⟨rfl, here, _⟩ := rest
    exact H.takes q .read false (by simp) readyq partsq namedq (quiet (by simp)) here.symm
  · obtain ⟨_, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · obtain ⟨_, _, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · simp at rest

/-- A read of an end take finds a valid reference. -/
theorem pop_reads {b : RPlace Ty} {y : String} (I : Inside d pre post (.pop b y))
    (owned : ∀ z ∈ (Ev.pop b y).places, SubscriptsOwned d.context z)
    (eq : accs d pre (.pop b y) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (R : ReadsBinding d acc x h) : HoldsValid d x h := by
  obtain ⟨ready, parts, named, t, ty, _⟩ := pop_ready I.judged
  have kind : sa.kind ≠ .write := fun write => R.kind ((matched_kind T.matched).1.trans write)
  have whole := (pop_shape (c := d.context) (a := d.after pre) (x := y) ty d.widths _).symm.trans eq
  rcases resolve_split ready parts named (l₀ := []) rfl (by simp) whole (R.handles I owned eq count T) with
    done | ⟨l, before, rest⟩
  · exact done
  have quiet : (∀ s ∈ l, s.kind = .read) → ∀ s ∈ left, s.kind = .read := by
    intro all s hs
    rw [before] at hs
    exact (List.mem_append.mp hs).elim (fun hs => resolveAccesses_read hs) (all s)
  have mem : sa ∈ accs d pre (.pop b y) := by rw [eq]; simp
  rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, l⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  · obtain ⟨rfl, _⟩ := rest
    exact (word_not_binding R.at_ T.held rfl).elim
  · obtain ⟨_, rfl, _⟩ := rest
    exact (word_not_binding R.at_ T.held rfl).elim
  · obtain ⟨_, _, rfl, _⟩ := rest
    exact (word_not_binding R.at_ T.held rfl).elim
  · obtain ⟨rfl, rfl, rfl, rfl, _⟩ := rest
    -- the element taken is an owned value
    obtain ⟨_, w, get⟩ := last_itself I (bare_usable I eq count (quiet (by simp)) ready parts named)
      (I.under mem) T.matched T.held
    rw [R.at_, R.holds] at get
    obtain rfl := Option.some.inj get
    exact .inl rfl
  · obtain ⟨_, _, _, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · simp at rest

/-- A read of an event finds a valid reference. -/
theorem event_reads (ordinary : e.preparedName = none) (I : Inside d pre post e) (owned : ∀ p ∈ e.places, SubscriptsOwned d.context p)
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (R : ReadsBinding d acc x h) : HoldsValid d x h := by
  cases e with
  | assign p s => exact assign_reads I owned eq count T R
  | swap p q => exact swap_reads I owned eq count T R
  | pop b y => exact pop_reads I owned eq count T R
  | update p f args ws => exact update_reads I owned eq count T R
  | _ =>
    exact binding_event I.judged ordinary (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) eq (R.handles I owned eq count T)

/-! ## A cut of a row -/

/-- Where a row attempts to read or to take a binding that holds a reference, the
binding is valid in the trace of the records it made so far. -/
theorem read_valid (d : RowPart C P Ty) (ordinary : d.node.Ordinary) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (starts : d.row.attempt d.st.reach = .access acc value) (R : ReadsBinding d acc x h) :
    HoldsValid d x h := by
  obtain ⟨sa, marked, index, matched, held, stores, _⟩ := d.next starts
  have T : Tries d acc value sa := ⟨starts, marked, matched, held, stores⟩
  obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
    nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
  rw [Nat.zero_add] at inside
  have eq : accs d pre e = left ++ sa :: right := inside
  have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length := count
  obtain ⟨I⟩ := inside_at d headers named states (partBoundariesHold C P Ty d named) split (by omega)
  exact event_reads (ordinary e (by rw [split]; simp)) I I.subscripts_owned eq count T R

end EventCut
end Kernel
