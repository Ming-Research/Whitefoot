import Whitefoot.OwnProofs.CallAccess
import Whitefoot.OwnProofs.RowFits
import Whitefoot.OwnProofs.StructuralRow

/-!
# The places a row's control writes later, beside the places it keeps

A call or an update leaves its control a place to write when the callee
returns (`Control.pendingDest`). An update's target lies, outside the
activation, under a `writes` entry (`dest_origin`). It is above no place that
the row keeps and that has a typed address or a storage's slots below it
(`dest_above`), so it ends no reference a waiting frame holds.

Such a target holds a value when the update selects it (`dest_held`), and held
one when the row started, because the row keeps what lies above a kept place.
That value is an aggregate or, at a map's slots, the map's contents
(`slotsPart`): it has its type's shape, and a type with a part under it is not
primitive (`above_parts`). The row leaves the place such a value too. When the
row ends, a target its first argument moved holds nothing, and a copied one a
value of its type (`RowOwners.dest_holds`). If that type is primitive, the
value has no parts. Otherwise the target lies under a structural entry
(`copied_origin`), and those entries replace no proper ancestor of a kept
place.
-/

namespace Kernel
namespace RowEdits

open RowKept StoreEdits RowHeldFit
open RowLastBinding (below_below)

/-! ## The value above a typed address -/

section Above
variable {Ty : Type} {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}

private theorem route_plain {c : Place} {t b : Ty} {i : Nat} {l : Path}
    (h : RowEdit.route tc s c t (i :: l) = some b) : (tc.primitive t || tc.handle t) = false := by
  rw [RowEdit.route] at h
  split at h
  · contradiction
  · rename_i np
    exact Bool.eq_false_iff.mpr np

/-- A prefix of a routed path is routed, or it ends at the slots part of a
storage that is. -/
private theorem route_above : ∀ (p r : Path) (c : Place) (t b : Ty), RowEdit.route tc s c t (p ++ r) = some b →
    (∃ a, RowEdit.route tc s c t p = some a) ∨
      ∃ l a e, p = l ++ [Layout.slots] ∧ RowEdit.route tc s c t l = some a ∧ tc.elem a = some e
  | [], _, _, t, _, _ => .inl ⟨t, by simp [RowEdit.route]⟩
  | i :: rest, r, c, t, b, h => by
    have np := route_plain h
    rw [List.cons_append, RowEdit.route] at h
    simp only [np, Bool.false_eq_true, ↓reduceIte] at h
    cases el : tc.elem t with
    | none =>
      simp only [el] at h
      split at h
      · rename_i v hv
        cases hp : partTy tc t v i with
        | none => simp [hp] at h
        | some ft =>
          simp only [hp, Option.bind_some] at h
          have step : ∀ l, RowEdit.route tc s c t (i :: l) = RowEdit.route tc s (c.below [i]) ft l := by
            intro l
            rw [RowEdit.route]
            simp only [np, Bool.false_eq_true, ↓reduceIte, el, hv, hp, Option.bind_some]
          rcases route_above rest r _ ft b h with ⟨a, ha⟩ | ⟨l, a, e, eq, ha, ea⟩
          · exact .inl ⟨a, by rw [step]; exact ha⟩
          · exact .inr ⟨i :: l, a, e, by rw [eq]; rfl, by rw [step]; exact ha, ea⟩
      · contradiction
    | some e =>
      simp only [el] at h
      cases rest with
      | nil =>
        cases r with
        | nil => simp at h
        | cons j tail =>
          by_cases hi : i = Layout.slots
          · exact .inr ⟨[], t, e, by rw [hi]; rfl, by simp [RowEdit.route], el⟩
          · simp [hi] at h
      | cons j tail =>
        by_cases hi : i = Layout.slots
        · subst hi
          simp only [List.cons_append, beq_self_eq_true, ↓reduceIte] at h
          have step : ∀ l, RowEdit.route tc s c t (Layout.slots :: j :: l) =
              RowEdit.route tc s (c.below [Layout.slots, j]) e l := by
            intro l
            rw [RowEdit.route]
            simp only [np, Bool.false_eq_true, ↓reduceIte, el, beq_self_eq_true]
          rcases route_above tail r _ e b h with ⟨a, ha⟩ | ⟨l, a, e', eq, ha, ea⟩
          · exact .inl ⟨a, by rw [step]; exact ha⟩
          · exact .inr ⟨Layout.slots :: j :: l, a, e', by rw [eq]; rfl, by rw [step]; exact ha, ea⟩
        · simp [hi] at h
termination_by p => p.length

private theorem holds_up {q : Place} (held : s.holds q = true) (n : Nat) :
    s.holds ⟨q.root, q.path.take n⟩ = true := by
  apply holds_of_below (r := q.path.drop n)
  have whole : (⟨q.root, q.path.take n⟩ : Place).below (q.path.drop n) = q := by
    obtain ⟨r, path⟩ := q
    simp [Place.below]
  rw [whole]
  exact held

private theorem fit_agg {q : Place} {t : Ty} (plain : (tc.primitive t || tc.handle t) = false)
    (fit : holdsFitExcept tc s t q [] = true) : ∃ hp tag ps, s.get? q = some (.owned (.agg hp tag ps)) ∧
      ∃ n, fitsF tc (n + 1) t (.agg hp tag ps) (exemptUnder q []) = true := by
  obtain ⟨v, value, fits⟩ := holdsFit_get fit rfl
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp plain
  cases v with
  | agg hp tag ps => exact ⟨hp, tag, ps, value, _, fits⟩
  | _ => simp [fitsF, exemptUnder, np, nh] at fits

/-- A place holds an aggregate or a map's contents where it holds a value, lies under a place
that has its type's shape, and covers a typed address that is below it or has
a type with parts. -/
theorem above_parts (law : LawfulCells tc) {a q w : Place} {U T : Ty} (fit : holdsFitExcept tc s U a [] = true)
    (ta : RowEdit.addressTy tc s rt a = some U) (top : a.covers q = true)
    (tw : RowEdit.addressTy tc s rt w = some T) (above : q.covers w = true)
    (plain : (tc.primitive T || tc.handle T) = false ∨ q.path.length < w.path.length)
    (held : s.holds q = true) : ∃ v, s.get? q = some (.owned v) ∧ slotsPart v = true := by
  obtain ⟨rootQ, p, pathQ⟩ := ov_covers_iff.mp top
  obtain ⟨rootW, r, pathW⟩ := ov_covers_iff.mp above
  obtain rfl : q = a.below p := EntryOccupancy.place_below rootQ pathQ.symm
  obtain rfl : w = (a.below p).below r := EntryOccupancy.place_below rootW pathW.symm
  have route : RowEdit.route tc s a U (p ++ r) = some T := by
    unfold RowEdit.addressTy at ta tw
    cases hR : rt a.root with
    | none => simp [hR] at ta
    | some R =>
      have ta' : RowEdit.route tc s ⟨a.root, []⟩ R a.path = some U := by simpa [hR] using ta
      have tw' : RowEdit.route tc s ⟨a.root, []⟩ R (a.path ++ (p ++ r)) = some T := by
        have : (rt ((a.below p).below r).root).bind (fun R => RowEdit.route tc s
          ⟨((a.below p).below r).root, []⟩ R ((a.below p).below r).path) = some T := tw
        simpa [Place.below, hR] using this
      have := RowEdit.route_cut ta' tw'
      rwa [root_path] at this
  rcases route_above p r a U T route with ⟨A, ra⟩ | ⟨l, A, e, rfl, ra, el⟩
  · have rest := RowEdit.route_cut ra route
    have parts : (tc.primitive A || tc.handle A) = false := by
      cases r with
      | nil =>
        have eq : A = T := by simpa [RowEdit.route] using rest
        rw [eq]
        exact plain.resolve_right (by simp [Place.below])
      | cons i t => exact route_plain rest
    obtain ⟨hp, tag, ps, value, _⟩ := fit_agg parts
      (project law fit ta (addressTy_below ta ra) top (fun n _ => holds_up held n) (.inl held))
    exact ⟨_, value, rfl⟩
  · have tail : RowEdit.route tc s (a.below l) A ([Layout.slots] ++ r) = some T :=
      RowEdit.route_cut ra (by rw [← List.append_assoc]; exact route)
    have eq : a.below (l ++ [Layout.slots]) = (a.below l).below [Layout.slots] := (below_below _ _ _).symm
    rw [eq] at held ⊢
    have heldL : s.holds (a.below l) = true := holds_of_below held
    obtain ⟨hp, tag, parts, value, _, fits⟩ := fit_agg (route_plain tail)
      (project law fit ta (addressTy_below ta ra) (ov_covers_below a l) (fun n _ => holds_up heldL n) (.inl heldL))
    have noHole : (exemptUnder (a.below l) []).contains [] = false := rfl
    simp only [fitsF, noHole, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, el] at fits
    obtain ⟨_, slots⟩ := fits
    by_cases keyed : tc.keyed A = true
    · rw [ite_eq_left keyed] at slots
      split at slots
      · exact ⟨_, get_part value (i := Layout.slots) rfl, rfl⟩
      · contradiction
    · rw [ite_eq_right keyed] at slots
      have slots := (Bool.and_eq_true_iff.mp slots).2
      split at slots
      · exact ⟨_, get_part value (i := Layout.slots) rfl, rfl⟩
      · contradiction

/-- A map's table of numbers has parts, where the map lies under a place that
has its type's shape. -/
theorem table_parts (law : LawfulCells tc) {a c : Place} {U T e : Ty} (fit : holdsFitExcept tc s U a [] = true)
    (ta : RowEdit.addressTy tc s rt a = some U) (top : a.covers c = true)
    (tw : RowEdit.addressTy tc s rt c = some T) (plain : (tc.primitive T || tc.handle T) = false)
    (el : tc.elem T = some e) (keyed : tc.keyed T = true) (held : s.holds (c.below [Layout.lengths]) = true) :
    ∃ v, s.get? (c.below [Layout.lengths]) = some (.owned v) ∧ slotsPart v = true := by
  have heldC : s.holds c = true := holds_of_below held
  obtain ⟨hp, tag, parts, value, _, fits⟩ := fit_agg plain
    (project law fit ta tw top (fun n _ => holds_up heldC n) (.inl heldC))
  have noHole : (exemptUnder c []).contains [] = false := rfl
  simp only [fitsF, noHole, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, el] at fits
  obtain ⟨_, slots⟩ := fits
  rw [ite_eq_left keyed] at slots
  split at slots
  · exact ⟨_, get_part value (i := Layout.lengths) rfl, rfl⟩
  · contradiction

end Above

/-! ## The places a control writes later -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {k : Limits} {z w q : Place}

/-- A place at which a location of an update's target could be written has an origin among
entries that cover the location for a write. -/
private theorem target_origin (d : RowDone C P Ty) {row : List RowEntry} {q : Place} {p : RPlace Ty} {f : Nat}
    {args : List (Arg Ty)} {ws : List (RPlace Ty)} (last : d.node.evs.getLast? = some (.update p f args ws))
    {l : Loc Ty} (hl : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (stored : l.stored d.R.tc (d.R.val d.m d.f) d.store d.f.act q = true)
    (under : underRow d.context.tc d.context.proves row true l = true) :
    WriteSource.OriginIn d.toRowRun row q := by
  have refs := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1
  rcases WriteSource.location_source d.toRowRun under stored (fun name _ => refs name) with
    ⟨e, mem, hw, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, root, proot, bound⟩
  · exact .entry e mem hw z hz cover
  · exact .own y root
  · have mem : Ev.update p f args ws ∈ d.node.evs := Ev.mem_of_getLast? last
    have good := RowBinding.state_good (d := d.toRowRun) (pre := d.node.evs.dropLast) (List.dropLast_prefix _)
    rw [(d.toRowRun.capturePositions d.node.evs.dropLast).2.2.1] at good
    have state : RowBinding.StateRoot d.b l.root := good.resolve_root (p := p)
      (fun name eq => (RowTail.place_not_state d.toRowRun mem (p := p) (by simp [Ev.places]) name eq).elim) hl
    have binder : y ∈ d.b.atomicBinders := state y ((Joins.known_root l).symm.trans root)
    obtain ⟨ks, bound⟩ := bound
    refine .statement y binder o proot ⟨ks, WriteSource.binder_start d.toRowRun binder ?_ d.finalBoundary bound⟩
    intro z g begins
    have only := d.toRowRun.atomic_only begins
    rw [only] at last
    simp at last

/-- A place the row's control writes later has an origin of a write of the
row: a result goes to a binding of the activation, and the row covers an
update's target for a write. -/
theorem dest_origin (d : RowDone C P Ty) {q : Place} (hq : q ∈ d.ctl.pendingDest) :
    WriteSource.Origin d.toRowRun q := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  rcases RowOwners.pending_shape acts.2 hq with ⟨_, y, _, _, eq⟩ | ⟨p, f, args, ws, last, _, hit⟩
  · exact .own y (by rw [eq]; rfl)
  obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
  obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
  have all := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)
  exact target_origin d last hl (Bool.and_eq_true_iff.mp both).2 (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l hl)

/-- A copied target whose type is not primitive has an origin among the
structural entries of the row (`structuralWritesCovered`). -/
private theorem copied_origin (d : RowDone C P Ty) {q : Place} {p : RPlace Ty} {t : Ty}
    (copied : RowOwners.Copied d q p t) (parts : d.R.tc.primitive t = false) :
    WriteSource.OriginIn d.toRowRun (d.b.structuralRow d.R.tc).row q := by
  obtain ⟨f, args, ws, last⟩ := copied.last
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have hq : q ∈ d.ctl.pendingDest := by
    rw [copied.pending]
    exact List.mem_singleton_self _
  rcases RowOwners.pending_shape acts.2 hq with ⟨_, y, _, _, eq⟩ | ⟨p', f', args', ws', last', _, hit⟩
  · exact .own y (by rw [eq]; rfl)
  obtain ⟨rfl, _⟩ := Ev.update.inj (Option.some.inj (last.symm.trans last'))
  obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
  obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
  have rows := (Bool.and_eq_true_iff.mp covered).1
  unfold structuralWritesCovered at rows
  have checked := RowOwners.evs_check _ rows d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)
  have structural : d.b.structural d.R.tc p = true := by simp [Body.structural, copied.type, parts]
  have all := (Bool.and_eq_true_iff.mp checked).2
  simp only [structural, Bool.not_true, Bool.false_or] at all
  exact target_origin d last hl (Bool.and_eq_true_iff.mp both).2 (List.all_eq_true.mp all l hl)

/-- An update of either control saves the place its target selects in the
store the row leaves, and passes what that place held. -/
theorem update_passed {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {store : Store} {act : ActId}
    {ctl : Control P} (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hm : callArgsMatch c prog val store act st0 evs rows ctl = true) (pending : ctl.pendingDest = [q])
    {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (last : evs.getLast? = some (.update p f args ws)) :
    resolvePlace c.tc c.body val store act p = some (.one q) ∧
      ∃ v, updateMatches c val store act st0 (stateBeforeLast c st0 evs) evs rows p [q] v = true := by
  rcases update_call hc pending last with ⟨entry, actual, resume, rfl⟩ | ⟨name, actual, waits, writes, next, rfl⟩
  · obtain ⟨_, dest, eq, selected⟩ := callArgsMatch_update last hm
    obtain rfl : q = dest := (List.cons.inj eq).1
    exact ⟨selected, callArgsMatch_value last hm⟩
  · simp only [callArgsMatch, last, Bool.and_eq_true] at hm
    have front := hm.1
    split at front
    · have old := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp front).1).2
      refine ⟨?_, _, old⟩
      unfold updateMatches at old
      split at old
      · rename_i dest selected
        have eq : [q] = [dest] := beq_iff_eq.mp (Bool.and_eq_true_iff.mp old).1
        rw [List.singleton_inj.mp eq]
        exact selected
      · cases old
    · cases front

/-- A place the row's control writes later, above a kept place, is a binding
of the activation or held a value when the row started. -/
private theorem dest_held (respects : Respects d k) (hq : q ∈ d.ctl.pendingDest) (kept : k.kept z)
    (above : q.covers z = true) (lt : q.path.length < z.path.length) :
    (∃ y, q = Place.binding d.f.act y) ∨ d.m.store.holds q = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  rcases RowOwners.pending_shape acts.2 hq with ⟨_, y, _, _, eq⟩ | ⟨p, f, args, ws, last, pending, _⟩
  · exact .inl ⟨y, eq⟩
  right
  obtain ⟨selected, old, matched⟩ :=
    update_passed acts.2 (stepLeaves_parts d.stepChecks.2).callArgsMatch pending last
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists d.node.evs.dropLast (List.dropLast_prefix _)
  obtain ⟨_, _, _, _, _, taken⟩ := CallAccess.target (r := d.toRowRun) (StructuralRow.split_last last) cut pending
    selected matched
  rcases taken with ⟨_, value, _⟩ | ⟨_, _, value⟩
  · rw [← (row_chain respects cut).above kept above lt]
    simp [Store.holds, value]
  · rw [← (final_chain respects).above kept above lt]
    simp [Store.holds, value]

/-- An entry target lies under a place that has its type's shape when the row
starts. -/
private theorem target_shape (d : RowDone C P Ty) {a : Place} (mem : a ∈ rowHoles d.m.store d.b d.f.act [])
    (typed : ∃ t, RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext) w = some t) (under : a.covers w = true) :
    ∃ x U, x.covers a = true ∧ RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext) x = some U ∧
      holdsFitExcept d.R.tc d.m.store U x [] = true := by
  have root : w.root = a.root := (ov_covers_iff.mp under).1
  obtain ⟨t, address⟩ := typed
  by_cases const : ∃ c, a.root = .constant c
  · obtain ⟨c, eq⟩ := const
    unfold RowEdit.addressTy at address
    rw [root, eq] at address
    obtain ⟨T, decl, _⟩ := Option.bind_eq_some_iff.mp address
    exact ⟨⟨.constant c, []⟩, T, ov_covers_iff.mpr ⟨eq, List.nil_prefix⟩,
      by simp [RowEdit.addressTy, decl, RowEdit.route],
      constant_fit_of d.toRowContext (ConstantsKept.ConstsSame.refl _) decl⟩
  · obtain ⟨U, typedA, fit⟩ := EntryOccupancy.entry_fit d.toRowContext mem
    exact ⟨a, U, ov_covers_refl a,
      address_of_placed (fun c eq => const ⟨c, eq⟩) typedA address under, fit⟩

/-- A place the row's control writes later, above a kept place, held no value
with parts when the row started: a copied target that is no primitive's lies
under a structural entry, which replaces nothing above a kept place. -/
private theorem dest_parts (respects : Respects d k) (writes : ∀ p, Entry d p → ∀ c, p.root ≠ .constant c)
    (hq : q ∈ d.ctl.pendingDest) (outside : Outside d q.root) (kept : k.kept z) (above : q.covers z = true) (lt : q.path.length < z.path.length)
    (start : ∃ v, d.m.store.get? q = some (.owned v) ∧ slotsPart v = true) : False := by
  obtain ⟨v, value, parts⟩ := (final_chain respects).sameHead kept above lt
    (Q := fun h => ∃ v, h = some (.owned v) ∧ slotsPart v = true) (fun same old => by
      cases same with
      | same => exact old
      | agg | keyed => exact ⟨_, rfl, rfl⟩) start
  rcases RowOwners.dest_holds d hq with ⟨y, own⟩ | empty | ⟨p, t, copied⟩
  · exact outside.own y (congrArg Place.root own)
  · rw [empty] at value
    cases value
  · cases prim : d.R.tc.primitive t with
    | true =>
      rw [slotsPart_of_primitive prim (copied.value _ value).1] at parts
      cases parts
    | false =>
      exact structural_protected respects kept (copied_origin d copied prim)
        (writes q (outside.entry (dest_origin d hq))) q above lt (ov_covers_refl q)

/-- A place the row's control writes later is above no kept place, where it
covers a typed address that is below it or has a type with parts. -/
theorem dest_above (respects : Respects d k) (writes : ∀ p, Entry d p → ∀ c, p.root ≠ .constant c)
    (hq : q ∈ d.ctl.pendingDest) (outside : Outside d q.root) (kept : k.kept z)
    (above : q.covers z = true) (lt : q.path.length < z.path.length) {T : Ty}
    (address : RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext) w = some T) (cover : q.covers w = true)
    (plain : (d.R.tc.primitive T || d.R.tc.handle T) = false ∨ q.path.length < w.path.length) : False := by
  have notOwn : ∀ y, q ≠ Place.binding d.f.act y := fun y eq => outside.own y (congrArg Place.root eq)
  have held := (dest_held respects hq kept above lt).resolve_left fun ⟨y, eq⟩ => notOwn y eq
  obtain ⟨e, he, write, r, hr, over⟩ := outside.entry (dest_origin d hq)
  obtain ⟨a, mem, rfl, _⟩ := entry_hole d.toRowContext he write hr []
  have top := ov_covers_trans (ov_covers_below a _) over
  obtain ⟨x, U, coverA, addressX, fit⟩ := target_shape d mem ⟨T, address⟩ (ov_covers_trans top cover)
  exact dest_parts respects writes hq outside kept above lt
    (above_parts (lawful d.toRowWhole) fit addressX (ov_covers_trans coverA top) address cover plain held)

/-- A place the row's control writes later is no map's table of numbers above
a kept place. -/
theorem dest_table (respects : Respects d k) (writes : ∀ p, Entry d p → ∀ c, p.root ≠ .constant c) {c : Place}
    (hq : c.below [Layout.lengths] ∈ d.ctl.pendingDest)
    (outside : Outside d c.root) (kept : k.kept z) (above : (c.below [Layout.lengths]).covers z = true)
    (lt : (c.below [Layout.lengths]).path.length < z.path.length) {T e : Ty}
    (address : RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext) c = some T)
    (plain : (d.R.tc.primitive T || d.R.tc.handle T) = false) (el : d.R.tc.elem T = some e)
    (keyed : d.R.tc.keyed T = true) : False := by
  have notOwn : ∀ y, c.below [Layout.lengths] ≠ Place.binding d.f.act y :=
    fun y eq => outside.own y (congrArg Place.root eq)
  have held := (dest_held respects hq kept above lt).resolve_left fun ⟨y, eq⟩ => notOwn y eq
  obtain ⟨g, he, write, r, hr, over⟩ := Outside.entry (p := c.below [Layout.lengths]) outside (dest_origin d hq)
  obtain ⟨a, mem, rfl, _⟩ := entry_hole d.toRowContext he write hr []
  have top := ov_covers_trans (ov_covers_below a _) over
  have shape : ∃ x U, x.covers c = true ∧ RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext) x = some U ∧
      holdsFitExcept d.R.tc d.m.store U x [] = true := by
    have root : c.root = a.root := (ov_covers_iff.mp top).1
    by_cases const : ∃ n, a.root = .constant n
    · obtain ⟨n, eq⟩ := const
      have decl := address
      unfold RowEdit.addressTy at decl
      rw [root, eq] at decl
      obtain ⟨V, decl, _⟩ := Option.bind_eq_some_iff.mp decl
      exact ⟨⟨.constant n, []⟩, V, ov_covers_iff.mpr ⟨root.trans eq, List.nil_prefix⟩,
        by simp [RowEdit.addressTy, decl, RowEdit.route],
        constant_fit_of d.toRowContext (ConstantsKept.ConstsSame.refl _) decl⟩
    · obtain ⟨U, typedA, fit⟩ := EntryOccupancy.entry_fit d.toRowContext mem
      have nc : ∀ n, a.root ≠ .constant n := fun n eq => const ⟨n, eq⟩
      have low : a.covers (c.below [Layout.lengths, 0]) = true := by
        rw [below_two]
        exact ov_covers_trans top (ov_covers_below _ _)
      have covers := (RowEdit.word_over (wordPath_length plain el keyed) address (placed_position nc typedA)
        low).resolve_right fun eq => by
          have len := (ov_covers_iff.mp top).2.length_le
          rw [eq] at len
          simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at len
          omega
      exact ⟨a, U, covers, address_of_placed nc typedA address covers, fit⟩
  obtain ⟨x, U, cover, addressX, fit⟩ := shape
  exact dest_parts respects writes hq outside kept above lt
    (table_parts (lawful d.toRowWhole) fit addressX cover address plain el keyed held)

end RowEdits
end Kernel
