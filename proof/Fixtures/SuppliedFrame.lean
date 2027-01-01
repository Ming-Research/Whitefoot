import Whitefoot.OwnProofs.SuppliedWaiting
import Whitefoot.TypeProof.ActualCells
import Whitefoot.ChapterSetting

/-!
# A finite witness for a local caller with one written window

The two writes within the window amount to one replacement at its root.
Check the exact store including activation order. All protected positions
here are whole bindings. No range or keyed selection is needed.
-/

namespace SuppliedFrame
open Kernel StoreEdits WaitingKept

local instance : DecidableEq Ty := Ty.decEq

def types (b : Body Ty) (act : ActId) : Root → Option Ty
  | .binding a x => if a == act then (b.decl? x).map Prod.fst else none
  | _ => none

def limits (act : ActId) (w : String) : Limits where
  kept q := ∃ x, q = Place.binding act x
  apart q := q.root ≠ .binding act w
  under := [Place.binding act w]

private def refs (tc : TypeCells Ty) (s after : Store) (tr : History) (b : Body Ty)
    (act : ActId) (dest : Place) (h : Holder Ty) : Bool :=
  h.invalid.isSome || ((s.root? (.binding act h.name)).any fun v =>
    v.base.isNone && v.selectors.isEmpty && !v.selectsInside dest &&
    refValid tr (.binding act h.name) && v.qualified tc s (types b act) b h &&
    v.targets.any fun ts =>
      (ts.all fun q => match q.root with
        | .binding a _ => a == act && q.path.isEmpty
        | _ => false) &&
      h.targets.any fun l => locHolds tc (fun _ => 0) s act l ts v.base &&
        l.knownTyped tc (fun _ => 0) s (types b act) act &&
        locHolds tc (fun _ => 0) after act l ts v.base)

private def named (s : Store) (b : Body Ty) (act : ActId) :=
  s.roots.all fun (r, v) => match r, v with
    | .binding a x, .ref _ _ => a != act || (b.decl? x).any (fun p => p.2 == .ref)
    | _, _ => true

def check (tc : TypeCells Ty) (s t : Store) (tr : History) (b : Body Ty)
    (act : ActId) (w dest : String) (a : AState Ty) (u : Ty) : Bool :=
  let q := Place.binding act w
  let d := Place.binding act dest
  let changed := s.setRoot q.root (t.root? q.root)
  changed.roots == t.roots && changed.acts == t.acts &&
    rangesWellFormed s && rangesWellFormed t && decide (t.roots.map Prod.fst).Nodup &&
    b.row.isEmpty && w != dest && a.live.contains w &&
    (a.live.all fun x => !machineName x && (b.decl? x).any (fun p => p.2 == .own)) &&
    typedAt tc s (types b act) u q && holdsFitExcept tc t u q [d] &&
    (a.holders.all fun h => h.targets.all fun l => l.known.steps.isEmpty) &&
    named s b act && a.holders.all (refs tc s t tr b act d) &&
    (t.get? d).all (fun v => !v.releaseWork)

private theorem sameStore {s t : Store} (roots : s.roots = t.roots) (acts : s.acts = t.acts) :
    s = t := by cases s; cases t; congr

private theorem decl {b : Body Ty} {x : String} {mode : BindMode}
    (h : (b.decl? x).any (fun p => p.2 == mode) = true) : ∃ u, b.decl? x = some (u, mode) := by
  cases e : b.decl? x with
  | none => simp [e] at h
  | some p =>
    obtain ⟨u, m⟩ := p
    simp [e] at h
    exact ⟨u, by rw [h]⟩

theorem carries {tc : TypeCells Ty} {s t : Store} {tr tr' : History} {b : Body Ty}
    {act : ActId} {w dest : String} {a : AState Ty} {u : Ty}
    (law : LawfulCells tc) (ok : check tc s t tr' b act w dest a u = true) :
    Carries (limits act w) tc (fun _ => 0) (types b act) (types b act) s t tr tr' b act a
      [Place.binding act dest] [Place.binding act dest] ∧
    (∀ z ∈ a.holders, z.invalid = none → ∀ x, s.root? (.binding act z.name) = some x →
      [Place.binding act dest].all (fun d => !x.selectsInside d) = true) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff,
    bne_iff_ne, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨roots, acts⟩, wf⟩, ranges⟩, nd⟩, row⟩, ne⟩, live⟩, own⟩, typed⟩,
    fit⟩, resolved⟩, names⟩, held⟩, quiet⟩ := ok
  have changed : s.setRoot (.binding act w) (t.root? (.binding act w)) = t := sameStore roots acts
  have chain : Chain (limits act w) tc (types b act) s t := by
    refine .step .refl (p := Place.binding act w) ⟨.inr ⟨t.root? (.binding act w), ?_⟩, wf, ?_, ?_, ?_, ?_, .inl rfl, fun _ => rfl, rfl⟩
    · exact congrArg some changed
    · intro c; simp [Place.binding]
    · rintro _ ⟨x, rfl⟩ r _ lt
      simp [Place.binding] at lt
    · intro z hz
      change z.root ≠ Root.binding act w at hz
      simp [Place.overlaps, Place.covers, Place.binding, hz, Ne.symm hz]
    · intro z _ _
      exact ⟨_, List.mem_cons_self, ov_covers_refl _, u, typed⟩
  have validRefs : ∀ z ∈ a.holders, z.invalid = none → ∃ v ts l,
      s.root? (.binding act z.name) = some v ∧ v.targets = some ts ∧
      v.base = none ∧ v.selectors = [] ∧ v.selectsInside (Place.binding act dest) = false ∧
      refValid tr' (.binding act z.name) = true ∧
      RowSelection.Known tc (fun _ => 0) act s (types b act) b z ⟨v, ts, l⟩ ∧
      locHolds tc (fun _ => 0) t act l ts v.base = true ∧
      ∀ q ∈ ts, (limits act w).kept q := by
    intro z mem valid
    have h := List.all_eq_true.mp held z mem
    simp only [refs, valid, Option.isSome_none, Bool.false_or] at h
    cases hv : s.root? (.binding act z.name) with
    | none => simp [hv] at h
    | some v =>
      cases ht : v.targets with
      | none => simp [hv, ht] at h
      | some ts =>
        simp only [hv, ht, Option.any, Bool.and_eq_true, Option.isNone_iff_eq_none,
          List.isEmpty_iff, Bool.not_eq_true', List.any_eq_true] at h
        obtain ⟨⟨⟨⟨⟨base, keys⟩, away⟩, valid'⟩, qual⟩, all, l, member, ⟨loc, known⟩, after⟩ := h
        refine ⟨v, ts, l, rfl, ht, base, keys, away, valid', ⟨hv, ht, member, loc, qual, known⟩, after, ?_⟩
        rintro ⟨r, path⟩ atQ
        have hq := List.all_eq_true.mp all _ atQ
        cases r <;> simp at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact ⟨_, rfl⟩
  refine ⟨⟨law, chain, nd, ranges, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact decl (Bool.and_eq_true_iff.mp (List.all_eq_true.mp own x hx)).2
  · intro x mach hx
    simpa [mach] using List.all_eq_true.mp own x hx
  · intro x ty hx
    simp [types, hx]
  · intro x dead
    exact .inl (by change Root.binding act x ≠ .binding act w; simp [show x ≠ w from fun e => dead (e.symm ▸ live)])
  · intro x _
    exact ⟨x, rfl⟩
  · intro x h
    simp [Body.inRow, row] at h
  · intros; rfl
  · intro z hz l hl step hs
    have h := List.all_eq_true.mp (List.all_eq_true.mp resolved z hz) l hl
    simp [List.isEmpty_iff.mp h] at hs
  · intro x q ks got
    have h := List.all_eq_true.mp names _ (StrandLocal.mem_of_root? got)
    exact .inl (decl (by simpa using h))
  · intro z mem valid
    obtain ⟨v, ts, l, root, targets, _, _, _, _, known, after, kept⟩ := validRefs z mem valid
    obtain ⟨_, _, member, _, qual, _⟩ := known
    obtain ⟨u, decl⟩ : ∃ u, b.decl? z.name = some (u, .ref) := by
      have qual : v.qualified tc s (types b act) b z = true := qual
      unfold Held.qualified at qual
      split at qual
      · exact ⟨_, by assumption⟩
      · cases qual
    exact ⟨v, ts, u, root, targets, decl, fun q h => ⟨kept q h, rfl⟩, l, member, after⟩
  · intro z mem valid v got
    obtain ⟨_, _, _, hv, _, _, keys, _⟩ := validRefs z mem valid
    cases Option.some.inj (hv.symm.trans got)
    simp [keys]
  · intro z mem valid _
    obtain ⟨_, _, _, _, _, _, _, _, good, _⟩ := validRefs z mem valid
    exact good
  · rintro _ ty ⟨x, rfl⟩ atX old
    by_cases e : x = w
    · subst x
      simp [typedAt, Place.binding, typeUnder, Place.covers] at atX typed
      have same : u = ty := by
        cases h : types b act (.binding act w) <;> simp [h] at typed atX
        exact typed.symm.trans atX
      exact same ▸ fit
    · unfold holdsFitExcept at old ⊢
      rw [show t.get? (Place.binding act x) = s.get? (Place.binding act x) from
        chain.root (r := .binding act x) (.inl (by change Root.binding act x ≠ .binding act w; simp [e]))]
      exact old
  · rintro _ ty ⟨x, rfl⟩ atX
    simp [wordTyped, Place.binding] at atX
  · intro q mem _ _ v got
    obtain rfl := List.mem_singleton.mp mem
    simpa [got] using quiet
  · intro z mem valid v got
    obtain ⟨_, _, _, hv, _, _, _, away, _⟩ := validRefs z mem valid
    cases Option.some.inj (hv.symm.trans got)
    simp [away]

/-- After moving its only owner to a child, a source frame has no live
locals until join. Its dormant bindings still have to be protected. -/
theorem parent {lent : ObjId → Bool} {tc : TypeCells Ty} {s t : Store} {tr tr' : History} {b : Body Ty}
    {act : ActId} {dest : String} {a : AState Ty} {ty : Ty}
    (params : b.params = []) (row : b.row = []) (live : a.live = []) (refs : a.holders = [])
    (roots : t.activationRoots act = s.activationRoots act)
    (same : ∀ r ∈ t.activationRoots act, t.root? r = s.root? r)
    (empty : t.get? (Place.binding act dest) = none)
    (passed : passedRefsOutside t act = true) (ranges : rangesWellFormed t = true)
    (old : frameAgrees lent tc (fun _ => 0) s tr (types b act) b act [Place.binding act dest] [] a = true)
    (pos : pendingPosition tc s (types b act) ty (Place.binding act dest) = true) :
    frameAgrees lent tc (fun _ => 0) t tr' (types b act) b act [Place.binding act dest] [] a = true ∧
    pendingPosition tc t (types b act) ty (Place.binding act dest) = true := by
  have owners : ownersLive t b act [Place.binding act dest] [] a = true := by
    simp only [frameAgrees, ownersLive, Bool.and_eq_true] at old
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩
    · intro r mem
      rw [same r mem]
      exact List.all_eq_true.mp old.1.1.2.1 r (roots ▸ mem)
    · simp [Place.binding] at empty ⊢
      rw [empty]
  constructor
  · simp [frameAgrees, fitsIn, liveFit, entryTargetsFit, owners, rowsApartHeld, refsTyped,
      entriesTyped, heldWellFormed, live, refs, params, row, passed, ranges]
  · simpa [pendingPosition, typedAt, Place.binding, typeUnder, Place.covers, slotFilled, lastPart] using pos

end SuppliedFrame
