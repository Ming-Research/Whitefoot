module

public import Whitefoot.OwnProofs.NamedLocations
public import Whitefoot.OwnProofs.NamedTypes

/-! # Source checks for an actual member operand

The static location and the written operand give independent evidence.
In particular the anchor of a cover cannot supply the fresh hit.
-/

@[expose] public section


namespace Kernel.MemberSelections

variable {T : Type} [DecidableEq T] {g : Root → Root} {ok : Held → Prop}
  {entry source now viewed : Store} {locate : String → ActId} {base : ActId}

/-- Each location is read in its own home, including the saved name of
a reference parameter. -/
def LocatedAt (tc : TypeCells T) (v : Valuation) (entry now : Store)
    (locate : String → ActId) (base : ActId) (a : Access) (sa : SAccess T) : Prop :=
  match sa.subject with
  | some (.word _ claim) =>
    sa.locs.isEmpty = true ∧ a.claim = claim ∧ a.kind = (if claim then .write else .read) ∧
      ∃ o, a.place = ⟨.word o, []⟩
  | _ => ∃ l ∈ sa.locs,
    let act := rootAct locate base l.known.root
    let st := formationStore entry now act l.known.root
    concretizesB tc v st act l a.place = true ∧ l.boundedAt tc v st act = true ∧
      (a.kind = .read ∨ l.stored tc v st act a.place = true)

variable (start : NamedAs g ok entry source) (seen : NamedAs g ok now viewed)
  (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
  (eq : ∀ n, g (.binding (locate n) n) = .binding base n)

include start seen names inj eq

omit [DecidableEq T] in
theorem matched (tc : TypeCells T) (v : Valuation) (dests : List Place) (a : Access) (sa : SAccess T)
    (kind : a.kind = sa.kind) (mark : a.updateTarget = sa.updateTarget)
    (dest : a.updateTarget = true → dests = [a.place])
    (hit : LocatedAt tc v entry now locate base a sa) :
    accessMatches tc v source viewed base (dests.map (Place.renamed g)) (a.renamed g) sa = true := by
  unfold accessMatches
  have target : (!a.updateTarget || dests.map (Place.renamed g) == [a.place.renamed g]) = true := by
    cases flag : a.updateTarget with
    | false => rfl
    | true => simp [dest flag]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr kind, beq_iff_eq.mpr mark⟩, target⟩
  unfold LocatedAt at hit
  split at hit
  · rename_i handle claim subject
    obtain ⟨empty, flag, access, o, place⟩ := hit
    simp [subject, Access.renamed, empty, flag, access, place, Place.renamed, names.word, Access.atWord]
  · rename_i other
    obtain ⟨l, mem, pos, bounds, use⟩ := hit
    have localStore := formation start seen inj eq l.known.root
    split
    · exact False.elim (other _ _ (by assumption))
    · refine List.any_eq_true.mpr ⟨l, mem, ?_⟩
      change (concretizesB _ _ _ _ _ (a.place.renamed g) && (_ && (a.kind == .read ||
        Loc.stored _ _ _ _ _ (a.place.renamed g)))) = true
      rw [concrete localStore names inj eq, bounded localStore names inj eq, stored localStore names inj eq]
      exact Bool.and_eq_true_iff.mpr ⟨pos, Bool.and_eq_true_iff.mpr ⟨bounds, Bool.or_eq_true_iff.mpr
        (use.imp_left beq_iff_eq.mpr)⟩⟩

theorem written (c : Ctx T) (v : Valuation) (types : Root → Option T)
    (es : List RowEvent) (a : Access) (sa : SAccess T) (p : RPlace T) (z : Sel)
    (operand : sa.place = some p)
    (picked : RowEdit.fresh c v entry now (types ∘ g) (rootAct locate base p.root)
      (boundSoFar (rootAct locate base p.root) es) p = some z)
    (hit : a.place ∈ z.places)
    (typed : RowEdit.editTyped c now (types ∘ g) a p = true)
    (readable : a.kind = .read → RowEdit.lengthPlace c.tc now (types ∘ g) a.place = true ∨
      ∃ l ∈ sa.locs, let act := rootAct locate base l.known.root
                    l.stored c.tc v (formationStore entry now act l.known.root) act a.place = true) :
    accessHeld c v source viewed types base (es.map (RowEvent.renamed g)) (a.renamed g) sa = true := by
  unfold accessHeld
  rw [operand]
  simp only [fresh start seen names inj eq c v types es p, picked, Option.map_some, places,
    edit seen c a p (vt := types) (rt := types ∘ g) rfl, typed]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩, ?_⟩
  · rw [show (a.renamed g).place = a.place.renamed g from rfl, containsPlace inj]
    exact List.contains_iff_mem.mpr hit
  · by_cases read : a.kind = .read
    · rcases readable read with len | ⟨l, mem, st⟩
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr
          ((lengthNamed seen c.tc a.place (vt := types) (rt := types ∘ g) rfl).trans len))))
      · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨l, mem,
          (stored (formation start seen inj eq l.known.root) names inj eq c.tc v l a.place).trans st⟩))
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr read))))

theorem key (c : Ctx T) (v : Valuation) (types : Root → Option T)
    (es : List RowEvent) (a : Access) (sa : SAccess T) (r : KeyRead) (b : RunBase) (ps : List Place)
    (operand : sa.place = none) (subject : sa.subject = some (.key r))
    (picked : RowEdit.fresh c v entry now (types ∘ g) (locate r.var)
      (boundSoFar (locate r.var) es) (keyPlace r.var) = some (.elems b ps))
    (size : r.byte = none → ps.length = (Sparse.bytes (v r.sym)).length)
    (read : ∀ n, r.byte = some n → ∃ byte, (Sparse.bytes (v r.sym))[n]? = some byte ∧
      ps[n]? = some a.place ∧ ∀ h, now.get? a.place = some h →
        ∃ value, h = .owned value ∧ Prelude.KeySet.byte (some value) = some byte) :
    accessHeld c v source viewed types base (es.map (RowEvent.renamed g)) (a.renamed g) sa = true := by
  have hit := fresh start seen names inj eq c v types es (keyPlace r.var)
  change _ = (RowEdit.fresh c v entry now (types ∘ g) (locate r.var)
    (boundSoFar (locate r.var) es) (keyPlace r.var)).map (renamed g) at hit
  rw [picked] at hit
  simp only [accessHeld, operand, subject, Option.all_some, keyHeld, hit, Option.map_some, renamed]
  cases index : r.byte with
  | none => simp [size index]
  | some n =>
    obtain ⟨byte, value, pos, contents⟩ := read n index
    simp only [value, Option.any_some, List.getElem?_map, pos, Option.map_some, Access.renamed, seen.get]
    cases get : now.get? a.place with
    | none => simp
    | some h =>
      obtain ⟨_, rfl, okByte⟩ := contents h get
      simp [Held.renamed, okByte]

theorem cell (c : Ctx T) (v : Valuation) (types : Root → Option T)
    (es : List RowEvent) (a : Access) (sa : SAccess T) (p : RPlace T) (q : Place) (o : ObjId) (flag : Bool)
    (operand : sa.place = none) (subject : sa.subject = some (.word p flag))
    (picked : RowEdit.fresh c v entry now (types ∘ g) (rootAct locate base p.root)
      (boundSoFar (rootAct locate base p.root) es) p = some (.one q))
    (handle : now.get? q = some (.owned (.handle o))) (target : a.place = ⟨.word o, []⟩)
    (typed : (RowEdit.addressTy c.tc now (types ∘ g) q).any c.tc.namesWord = true) :
    accessHeld c v source viewed types base (es.map (RowEvent.renamed g)) (a.renamed g) sa = true := by
  simp only [accessHeld, operand, subject, Option.all_some, wordHeld, fresh start seen names inj eq c v types es p,
    picked, Option.map_some, renamed, seen.get, handle, Held.renamed,
    address seen c.tc q (vt := types) (rt := types ∘ g) rfl, typed]
  simp [Access.renamed, target, Place.renamed, names.word]

#print axioms key
#print axioms cell
#print axioms matched
#print axioms written

end Kernel.MemberSelections
