import Whitefoot.Attempts
import Whitefoot.OwnProofs.PlaceReads

/-!
# Where a read of a selector comes from

Deleting the nested operands keeps the direct walk in order. If the first
access disappears, it was the first access of an operand. The same split
applies to membership anywhere in a completed or stopped row.
-/

namespace Kernel
namespace OffsetReads

variable {Ty : Type} {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty}
  {ps qs : List (RPlace Ty)} {xs ys us vs : List (SAccess Ty)}

structure Projects (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (ps : List (RPlace Ty))
    (xs ys : List (SAccess Ty)) : Prop where
  empty : xs = [] → ys = []
  keep : ∀ {s}, s ∈ ys → s ∈ xs
  mem : ∀ {s}, s ∈ xs → s ∈ ys ∨ ∃ p ∈ ps, s ∈ directAccesses kw c a p ++ valueRead kw c a p
  first : ∀ {s}, xs.head? = some s → ys.head? = some s ∨
    ∃ p ∈ ps, (directAccesses kw c a p ++ valueRead kw c a p).head? = some s

theorem Projects.same : Projects kw c a ps xs xs :=
  ⟨id, fun h => h, fun h => .inl h, fun h => .inl h⟩

theorem Projects.weaken (h : Projects kw c a ps xs ys) (sub : ∀ p ∈ ps, p ∈ qs) :
    Projects kw c a qs xs ys :=
  ⟨h.empty, h.keep, fun m => (h.mem m).imp_right fun ⟨p, hp, r⟩ => ⟨p, sub p hp, r⟩,
    fun m => (h.first m).imp_right fun ⟨p, hp, r⟩ => ⟨p, sub p hp, r⟩⟩

theorem Projects.append (l : Projects kw c a ps xs ys) (r : Projects kw c a ps us vs) :
    Projects kw c a ps (xs ++ us) (ys ++ vs) := by
  constructor
  · intro h
    obtain ⟨x, u⟩ := List.append_eq_nil_iff.mp h
    rw [l.empty x, r.empty u, List.nil_append]
  · intro s m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp l.keep r.keep)
  · intro s m
    rcases List.mem_append.mp m with h | h
    · exact (l.mem h).imp_left (List.mem_append_left _)
    · exact (r.mem h).imp_left (List.mem_append_right _)
  · intro s h
    cases xs with
    | nil =>
      rw [l.empty rfl, List.nil_append]
      exact r.first h
    | cons x xs =>
      rcases l.first (s := s) h with m | m
      · left
        cases ys with
        | nil => cases m
        | cons => exact m
      · exact .inr m

theorem Projects.flat {f g : Nat → List (SAccess Ty)}
    (h : ∀ n, Projects kw c a ps (f n) (g n)) (ns : List Nat) :
    Projects kw c a ps (ns.flatMap f) (ns.flatMap g) := by
  induction ns with
  | nil => exact .same
  | cons n ns ih => exact (h n).append ih

theorem Projects.operand {p : RPlace Ty}
    (h : Projects kw c a ps xs (directAccesses kw c a p ++ valueRead kw c a p)) :
    Projects kw c a (p :: ps) xs [] := by
  constructor
  · exact fun _ => rfl
  · intro s m; cases m
  · intro s m
    right
    rcases h.mem m with r | ⟨q, hq, r⟩
    · exact ⟨p, .head _, r⟩
    · exact ⟨q, .tail _ hq, r⟩
  · intro s m
    right
    rcases h.first m with r | ⟨q, hq, r⟩
    · exact ⟨p, .head _, r⟩
    · exact ⟨q, .tail _ hq, r⟩

theorem walk {child : Sym → List (SAccess Ty)} {src : Sym → List (RPlace Ty)}
    (h : ∀ i, Projects kw c a (src i) (child i) []) (p : RPlace Ty) :
    Projects kw c a ((p.steps.flatMap StepR.offsets).flatMap src)
      (resolveWith (fun i => symRead c.body i ++ child i) kw c a p) (directAccesses kw c a p) := by
  unfold directAccesses resolveWith
  generalize hw : writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  apply Projects.append .same
  apply Projects.flat
  intro n
  cases hs : written[n]? with
  | none => exact .same
  | some s =>
    have ms : s ∈ p.steps := PlaceReads.written_sub (c := c) (by rw [hw]; exact List.mem_of_getElem? hs)
    have off (i : Sym) (hi : i ∈ s.offsets) :
        Projects kw c a ((p.steps.flatMap StepR.offsets).flatMap src)
          (symRead c.body i ++ child i) (symRead c.body i) := by
      have sub := (h i).weaken (qs := (p.steps.flatMap StepR.offsets).flatMap src)
        fun q hq => List.mem_flatMap.mpr ⟨i, List.mem_flatMap.mpr ⟨s, ms, hi⟩, hq⟩
      simpa only [List.append_nil] using
        (Projects.same (xs := symRead c.body i)).append sub
    cases s with
    | index _ i | segment _ i => exact (off i (by simp [StepR.offsets, StepR.syms])).append .same
    | range _ i j =>
      exact ((off i (by simp [StepR.offsets, StepR.syms])).append
        (off j (by simp [StepR.offsets, StepR.syms]))).append .same
    | page _ i => exact ((off i (by simp [StepR.offsets, StepR.syms])).append .same).append .same
    | _ => exact .same

theorem nested (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (i : Sym) :
    Projects kw c a (c.body.offsetPlaces i) (nestedReads c a i kw) [] := by
  unfold Body.offsetPlaces nestedReads
  cases i with
  | header => rw [Body.foldOffset, Body.foldOffset]; exact .same
  | «at» n =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Body.foldOffset, Body.foldOffset]
      -- Both folds consult the same slot, with different result types.
      cases c.body.offset? (.at n) with
      | none => exact .same
      | some pair =>
        obtain ⟨p, sp⟩ := pair
        dsimp only
        apply Projects.operand
        refine Projects.append ?_ .same
        apply walk
        intro j
        cases j with
        | header => exact .same
        | «at» m =>
          by_cases lt : m < n
          · simp only [dite_eq_left lt]
            exact ih m lt
          · simp only [dite_eq_right lt]
            exact .same

theorem resolution (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Projects kw c a (p.innerPlaces c.body) (resolveAccesses kw c a p) (directAccesses kw c a p) :=
  walk (child := fun i => nestedReads c a i kw) (nested kw c a) p

theorem direct {p : RPlace Ty} {s : SAccess Ty} (h : s ∈ directAccesses kw c a p) :
    s ∈ resolveAccesses kw c a p :=
  (resolution kw c a p).keep h

theorem source {p : RPlace Ty} {s : SAccess Ty}
    (m : s ∈ resolveAccesses kw c a p ++ valueRead kw c a p) :
    ∃ q ∈ p :: p.innerPlaces c.body, s ∈ directAccesses kw c a q ++ valueRead kw c a q := by
  have h := ((resolution kw c a p).append (.same (xs := valueRead kw c a p))).operand
  exact (h.mem m).resolve_left List.not_mem_nil

variable [DecidableEq Ty]

theorem facts {p : RPlace Ty} {st : AState Ty} (h : operandNamed c a st p = true) :
    ((∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) ∧
    accessRejection c st p = none ∧ stepsTyped c.tc c.body p = true ∧ keysTyped c.tc c.body p = true ∧
    ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ y, c.body.syms.find? (·.1 == i) = some y → a.readable y.2 = true := by
  simp only [operandNamed, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨root, ok⟩, steps⟩, _⟩, keys⟩, syms⟩, _⟩ := h
  refine ⟨?_, ok, steps, keys, ?_⟩
  · split at root
    · rename_i x hx
      exact .inl ⟨x, hx⟩
    · rename_i x hx
      exact .inr ⟨x, hx⟩
    · cases root
  · intro s hs i hi y hy
    have read := List.all_eq_true.mp syms i (List.mem_flatMap.mpr ⟨s, hs, hi⟩)
    rwa [hy, Option.all_some] at read

def Inner (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  ∀ q ∈ p.innerPlaces c.body, operandNamed c a a q = true

theorem inner {e : Ev Ty} (h : operandsNamed c a e = true) {p : RPlace Ty} (hp : p ∈ e.places) :
    Inner c a p := by
  intro q hq
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 q
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hq⟩))

theorem range {b : RPlace Ty} {r : String} {lo hi : Sym} (t : Ty)
    (h : operandsNamed c a (.formRange r b lo hi) = true) :
    Inner c a (b.extend [.range t lo hi]) := by
  intro q hq
  apply List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 q
  simpa only [Ev.operandPlaces, Ev.places, Ev.endsOfRange, RPlace.innerPlaces, RPlace.extend,
    List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, StepR.offsets, StepR.syms] using hq

end OffsetReads
end Kernel
