module

public import Whitefoot.Attempts
public import Whitefoot.OwnProofs.PlaceReads

/-!
# Where a read of a selector comes from

Deleting the nested operands keeps the direct walk in order. If the first
access disappears, it was the first access of an operand. The same split
applies to membership anywhere in a completed or stopped row.
-/

@[expose] public section


namespace Kernel
namespace OffsetReads

variable {Ty : Type} {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty}
  {ps qs : List (RPlace Ty)} {xs ys us vs : List (SAccess Ty)}

/-- Every occurrence used by a recorded operand precedes its slot. -/
theorem dependency_lt {b : Body Ty} {n m : Nat} {p : RPlace Ty} {sp : Spell}
    (formed : b.offsetsFormed = true) (slot : b.offset? (.at n) = some (p, sp))
    (child : Sym.at m ∈ p.steps.flatMap StepR.syms) : m < n := by
  have lt : n < b.offsets.size := by
    refine Nat.lt_of_not_ge fun h => ?_
    rw [Body.offset?, Array.getElem?_eq_none h] at slot
    cases slot
  unfold Body.offsetsFormed at formed
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp formed).2 n (List.mem_range.mpr lt)
  rw [slot, Option.all_some] at ok
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (.at m) child)

/-- With no composite declarations, resolution is the original walk,
including simple bindings with sparse occurrence numbers. -/
theorem empty_resolution (empty : c.body.offsets = #[]) (p : RPlace Ty) :
    resolveAccesses kw c a p = directAccesses kw c a p := by
  have none_ : (nestedReads c a · kw) = fun _ => [] := by
    funext i
    unfold nestedReads
    cases i with
    | header => rw [Body.foldOffset]
    | «at» n =>
      rw [Body.foldOffset]
      simp [Body.offset?, empty]
  have same : offsetReads kw c a = symRead c.body := by
    funext i
    have here : nestedReads c a i kw = [] := congrFun none_ i
    rw [offsetReads, here, List.append_nil]
  unfold resolveAccesses directAccesses
  rw [same, none_]

/-- How a place is used once it is resolved: by value, or as the
range of bytes of the key it is written for. -/
inductive Uses (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : List (SAccess Ty) → Prop
  | value : Uses kw c a p (valueRead kw c a p)
  | bytes {i : Sym} {sp : Spell} (slot : c.body.offset? i = some (p, sp)) (range : p.formsRange = true) :
    Uses kw c a p ((List.range (kw.key i)).map (keyByte a i p))

theorem used {i : Sym} {p : RPlace Ty} {sp : Spell} (slot : c.body.offset? i = some (p, sp)) :
    Uses kw c a p (operandRead kw c a i p) := by
  unfold operandRead
  split
  · exact .bytes slot (by assumption)
  · exact .value

structure Projects (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (ps : List (RPlace Ty))
    (xs ys : List (SAccess Ty)) : Prop where
  empty : xs = [] → ys = []
  keep : ∀ {s}, s ∈ ys → s ∈ xs
  mem : ∀ {s}, s ∈ xs → s ∈ ys ∨ ∃ p ∈ ps, ∃ us, Uses kw c a p us ∧ s ∈ directAccesses kw c a p ++ us
  first : ∀ {s}, xs.head? = some s → ys.head? = some s ∨
    ∃ p ∈ ps, ∃ us, Uses kw c a p us ∧ (directAccesses kw c a p ++ us).head? = some s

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

theorem Projects.operand {p : RPlace Ty} {us : List (SAccess Ty)} (use : Uses kw c a p us)
    (h : Projects kw c a ps xs (directAccesses kw c a p ++ us)) :
    Projects kw c a (p :: ps) xs [] := by
  constructor
  · exact fun _ => rfl
  · intro s m; cases m
  · intro s m
    right
    rcases h.mem m with r | ⟨q, hq, r⟩
    · exact ⟨p, .head _, us, use, r⟩
    · exact ⟨q, .tail _ hq, r⟩
  · intro s m
    right
    rcases h.first m with r | ⟨q, hq, r⟩
    · exact ⟨p, .head _, us, use, r⟩
    · exact ⟨q, .tail _ hq, r⟩

theorem walk {child : Sym → List (SAccess Ty)} {src : Sym → List (RPlace Ty)}
    (h : ∀ i, Projects kw c a (src i) (child i) []) (p : RPlace Ty) :
    Projects kw c a ((p.steps.flatMap StepR.operands).flatMap src)
      (resolveWith (fun i => symRead c.body i ++ child i) child kw c a p) (directAccesses kw c a p) := by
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
    have inner (i : Sym) (hi : i ∈ s.operands) :
        Projects kw c a ((p.steps.flatMap StepR.operands).flatMap src) (child i) [] :=
      (h i).weaken fun q hq => List.mem_flatMap.mpr ⟨i, List.mem_flatMap.mpr ⟨s, ms, hi⟩, hq⟩
    have off (i : Sym) (hi : i ∈ s.operands) :
        Projects kw c a ((p.steps.flatMap StepR.operands).flatMap src)
          (symRead c.body i ++ child i) (symRead c.body i) := by
      have sub := inner i hi
      simpa only [List.append_nil] using
        (Projects.same (xs := symRead c.body i)).append sub
    cases s with
    | index _ i | segment _ i => exact (off i (by simp [StepR.operands, StepR.syms])).append .same
    | range _ i j =>
      exact ((off i (by simp [StepR.operands, StepR.syms])).append
        (off j (by simp [StepR.operands, StepR.syms]))).append .same
    | key i => exact (inner i (by simp [StepR.operands, StepR.syms])).append .same
    | page _ i => exact ((off i (by simp [StepR.operands, StepR.syms])).append .same).append .same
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
      cases slot : c.body.offset? (.at n) with
      | none => exact .same
      | some pair =>
        obtain ⟨p, sp⟩ := pair
        dsimp only
        refine Projects.operand (used slot) (Projects.append ?_ .same)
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
    ∃ q ∈ p :: p.innerPlaces c.body, ∃ us, Uses kw c a q us ∧ s ∈ directAccesses kw c a q ++ us := by
  have h := ((resolution kw c a p).append (.same (xs := valueRead kw c a p))).operand .value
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
    List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, StepR.operands, StepR.syms] using hq

open PlaceReads

/-- The selector walk, its static judgment and its typed operands use
the same child at the same step. -/
structure Checked (c : Ctx Ty) (a b : AState Ty) (kw : ReadWidths)
    (ps : List (RPlace Ty)) (xs : List (SAccess Ty)) (error : Option OwnRejection) : Prop where
  projection : Projects kw c a ps xs []
  sources : error = none → ∀ q ∈ ps, FirstEvent.Ready c b q ∧
    (∀ x, KeyRef c q x → FirstEvent.Valid b.holders x) ∧
    ∀ s ∈ directAccesses kw c a q, s ∈ xs

variable {b : AState Ty}

theorem Checked.empty : Checked c a b kw [] [] none :=
  ⟨.same, by simp⟩

theorem checked_walk {ps : Sym → List (RPlace Ty)} {xs : Sym → ReadWidths → List (SAccess Ty)}
    {err : Sym → Option OwnRejection} (children : ∀ i, Checked c a b kw (ps i) (xs i kw) (err i))
    (p : RPlace Ty) (clean : (writtenSteps c p).2.findSome? (stepOperandRejection c b err) = none)
    {q : RPlace Ty} (hq : q ∈ (p.steps.flatMap StepR.operands).flatMap ps) :
    FirstEvent.Ready c b q ∧ (∀ x, KeyRef c q x → FirstEvent.Valid b.holders x) ∧
    ∀ s ∈ directAccesses kw c a q, s ∈ resolveWith (fun i => symRead c.body i ++ xs i kw) (xs · kw) kw c a p := by
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨step, hs, hi⟩ := List.mem_flatMap.mp hi
  have mem : step ∈ (writtenSteps c p).2 := by
    cases through : holderOf c p with
    | none => rw [written_none through]; exact hs
    | some r =>
      obtain ⟨_, _, rest, steps⟩ := RowOperands.holder_some through
      simp only [writtenSteps, through, steps]
      rw [steps] at hs
      rcases List.mem_cons.mp hs with rfl | h
      · simp [StepR.operands, StepR.syms] at hi
      · exact h
  have ok := List.findSome?_eq_none_iff.mp clean step mem
  have good : err i = none := by
    cases step <;> simp [StepR.operands, StepR.syms] at hi
    case key j =>
      subst i
      exact (key_operand_clean ok).2
    all_goals simp only [stepOperandRejection] at ok
    case range t lo upper =>
      cases low : err lo with
      | some r => simp [low] at ok
      | none =>
        rcases hi with rfl | rfl
        · exact low
        · simpa [low] using ok
    all_goals subst i; exact ok
  obtain ⟨ready, keys, sub⟩ := (children i).sources good q hq
  refine ⟨ready, keys, fun s h => ?_⟩
  have read := sub s h
  unfold resolveWith
  generalize writtenSteps c p = w at mem ⊢
  obtain ⟨d, below⟩ := w
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp mem
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,
    List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1, ?_⟩)
  dsimp only at at_ ⊢
  rw [at_]
  cases step <;> simp [StepR.operands, StepR.syms] at hi
  case range => rcases hi with rfl | rfl <;> simp [read]
  all_goals subst i; simp [read]

theorem checked_operand {ps : Sym → List (RPlace Ty)} {xs : Sym → ReadWidths → List (SAccess Ty)}
    {err : Sym → Option OwnRejection} (children : ∀ i, Checked c a b kw (ps i) (xs i kw) (err i))
    {i : Sym} {p : RPlace Ty} {sp : Spell} (slot : c.body.offset? i = some (p, sp)) (spelled : Option OwnRejection) :
    Checked c a b kw (p :: (p.steps.flatMap StepR.operands).flatMap ps)
      (resolveWith (fun i => symRead c.body i ++ xs i kw) (xs · kw) kw c a p ++ operandRead kw c a i p)
      ((placeRejection c b p).orElse fun _ =>
        ((writtenSteps c p).2.findSome? (stepOperandRejection c b err)).orElse fun _ => spelled) := by
  have proj := walk (child := fun i => xs i kw) (fun i => (children i).projection) p
  refine ⟨(proj.append .same).operand (used slot), ?_⟩
  intro ok q hq
  cases place : placeRejection c b p with
  | some r => simp [place] at ok
  | none =>
    cases keys : (writtenSteps c p).2.findSome? (stepOperandRejection c b err) with
    | some r => simp [place, keys] at ok
    | none =>
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨FirstEvent.placed place, ?_, fun _ h => List.mem_append_left _ (proj.keep h)⟩
        rintro x ⟨j, step, var, through⟩
        have good := List.findSome?_eq_none_iff.mp keys (.key j) step
        replace good := (key_operand_clean good).1
        rw [var] at good
        exact (FirstEvent.placed (c := c) (a := b) (p := keyPlace x) good).1 x through
      · obtain ⟨ready, valid, sub⟩ := checked_walk children p keys hq
        exact ⟨ready, valid, fun s h => List.mem_append_left _ (sub s h)⟩

theorem checked (i : Sym) :
    Checked c a b kw (c.body.offsetPlaces i) (nestedReads c a i kw) (offsetRejection c b i) := by
  unfold Body.offsetPlaces nestedReads offsetRejection
  cases i with
  | header => rw [Body.foldOffset, Body.foldOffset, Body.foldOffset]; exact .empty
  | «at» n =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Body.foldOffset, Body.foldOffset, Body.foldOffset]
      cases slot : c.body.offset? (.at n) with
      | none => exact .empty
      | some pair =>
        obtain ⟨p, sp⟩ := pair
        dsimp only
        refine checked_operand ?_ slot _
        intro j
        cases j with
        | header => exact .empty
        | «at» m =>
          by_cases lt : m < n
          · simp only [dite_eq_left lt]; exact ih m lt
          · simp only [dite_eq_right lt]; exact .empty

theorem checked_source {p q : RPlace Ty} (ok : keyRejection c b p = none) (hq : q ∈ p.innerPlaces c.body) :
    FirstEvent.Ready c b q ∧ (∀ x, KeyRef c q x → FirstEvent.Valid b.holders x) ∧
    ∀ s ∈ directAccesses kw c a q, s ∈ resolveAccesses kw c a p :=
  checked_walk (xs := nestedReads c a) (ps := c.body.offsetPlaces) (err := offsetRejection c b)
    (fun i => checked i) p ok hq

end OffsetReads
end Kernel
