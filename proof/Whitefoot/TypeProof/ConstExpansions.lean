import Whitefoot.TypeProof.ConstApplications
import Whitefoot.TypeProof.ArgumentChecks

/-! # Complete expansion of const applications (L3, piece 14.4.2, #1383)

`constApplicationExpansions_of` derives `ConstApplicationExpansions` from
the expansion of the written items (`ArgumentExpansionExists`), the name
resolution before it (`ModuleResolutionSources`) and the items written on a
head whose expansion reads none of them (`ParameterHeadExpansions`).

Each const root is a written item, a binding's interface application, an
initializer's construction, a call's explicit or construction list, or a
binding entry. A head inside an item is found again in the derivation of
the item's expansion. The source shape gives every item complete boundaries. -/

namespace Kernel
namespace L3

open Modules (Program Params ModId FileId DeclView Site TyW WTok)

/-! ## Item boundaries -/

/-- The number of items a token takes after it, as `takeItems` reads it. -/
def itemWidth : WTok → Nat
  | .name _ k => k
  | .fnArg _ k a => a + k
  | .run => 1
  | _ => 0

theorem takeItems_zero (f : Nat) (ts : TyW) : takeItems f 0 ts = some ([], ts) := by
  cases f <;> simp only [takeItems]

theorem takeItems_cons {f n : Nat} {tok : WTok} {rest : TyW} {ws : List TyW} {r : TyW} :
    takeItems (f + 1) (n + 1) (tok :: rest) = some (ws, r) ↔
      ∃ subs r1 more, takeItems f (itemWidth tok) rest = some (subs, r1) ∧
        takeItems f n r1 = some (more, r) ∧ ws = (tok :: subs.flatten) :: more := by
  have unfolded : takeItems (f + 1) (n + 1) (tok :: rest) =
      match takeItems f (itemWidth tok) rest with
      | none => none
      | some (subs, r1) =>
        match takeItems f n r1 with
        | none => none
        | some (more, r2) => some ((tok :: subs.flatten) :: more, r2) := by
    cases tok <;> rfl
  rw [unfolded]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i subs r1 inner
      split at h
      · cases h
      · rename_i more r2 sibling
        cases h
        exact ⟨subs, r1, more, inner, sibling, rfl⟩
  · rintro ⟨subs, r1, more, inner, sibling, rfl⟩
    simp only [inner, sibling]

theorem takeItems_no_fuel {n : Nat} {ts : TyW} {x : List TyW × TyW}
    (h : takeItems 0 (n + 1) ts = some x) : False := by
  simp [takeItems] at h

theorem takeItems_no_tokens {f n : Nat} {x : List TyW × TyW}
    (h : takeItems f (n + 1) [] = some x) : False := by
  cases f <;> simp [takeItems] at h

/-- Tokens after the items do not change what is read. -/
theorem takeItems_append {f n : Nat} {ts : TyW} {ws : List TyW} {r : TyW}
    (h : takeItems f n ts = some (ws, r)) (after : TyW) :
    takeItems f n (ts ++ after) = some (ws, r ++ after) := by
  induction f generalizing n ts ws r with
  | zero =>
    cases n with
    | zero =>
      rw [takeItems_zero] at h
      cases h
      exact takeItems_zero _ _
    | succ n => exact (takeItems_no_fuel h).elim
  | succ f ih =>
    cases n with
    | zero =>
      rw [takeItems_zero] at h
      cases h
      exact takeItems_zero _ _
    | succ n =>
      cases ts with
      | nil => exact (takeItems_no_tokens h).elim
      | cons tok rest =>
        obtain ⟨subs, r1, more, inner, sibling, rfl⟩ := takeItems_cons.mp h
        rw [List.cons_append]
        exact takeItems_cons.mpr ⟨subs, r1 ++ after, more, ih inner, ih sibling, rfl⟩

/-- More fuel reads the same items. -/
theorem takeItems_mono {f n : Nat} {ts : TyW} {x : List TyW × TyW}
    (h : takeItems f n ts = some x) {g : Nat} (le : f ≤ g) : takeItems g n ts = some x := by
  induction f generalizing g n ts x with
  | zero =>
    cases n with
    | zero => rw [takeItems_zero] at h ⊢; exact h
    | succ n => exact (takeItems_no_fuel h).elim
  | succ f ih =>
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    cases n with
    | zero => rw [takeItems_zero] at h ⊢; exact h
    | succ n =>
      cases ts with
      | nil => exact (takeItems_no_tokens h).elim
      | cons tok rest =>
        obtain ⟨ws, r⟩ := x
        obtain ⟨subs, r1, more, inner, sibling, rfl⟩ := takeItems_cons.mp h
        exact takeItems_cons.mpr ⟨subs, r1, more, ih inner (by omega), ih sibling (by omega), rfl⟩

/-- Two reads of the same tokens agree, whatever their fuel. -/
theorem takeItems_unique {f g n : Nat} {ts : TyW} {x y : List TyW × TyW}
    (hx : takeItems f n ts = some x) (hy : takeItems g n ts = some y) : x = y := by
  have ex := takeItems_mono hx (Nat.le_max_left f g)
  have ey := takeItems_mono hy (Nat.le_max_right f g)
  rw [ex] at ey
  exact Option.some.inj ey

/-! ## Complete items in the source shape

`SourceRecord.arguments n ts` counts `n` complete items in `ts`, and
`SourceRecord.shape` requires it of every list of written arguments. -/

open SourceRecord in
/-- The condition `arguments` puts on a single token. -/
def tokenOk : WTok → Bool
  | .prim kw => (primTy kw).isSome
  | .name q _ => typePath q
  | .fnArg q _ _ => callablePath q
  | .const c => constArgument c
  | .run => false

theorem arguments_zero {ts : TyW} : SourceRecord.arguments 0 ts = true ↔ ts = [] := by
  cases ts <;> simp [SourceRecord.arguments]

theorem arguments_nil {n : Nat} : SourceRecord.arguments n [] = true ↔ n = 0 := by
  cases n <;> simp [SourceRecord.arguments]

theorem arguments_cons (n : Nat) (tok : WTok) (ts : TyW) :
    SourceRecord.arguments (n + 1) (tok :: ts) =
      (tokenOk tok && SourceRecord.arguments (n + itemWidth tok) ts) := by
  cases tok <;> simp [SourceRecord.arguments, tokenOk, itemWidth]

theorem arguments_append {a b : Nat} {x y : TyW} (hx : SourceRecord.arguments a x = true)
    (hy : SourceRecord.arguments b y = true) : SourceRecord.arguments (a + b) (x ++ y) = true := by
  induction x generalizing a with
  | nil =>
    obtain rfl := arguments_nil.mp hx
    simpa using hy
  | cons t x ih =>
    cases a with
    | zero => cases (arguments_zero.mp hx)
    | succ a =>
      rw [arguments_cons, Bool.and_eq_true] at hx
      rw [show a + 1 + b = (a + b) + 1 by omega, List.cons_append, arguments_cons, Bool.and_eq_true]
      refine ⟨hx.1, ?_⟩
      have more := ih hx.2
      rwa [show a + itemWidth t + b = a + b + itemWidth t by omega] at more

/-- A stream of `n + m` complete items reads `n` of them, each complete, and
leaves `m`. -/
theorem arguments_take {f : Nat} : ∀ {n m : Nat} {ts : TyW}, ts.length < f →
    SourceRecord.arguments (n + m) ts = true →
    ∃ ws r, takeItems f n ts = some (ws, r) ∧ SourceRecord.arguments m r = true ∧
      SourceRecord.arguments n ws.flatten = true ∧ ∀ w ∈ ws, SourceRecord.arguments 1 w = true := by
  induction f with
  | zero => intro n m ts lt; omega
  | succ f ih =>
    intro n m ts lt h
    cases n with
    | zero =>
      refine ⟨[], ts, takeItems_zero _ _, by simpa using h, by simp [SourceRecord.arguments], ?_⟩
      intro w hw
      cases hw
    | succ n =>
      cases ts with
      | nil =>
        rw [arguments_nil] at h
        omega
      | cons tok rest =>
        rw [show n + 1 + m = (n + m) + 1 by omega, arguments_cons, Bool.and_eq_true] at h
        obtain ⟨ok, inner⟩ := h
        have lt' : rest.length < f := by simp at lt; omega
        rw [show n + m + itemWidth tok = itemWidth tok + (n + m) by omega] at inner
        obtain ⟨subs, r1, take1, args1, own1, items1⟩ := ih lt' inner
        have shorter : r1.length ≤ rest.length := by
          have whole := Selection.partition_items take1
          rw [← whole, List.length_append]
          omega
        obtain ⟨more, r, take2, args2, own2, items2⟩ := ih (by omega) args1
        refine ⟨(tok :: subs.flatten) :: more, r,
          takeItems_cons.mpr ⟨subs, r1, more, take1, take2, rfl⟩, args2, ?_, ?_⟩
        · rw [List.flatten_cons, List.cons_append, arguments_cons, Bool.and_eq_true]
          refine ⟨ok, ?_⟩
          have joined := arguments_append own1 own2
          rwa [show itemWidth tok + n = n + itemWidth tok by omega] at joined
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | later
          · rw [arguments_cons, Bool.and_eq_true]
            exact ⟨ok, by simpa using own1⟩
          · exact items2 w later

/-- A complete item read again at a head, with any tokens after it. -/
theorem item_items {tok : WTok} {tail after rest : TyW} {items : List TyW} {extra : TyW}
    (whole : SourceRecord.arguments 1 (tok :: tail) = true)
    (read : takeItems (rest.length + 1) (itemWidth tok) rest = some (items, extra))
    (eq : rest = tail ++ after) :
    items.flatten = tail ∧ extra = after := by
  rw [arguments_cons, Bool.and_eq_true] at whole
  have counted : SourceRecord.arguments (itemWidth tok + 0) tail = true := by simpa using whole.2
  obtain ⟨ws, r, take, done, _, _⟩ := arguments_take (Nat.lt_succ_self tail.length) counted
  obtain rfl := arguments_zero.mp done
  have parts := Selection.partition_items take
  have again := takeItems_append take after
  rw [← eq] at again
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (takeItems_unique read again)
  simpa using parts

end L3

/-- A type-name head that elaborates to a type parameter, or to the unit
`namedTy` gives a target that names no type, closes by `Expands.atom`
without reading the items written on it (`Declarations.lean`, `namedTy`).
Only FN-2 at that head (`typeApplicationFault`) refuses items that do not
expand, and it reads chapter 6's own expansion (`expandArgs`). The guard is
exactly what the atom supplies; a `Run` head has no `typePart` and is left
out. `ArgumentExpansionExists`'s proof also proves this statement. -/
def ParameterHeadExpansions : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      ∀ root head pt s q items, L3.ConstApplication sc root head pt s .typeName q items →
        (∃ t a, elabTy sc pt s (.name q items.length :: items.flatten) = .ok t ∧
          (∀ id ts cs, t ≠ .named id ts cs) ∧ L3.typePart a = some t) →
        ∃ xs, L3.Expands sc pt s items xs

end Kernel
