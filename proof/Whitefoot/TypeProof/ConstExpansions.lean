import Whitefoot.TypeProof.ConstApplications
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.WrittenUses
import Whitefoot.TypeProof.ModuleResolution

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

/-- A complete item reads its own children to the end. -/
theorem own_items {tok : WTok} {r : TyW} (h : SourceRecord.arguments 1 (tok :: r) = true) :
    ∃ its, takeItems (r.length + 1) (itemWidth tok) r = some (its, []) ∧
      ∀ v ∈ its, SourceRecord.arguments 1 v = true := by
  rw [arguments_cons, Bool.and_eq_true] at h
  have counted : SourceRecord.arguments (itemWidth tok + 0) r = true := by simpa using h.2
  obtain ⟨ws, r', take, done, _, each⟩ := arguments_take (Nat.lt_succ_self r.length) counted
  obtain rfl := arguments_zero.mp done
  exact ⟨ws, take, each⟩

/-! ## Heads inside an expansion -/

/-- An item `itemName` reads is one token, so no head in it takes items. -/
theorem itemName_arity {w : TyW} {x : String} (h : itemName w = some x) :
    ∀ q k, WTok.name q k ∈ w → k = 0 := by
  unfold itemName at h
  split at h <;> try contradiction
  · intro q k mem
    simp only [List.mem_singleton, WTok.name.injEq] at mem
    exact mem.2
  · intro q k mem
    simp at mem

theorem introductionOf_names {sc : NameScope} {r : Modules.DeclRef} {items : List TyW}
    {p : Nat × Modules.Generic} (h : introductionOf sc r items = some p) :
    ∀ w ∈ items, ∃ x, itemName w = some x := by
  obtain ⟨gi, g⟩ := p
  have eq : g.binders.map some = items.map itemName := by
    unfold introductionOf at h
    simpa using List.find?_some h
  intro w hw
  have seen : itemName w ∈ g.binders.map some := eq.symm ▸ List.mem_map_of_mem hw
  obtain ⟨b, _, named⟩ := List.mem_map.mp seen
  exact ⟨b, named.symm⟩

/-- A formal's qualifier names an introduction by its binders. -/
theorem formal_qualifier {sc : NameScope} {q : Modules.Path} {pt : Point} {site : Site}
    {qualifier : List TyW} {j : Nat} (h : fnArgTarget sc q pt site qualifier = .ok (.formal j)) :
    ∀ w ∈ qualifier, ∃ x, itemName w = some x := by
  intro w hw
  have nonempty : qualifier.isEmpty = false := by
    cases e : qualifier with
    | nil => rw [e] at hw; cases hw
    | cons _ _ => rfl
  unfold fnArgTarget at h
  cases hg : fnArgGroup sc q pt site with
  | none => simp [hg, nonempty] at h
  | some target =>
    cases target with
    | binding r b => simp [hg, nonempty] at h
    | iface r i =>
      cases hi : fnArgIntroduction sc r qualifier with
      | none => simp [hg, hi] at h
      | some p =>
        simp only [fnArgIntroduction, nonempty, Bool.false_eq_true, ↓reduceIte] at hi
        exact introductionOf_names hi w hw

/-- The heads whose own derivation holds no derivation of their items:
a type-name head closed by `Expands.atom`, and an interface application. -/
def HeadItems (sc : NameScope) (pt : Point) (s : Site) : Prop :=
  ∀ q k rest items, takeItems (rest.length + 1) k rest = some (items, []) →
    ((∃ t a, elabTy sc pt s (.name q k :: rest) = .ok t ∧ (∀ d ts cs, t ≠ .named d ts cs) ∧
        typePart a = some t) ∨
      ∃ r d, groupTarget sc pt s q = some (.iface r d)) →
    ∃ ys, Expands sc pt s items ys

/-- The `k` items after a head, read from its tail, and their expansion. -/
def ItemsAt (sc : NameScope) (pt : Point) (s : Site) (k : Nat) (rest : TyW) : Prop :=
  ∃ items tail ys, takeItems (rest.length + 1) k rest = some (items, tail) ∧ Expands sc pt s items ys

theorem zero_items (sc : NameScope) (pt : Point) (s : Site) (rest : TyW) : ItemsAt sc pt s 0 rest :=
  ⟨[], rest, [], takeItems_zero _ _, .nil _ _ _⟩

/-- Every type-name head inside complete expanded items has an expansion
of its own items. The derivation holds it, except at the heads
`HeadItems` covers, whose expansion is then searched in turn. -/
theorem items_at_head : ∀ (N : Nat) {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs : List Argument}, Expands sc pt s ws xs → HeadItems sc pt s →
    (∀ w ∈ ws, SourceRecord.arguments 1 w = true) → ws.flatten.length < N →
    ∀ pre q k rest, ws.flatten = pre ++ WTok.name q k :: rest → ItemsAt sc pt s k rest := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ _ short; exact absurd short (Nat.not_lt_zero _)
  | succ N outer =>
    intro sc pt s ws xs e
    induction e with
    | nil =>
      intro _ _ _ pre q k rest h
      simp only [List.flatten_nil] at h
      cases pre <;> simp at h
    | append sc pt s x xs ys zs first more ihx ihxs =>
      intro heads complete short pre q k rest h
      have cxs : ∀ w ∈ xs, SourceRecord.arguments 1 w = true :=
        fun w hw => complete w (List.mem_cons_of_mem _ hw)
      rw [List.flatten_cons] at h short
      rw [List.length_append] at short
      rcases List.append_eq_append_iff.mp h with ⟨a', _, hxs⟩ | ⟨c', hx, hrest⟩
      · exact ihxs heads cxs (by omega) a' q k rest hxs
      · cases c' with
        | nil =>
          simp only [List.nil_append] at hrest
          exact ihxs heads cxs (by omega) [] q k rest (by rw [← hrest]; rfl)
        | cons c0 c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          have cx : ∀ w ∈ [x], SourceRecord.arguments 1 w = true := by
            intro w hw
            rw [List.mem_singleton.mp hw]
            exact complete x (List.mem_cons_self ..)
          obtain ⟨items, tail, ws', take, exp⟩ := ihx heads cx
            (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; omega) pre q k c''
            (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact hx)
          refine ⟨items, tail ++ xs.flatten, ws', ?_, exp⟩
          exact takeItems_mono (takeItems_append take _) (by rw [List.length_append]; omega)
    | const sc pt s c a _ =>
      intro _ _ _ pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases pre <;> simp at h
    | atom sc pt s w t a _ read ne part =>
      intro heads complete short pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h short
      have cw := complete w (List.mem_singleton_self _)
      cases pre with
      | nil =>
        simp only [List.nil_append] at h
        subst h
        obtain ⟨its, take, _⟩ := own_items cw
        obtain ⟨ys, exp⟩ := heads q k rest its take (.inl ⟨t, a, read, ne, part⟩)
        exact ⟨its, [], ys, take, exp⟩
      | cons p0 pre' =>
        simp only [List.cons_append] at h
        subst h
        obtain ⟨its, take, each⟩ := own_items cw
        cases p0 with
        | name q0 k0 =>
          obtain ⟨ys, exp⟩ := heads q0 k0 _ its take (.inl ⟨t, a, read, ne, part⟩)
          have flat := Selection.partition_items take
          rw [List.append_nil] at flat
          refine outer exp heads each ?_ pre' q k rest flat
          rw [flat]
          simp only [List.length_cons] at short
          omega
        | fnArg q0 k0 a0 => exact absurd read (elabTy_fnArg_ne_ok _ _ _ _ _ _ _ _)
        | run => simp [arguments_cons, tokenOk] at cw
        | prim kw => simp [itemWidth, takeItems_zero] at take
        | const c => simp [itemWidth, takeItems_zero] at take
    | nominal sc pt s q0 n0 rest0 items0 d ts cs args _ take0 _ e0 ih0 =>
      intro heads complete short pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h short
      have cw := complete _ (List.mem_singleton_self _)
      obtain ⟨its, take, each⟩ := own_items cw
      have take' : takeItems (rest0.length + 1) n0 rest0 = some (its, []) := take
      have same : its = items0 := (Prod.mk.inj (takeItems_unique take' take0)).1
      subst same
      have flat := Selection.partition_items take0
      rw [List.append_nil] at flat
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, WTok.name.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨its, [], args, take0, e0⟩
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨_, hr⟩ := h
        refine ih0 heads each ?_ pre' q k rest (flat.trans hr)
        rw [flat]
        simp only [List.length_cons] at short
        omega
    | formal sc pt s q0 a0 rest0 qualifier j take0 found =>
      intro _ _ _ pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases k with
      | zero => exact zero_items _ _ _ _
      | succ k =>
        cases pre with
        | nil => simp at h
        | cons p0 pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨_, hr⟩ := h
          have flat := Selection.partition_items take0
          rw [List.append_nil] at flat
          have mem : WTok.name q (k + 1) ∈ qualifier.flatten := by rw [flat, hr]; simp
          obtain ⟨w, hw, hmem⟩ := List.mem_flatten.mp mem
          obtain ⟨x, hx⟩ := formal_qualifier found w hw
          exact absurd (itemName_arity hx q (k + 1) hmem) (Nat.succ_ne_zero k)
    | function sc pt s q0 n0 rest0 items0 target r args _ _ _ take0 e0 ih0 =>
      intro heads complete short pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h short
      cases pre with
      | nil => simp at h
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hr⟩ := h
        have cw := complete _ (List.mem_singleton_self _)
        obtain ⟨its, take, each⟩ := own_items cw
        have take' : takeItems (rest0.length + 1) n0 rest0 = some (its, []) := by
          simpa [itemWidth] using take
        have same : its = items0 := (Prod.mk.inj (takeItems_unique take' take0)).1
        subst same
        have flat := Selection.partition_items take0
        rw [List.append_nil] at flat
        refine ih0 heads each ?_ pre' q k rest (flat.trans hr)
        rw [flat]
        simp only [List.length_cons] at short
        omega
    | boundMember =>
      intro _ _ _ pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases pre <;> simp at h
    | binding =>
      intro _ _ _ pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases k with
      | zero => exact zero_items _ _ _ _
      | succ k => cases pre <;> simp at h
    | group sc pt s q0 n0 rest0 items0 r d gi g grp take0 found =>
      intro heads _ _ pre q k rest h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, WTok.name.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨ys, exp⟩ := heads _ _ _ items0 take0 (.inr ⟨r, d, grp⟩)
        exact ⟨items0, [], ys, take0, exp⟩
      | cons p0 pre' =>
        cases k with
        | zero => exact zero_items _ _ _ _
        | succ k =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨_, hr⟩ := h
          have flat := Selection.partition_items take0
          rw [List.append_nil] at flat
          have mem : WTok.name q (k + 1) ∈ items0.flatten := by rw [flat, hr]; simp
          obtain ⟨w, hw, hmem⟩ := List.mem_flatten.mp mem
          obtain ⟨x, hx⟩ := introductionOf_names found w hw
          exact absurd (itemName_arity hx q (k + 1) hmem) (Nat.succ_ne_zero k)

/-! ## Interface heads outside a binding's root

An interface application that heads a root has no derivation of its items
(`Expands.group`). Each root of that form is refused by a report of its
own, except a binding's interface at root zero. -/

/-- The occurrence-level const reports are appended after filtering.
When none remain, the filter removed nothing. -/
theorem applications_clean {sc : NameScope} {inv : Inventory} {typed : List Staged}
    (h : argumentReports sc inv typed = []) : applicationFaults sc sc.d = [] := by
  unfold argumentReports at h
  obtain ⟨coarse, names⟩ := List.append_eq_nil_iff.mp h
  simp only [names, List.any_nil, Bool.and_false, Bool.not_false] at coarse
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at coarse
  simp only [List.append_eq_nil_iff] at coarse
  exact coarse.1.1.1.1.1.1.2

/-- FN-3 condition 3: outside a binding's own root, an interface
application names an introduction in scope. -/
theorem application_introduction {sc : NameScope} (clean : applicationFaults sc sc.d = [])
    {root : Nat} {pt : Point} {t : TyW} {site : Site} (hr : sc.d.constRoots[root]? = some (pt, t, site))
    {j : Nat} {q : Modules.Path} {k : Nat} {rest : TyW} (hj : t.drop j = WTok.name q k :: rest)
    (own : ¬(root = 0 ∧ j = 0 ∧ sc.d.bindsTo.isSome = true))
    {r : Modules.DeclRef} {i : DeclView} (grp : groupTarget sc pt site q = some (.iface r i)) :
    ∃ its tail g, takeItems (rest.length + 1) k rest = some (its, tail) ∧ introductionOf sc r its = some g := by
  unfold applicationFaults at clean
  have row := List.flatMap_eq_nil_iff.mp clean (root, pt, t, site) (indexed_iff.mpr hr)
  have lt : j < t.length := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [List.drop_eq_nil_of_le h] at hj
    cases hj
  have one := List.filterMap_eq_nil_iff.mp row j (List.mem_range.mpr lt)
  have outside : (root == 0 && j == 0 && sc.d.bindsTo.isSome) = false := by
    cases h : (root == 0 && j == 0 && sc.d.bindsTo.isSome)
    · rfl
    · exact absurd (by simpa [and_assoc] using h) own
  simp only [hj, outside, grp, Bool.false_eq_true, ↓reduceIte] at one
  split at one
  · rename_i g found
    obtain ⟨⟨its, tail⟩, take, intro⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨its, tail, g, take, intro⟩
  · cases one

/-- A declaration with no generic list has no introduction to name. -/
theorem no_introduction {sc : NameScope} (empty : sc.d.header.generics = []) (r : Modules.DeclRef)
    (its : List TyW) : introductionOf sc r its = none := by
  simp [introductionOf, introductions, empty, Modules.indexed]

/-- A const item and a binding have no generic list [GRAM-2], so no
interface application outside a binding's root passes FN-3. This covers a
const item's type and the constructions of its initializer. -/
theorem no_interface_head {sc : NameScope} (clean : applicationFaults sc sc.d = [])
    (empty : sc.d.header.generics = [])
    {root : Nat} {pt : Point} {t : TyW} {site : Site} (hr : sc.d.constRoots[root]? = some (pt, t, site))
    {j : Nat} {q : Modules.Path} {k : Nat} {rest : TyW} (hj : t.drop j = WTok.name q k :: rest)
    (own : ¬(root = 0 ∧ j = 0 ∧ sc.d.bindsTo.isSome = true))
    {r : Modules.DeclRef} {i : DeclView} : groupTarget sc pt site q ≠ some (.iface r i) := by
  intro grp
  obtain ⟨its, _, _, _, intro⟩ := application_introduction clean hr hj own grp
  rw [no_introduction empty] at intro
  cases intro

/-- TYPE-5 reports every failed lookup of a type name but the inaccessible
qualified path, which MOD-5 judges. -/
theorem type_miss_reported {q : Modules.Path} {pt : Point} {s : Site} {miss : Miss}
    (h : miss ≠ .qualified) : ∃ r, missRejection (typeNameUse q pt s) miss = some r := by
  cases miss <;> first | exact absurd rfl h | simp (config := { decide := true }) [missRejection, typeNameUse]

/-- At the head of a type, a failed lookup is the elaboration's failure. -/
theorem elabTy_miss {sc : NameScope} {pt : Point} {site : Site} {q : Modules.Path} {k : Nat}
    {rest : TyW} {miss : Miss} (h : lookup sc (typeNameUse q pt site) = .error miss) :
    elabTy sc pt site (.name q k :: rest) = .error (missRejection (typeNameUse q pt site) miss) := by
  have e : elabArgs sc pt site false 1 (.name q k :: rest) =
      .error (missRejection (typeNameUse q pt site) miss) := by
    simp only [elabArgs, elabItems, Bool.false_eq_true, ↓reduceIte, h] <;> rfl
  simp only [elabTy, e]

/-- A qualified path names one declaration in the type-name domain. When
a group's lookup finds it, its class is an interface or a binding, which
no type name admits [TYPE-5]. -/
theorem qualified_group_miss {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
    {g : GroupTarget} (single : q.single? = none) (grp : groupTarget sc pt s q = some g) :
    ∃ miss, lookup sc (typeNameUse q pt s) = .error miss := by
  unfold groupTarget at grp
  split at grp
  · rename_i r d c hget
    have kind : d.kind = .interface ∨ d.kind = .binding := by
      split at grp
      · rename_i isB
        exact .inr (by cases e : d.kind <;> rw [e] at isB <;> first | rfl | cases isB)
      · split at grp
        · rename_i isI
          exact .inl (by cases e : d.kind <;> rw [e] at isI <;> first | rfl | cases isI)
        · cases grp
    simp only [lookup, single, groupUse, typeNameUse, NameDomain.moduleDomains, List.filterMap_cons,
      List.filterMap_nil] at hget ⊢
    cases hr : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q with
    | none => simp [hr] at hget
    | some t =>
      simp only [hr, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hget ⊢
      split at hget
      · rename_i x listed
        cases hget
        have mem := (congrArg (Found.target (.decl r d) c ∈ ·) listed).mpr (List.mem_singleton_self _)
        obtain ⟨_, _, e⟩ := List.mem_map.mp mem
        cases e
        have empty : (targetClasses sc.pr sc.l3 (.decl r d)).filter
            [DeclClass.genericType, .nominalType].contains = [] := by
          rcases kind with k | k <;> simp only [targetClasses, kindClasses, k] <;> decide
        rw [empty]
        exact ⟨_, rfl⟩
      · cases hget
  · cases grp

/-- TYPE-5 refuses a qualified interface or binding at the head of a type
root. The module checks leave the path accessible, so its miss is reported. -/
theorem qualified_head_reported {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {f : FileId}
    {d : DeclView} (checks : ModuleReports pr l3 p m) (hf : f ∈ p.recordsOf m)
    (hd : SourceRecord.shape d = true) (hp : SourceRecord.paths f (p.view f) d = true)
    {root : Nat} {pt : Point} {q : Modules.Path} {k : Nat} {rest : TyW} {site : Site}
    (hw : d.constRoots[root]? = some (pt, .name q k :: rest, site)) (typeRoot : d.isTypeRoot root = true)
    (single : q.single? = none) {g : GroupTarget}
    (grp : groupTarget (NameScope.of pr l3 p m f d) pt site q = some g) :
    ∃ r, elabTy (NameScope.of pr l3 p m f d) pt site (.name q k :: rest) = .error (some r) := by
  obtain ⟨miss, get⟩ := qualified_group_miss single grp
  have access := Resolution.root_type_names checks hf hd hp hw (j := 0) rfl (.inr typeRoot)
  rw [get] at access
  obtain ⟨r, hr⟩ := type_miss_reported (q := q) (pt := pt) (s := site) (miss := miss)
    (fun e => access (congrArg Except.error e))
  exact ⟨r, (elabTy_miss get).trans (by rw [hr])⟩

/-- GRAM-2 gives a const item and a binding no generic list. -/
theorem shape_generics {d : DeclView} (shaped : SourceRecord.shape d = true)
    (kind : d.kind = .constDecl ∨ d.kind = .binding) : d.header.generics = [] := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shaped
  rcases kind with k | k <;> simpa only [SourceRecord.genericHeader, k, List.isEmpty_iff] using shaped.1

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
