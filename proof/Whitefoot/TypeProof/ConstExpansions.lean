import Whitefoot.TypeProof.ConstApplications
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.WrittenUses
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.ModuleVerdicts
import Whitefoot.TypeProof.ConstSources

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

/-- The two tokens that can head a const application inside an expanded
list. A nested group forwards to the enclosing application. A qualified
function argument stores its qualifier count separately. -/
inductive ApplicationToken (sc : NameScope) (pt : Point) (s : Site) (k : Nat) : WTok → Prop where
  | typeName (q) : (∀ r i, groupTarget sc pt s q ≠ some (.iface r i)) →
      ApplicationToken sc pt s k (.name q k)
  | callable (q) : ApplicationToken sc pt s k (.fnArg q k)

/-- An item `itemName` reads is one token, so no head in it takes items. -/
theorem itemName_arity {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {x : String}
    {k : Nat} {tok : WTok} (h : itemName w = some x)
    (hit : ApplicationToken sc pt s (k + 1) tok) (mem : tok ∈ w) : False := by
  unfold itemName at h
  split at h <;> try contradiction
  all_goals
    obtain rfl := List.mem_singleton.mp mem
    cases hit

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

/-- Only ask for the children of an atom in the selected token stream.
The prefix and suffix put that atom back at its original root and offset. -/
def HeadItems (sc : NameScope) (pt : Point) (s : Site) (ts : TyW) : Prop :=
  ∀ pre q k rest post items, ts = pre ++ (WTok.name q k :: rest) ++ post →
    groupTarget sc pt s q = none → takeItems (rest.length + 1) k rest = some (items, []) →
    (∃ t a, elabTy sc pt s (.name q k :: rest) = .ok t ∧ (∀ d ts cs, t ≠ .named d ts cs) ∧
        typePart a = some t) → ∃ ys, Expands sc pt s items ys

section
variable {sc : NameScope} {pt : Point} {s : Site} {xs ys : TyW}

theorem HeadItems.left (h : HeadItems sc pt s (xs ++ ys)) : HeadItems sc pt s xs := by
  intro pre q k rest post items eq
  exact h pre q k rest (post ++ ys) items (by rw [eq, List.append_assoc (pre ++ _)])

theorem HeadItems.right (h : HeadItems sc pt s (xs ++ ys)) : HeadItems sc pt s ys := by
  intro pre q k rest post items eq
  exact h (xs ++ pre) q k rest post items (by rw [eq]; simp only [List.append_assoc])

theorem HeadItems.tail {t : WTok} (h : HeadItems sc pt s (t :: xs)) : HeadItems sc pt s xs :=
  HeadItems.right (xs := [t]) h

end

/-- The `k` items after a head, read from its tail, and their expansion. -/
def ItemsAt (sc : NameScope) (pt : Point) (s : Site) (k : Nat) (rest : TyW) : Prop :=
  ∃ items tail ys, takeItems (rest.length + 1) k rest = some (items, tail) ∧ Expands sc pt s items ys

theorem zero_items (sc : NameScope) (pt : Point) (s : Site) (rest : TyW) : ItemsAt sc pt s 0 rest :=
  ⟨[], rest, [], takeItems_zero _ _, .nil _ _ _⟩

/-- Descend through the expanded list, keeping the tokens after a
selected item for the caller's read. At an atom, descend through the
children supplied by `HeadItems` on the strictly shorter stream. -/
theorem items_at_head : ∀ (N : Nat) {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs : List Argument}, Expands sc pt s ws xs → HeadItems sc pt s ws.flatten →
    (∀ w ∈ ws, SourceRecord.arguments 1 w = true) → ws.flatten.length < N →
    ∀ pre tok k rest, ws.flatten = pre ++ tok :: rest →
      ApplicationToken sc pt s k tok → ItemsAt sc pt s k rest := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ _ short; exact absurd short (Nat.not_lt_zero _)
  | succ N outer =>
    intro sc pt s ws xs e
    induction e with
    | nil =>
      intro _ _ _ pre tok k rest h
      simp only [List.flatten_nil] at h
      cases pre <;> simp at h
    | append sc pt s x xs ys zs first more ihx ihxs =>
      intro heads complete short pre tok k rest h hit
      have cxs : ∀ w ∈ xs, SourceRecord.arguments 1 w = true :=
        fun w hw => complete w (List.mem_cons_of_mem _ hw)
      rw [List.flatten_cons] at heads h short
      rw [List.length_append] at short
      rcases List.append_eq_append_iff.mp h with ⟨a', _, hxs⟩ | ⟨c', hx, hrest⟩
      · exact ihxs heads.right cxs (by omega) a' tok k rest hxs hit
      · cases c' with
        | nil =>
          simp only [List.nil_append] at hrest
          exact ihxs heads.right cxs (by omega) [] tok k rest (by rw [← hrest]; rfl) hit
        | cons c0 c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          have cx : ∀ w ∈ [x], SourceRecord.arguments 1 w = true := by
            intro w hw
            rw [List.mem_singleton.mp hw]
            exact complete x (List.mem_cons_self ..)
          have one : [x].flatten = x := by simp
          obtain ⟨items, tail, ws', take, exp⟩ := ihx (by rw [one]; exact heads.left) cx
            (by rw [one]; omega) pre _ k c'' (one.trans hx) hit
          refine ⟨items, tail ++ xs.flatten, ws', ?_, exp⟩
          exact takeItems_mono (takeItems_append take _) (by rw [List.length_append]; omega)
    | const sc pt s c a _ =>
      intro _ _ _ pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases pre with
      | nil => cases h; cases hit
      | cons => simp at h
    | atom sc pt s w t a ordinary read ne part =>
      intro heads complete short pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at heads h short
      have cw := complete w (List.mem_singleton_self _)
      cases pre with
      | nil =>
        simp only [List.nil_append] at h
        subst h
        cases hit with
        | typeName q _ =>
          obtain ⟨its, take, _⟩ := own_items cw
          obtain ⟨ys, exp⟩ := heads [] q k rest [] its (by simp) (ordinary _ _ _ rfl)
            take ⟨t, a, read, ne, part⟩
          exact ⟨its, [], ys, take, exp⟩
        | callable => exact absurd read (elabTy_fnArg_ne_ok _ _ _ _ _ _ _ _)
      | cons p0 pre' =>
        simp only [List.cons_append] at h
        subst h
        obtain ⟨its, take, each⟩ := own_items cw
        cases p0 with
        | name q0 k0 =>
          obtain ⟨ys, exp⟩ := heads [] q0 k0 _ [] its (by simp) (ordinary _ _ _ rfl)
            take ⟨t, a, read, ne, part⟩
          have flat := Selection.partition_items take
          rw [List.append_nil] at flat
          refine outer exp (by rw [flat]; exact heads.tail) each ?_ pre' tok k rest flat hit
          rw [flat]
          simp only [List.length_cons] at short
          omega
        | fnArg q0 k0 a0 => exact absurd read (elabTy_fnArg_ne_ok _ _ _ _ _ _ _ _)
        | run => simp [arguments_cons, tokenOk] at cw
        | prim kw => simp [itemWidth, takeItems_zero] at take
        | const c => simp [itemWidth, takeItems_zero] at take
    | nominal sc pt s q0 n0 rest0 items0 d ts cs args _ take0 _ e0 ih0 =>
      intro heads complete short pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at heads h short
      have cw := complete _ (List.mem_singleton_self _)
      obtain ⟨its, take, each⟩ := own_items cw
      have take' : takeItems (rest0.length + 1) n0 rest0 = some (its, []) := take
      have same : its = items0 := (Prod.mk.inj (takeItems_unique take' take0)).1
      subst same
      have flat := Selection.partition_items take0
      rw [List.append_nil] at flat
      cases pre with
      | nil =>
        cases h
        cases hit
        exact ⟨its, [], args, take0, e0⟩
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨_, hr⟩ := h
        refine ih0 (by rw [flat]; exact heads.tail) each ?_ pre' tok k rest (flat.trans hr) hit
        rw [flat]
        simp only [List.length_cons] at short
        omega
    | formal sc pt s q0 a0 rest0 qualifier j take0 found =>
      intro _ _ _ pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases k with
      | zero => exact zero_items _ _ _ _
      | succ k =>
        cases pre with
        | nil => cases h; cases hit
        | cons p0 pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨_, hr⟩ := h
          have flat := Selection.partition_items take0
          rw [List.append_nil] at flat
          have mem : tok ∈ qualifier.flatten := by rw [flat, hr]; simp
          obtain ⟨w, hw, hmem⟩ := List.mem_flatten.mp mem
          obtain ⟨x, hx⟩ := formal_qualifier found w hw
          exact (itemName_arity hx hit hmem).elim
    | function sc pt s q0 n0 rest0 items0 target r args _ _ _ take0 e0 ih0 =>
      intro heads complete short pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at heads h short
      cases pre with
      | nil =>
        cases h
        cases hit
        exact ⟨items0, [], args, take0, e0⟩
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
        refine ih0 (by rw [flat]; exact heads.tail) each ?_ pre' tok k rest (flat.trans hr) hit
        rw [flat]
        simp only [List.length_cons] at short
        omega
    | boundMember | binding =>
      intro _ _ _ pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases k with
      | zero => exact zero_items _ _ _ _
      | succ k =>
        cases pre with
        | nil => cases h; cases hit
        | cons => simp at h
    | group sc pt s q0 n0 rest0 items0 r d gi g grp take0 found =>
      intro _ _ _ pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      cases pre with
      | nil =>
        cases h
        cases hit with
        | typeName _ free => exact (free _ _ grp).elim
      | cons p0 pre' =>
        cases k with
        | zero => exact zero_items _ _ _ _
        | succ k =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨_, hr⟩ := h
          have flat := Selection.partition_items take0
          rw [List.append_nil] at flat
          have mem : tok ∈ items0.flatten := by rw [flat, hr]; simp
          obtain ⟨w, hw, hmem⟩ := List.mem_flatten.mp mem
          obtain ⟨x, hx⟩ := introductionOf_names found w hw
          exact (itemName_arity hx hit hmem).elim

/-! ## Interface heads outside a binding's root

An interface application that heads a written type has no derivation
of its items (`Expands.group`). The reports below exclude it at the
type roots. A binding and a call have separate lists of actuals. -/

/-- The occurrence-level const reports are appended after filtering.
When none remain, the filter removed nothing. -/
theorem applications_clean {sc : NameScope} {inv : Inventory} {typed : List Staged}
    (h : argumentReports sc inv typed = []) :
    groupFaults sc sc.d = [] ∧ applicationFaults sc sc.d = [] := by
  unfold argumentReports at h
  obtain ⟨coarse, names⟩ := List.append_eq_nil_iff.mp h
  simp only [names, List.any_nil, Bool.and_false, Bool.not_false] at coarse
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at coarse
  simp only [List.append_eq_nil_iff] at coarse
  exact ⟨coarse.1.1.1.1.1.1.1.2, coarse.1.1.1.1.1.1.2.1⟩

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

/-- A declaration with no generic list has no introduction to name.
In an interface's header, FN-3 condition 8 forbids every introduction. -/
theorem no_introduction {sc : NameScope} (clean : groupFaults sc sc.d = [])
    (noneHere : sc.d.header.generics = [] ∨ sc.d.kind = .interface) (r : Modules.DeclRef)
    (its : List TyW) : introductionOf sc r its = none := by
  rcases noneHere with empty | iface
  · simp [introductionOf, introductions, empty, Modules.indexed]
  unfold groupFaults at clean
  have header := (List.append_eq_nil_iff.mp clean).2
  simp only [iface, show (Modules.DeclKind.interface == .interface) = true by rfl, ↓reduceIte] at header
  unfold introductionOf
  apply List.find?_eq_none.mpr
  rintro ⟨i,g⟩ mem
  obtain ⟨indexed, pred⟩ := List.mem_filter.mp mem
  have present : g ∈ sc.d.header.generics := by
    rw [← PartTypes.indexed_snd sc.d.header.generics]
    exact List.mem_map.mpr ⟨(i, g), indexed, rfl⟩
  have bad := List.filterMap_eq_nil_iff.mp header g present
  have group : (g.kind == "interface") = true := (Bool.and_eq_true_iff.mp pred).1
  simp [group] at bad

/-- FN-3 requires an introduction at each interface head outside a binding's
own root, including a const item's type and an interface member's signature. -/
theorem no_interface_head {sc : NameScope} (clean : argumentFaults sc = [])
    (noneHere : sc.d.header.generics = [] ∨ sc.d.kind = .interface)
    {root : Nat} {pt : Point} {site : Site} {q : Modules.Path} {k : Nat} {rest : TyW}
    (hr : sc.d.constRoots[root]? = some (pt, .name q k :: rest, site))
    (own : ¬(root = 0 ∧ sc.d.bindsTo.isSome = true))
    {r : Modules.DeclRef} {i : DeclView} : groupTarget sc pt site q ≠ some (.iface r i) := by
  intro grp
  obtain ⟨groups, apps⟩ := applications_clean clean
  obtain ⟨its, _, _, _, intro⟩ := application_introduction apps hr (j := 0) rfl
    (fun h => own ⟨h.1, h.2.2⟩) grp
  rw [no_introduction groups noneHere] at intro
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

section RootNames

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {f : FileId}
  {d : DeclView} {pt : Point} {s : Site} {q : Modules.Path} {x : Modules.LocalName}

private theorem record_of_decl (hd : (f, d) ∈ moduleDecls p m) :
    f ∈ p.recordsOf m ∧ d ∈ (p.view f).decls := by
  obtain ⟨_, hf, row⟩ := List.mem_flatMap.mp hd
  obtain ⟨_, ha, eq⟩ := List.mem_map.mp row
  cases eq
  exact ⟨hf, ha⟩

/-- MOD-4 compares an alias with the locals of its own record, including
the type binders an interface introduction adds. -/
private theorem alias_shadow (aliases : Modules.mod4 pr p m = [])
    (hd : (f, d) ∈ moduleDecls p m) (hx : x ∈ d.localDecls)
    (sort : x.sort = .typeParam) (domain : x.domain = some .typeName)
    {a : Modules.AliasView} (ha : a ∈ (p.view f).aliases) (name : a.name = x.name)
    {t : Modules.Target} (target : Modules.aliasTarget p m f a = .target t)
    (dom : t.domains.contains .typeName = true) : False := by
  obtain ⟨hf, hdv⟩ := record_of_decl hd
  rw [← PartTypes.indexed_snd (p.view f).aliases] at ha
  obtain ⟨⟨i, a'⟩, hi, eq⟩ := List.mem_map.mp ha
  dsimp only at eq
  subst a
  unfold Modules.mod4 at aliases
  have row := List.flatMap_eq_nil_iff.mp aliases f hf
  have one := List.filterMap_eq_nil_iff.mp row (i, a') hi
  simp only [target] at one
  have coll := Option.map_eq_none_iff.mp one
  have hloc : (x.name, Modules.Domain.typeName) ∈ (p.view f).locals := by
    unfold Modules.RecordView.locals
    refine List.mem_flatMap.mpr ⟨d, hdv, List.mem_filterMap.mpr ⟨x, hx, ?_⟩⟩
    rw [domain, sort]
    rfl
  have any : ((p.view f).locals.any fun (n, k) => n == a'.name && t.domains.contains k) = true :=
    List.any_eq_true.mpr ⟨_, hloc, by simp [name, dom]⟩
  unfold Modules.aliasCollision at coll
  simp only [any, ↓reduceIte] at coll
  split at coll
  · cases coll
  split at coll
  · cases coll
  split at coll <;> cases coll

/-- TYPE-6 condition 5 is reached for every accepted type parameter. -/
private theorem no_shadow {stmts : List Modules.StmtW} {inv : List DeclView}
    {all : List LocalDecl} {k : Nat} {l : LocalDecl}
    (h : localCondition pr l3 stmts inv all k l = none) (sort : l.sort = .typeParam) :
    shadowed stmts (all.eraseIdx k) inv false l = [] := by
  unfold localCondition at h
  dsimp only at h
  rw [sort] at h
  simp only [show (DeclSort.typeParam == DeclSort.result) = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  assumption

/-- The inventory holds the visible group. The local check reads the
declaration record itself, even for the definition of a declared function. -/
private theorem decl_shadow (inventory : type6Inventory pr l3 p m = [])
    (hd : (f, d) ∈ moduleDecls p m) (hx : x ∈ d.localDecls) (sort : x.sort = .typeParam)
    {a : DeclView} (hv : a ∈ Modules.visibleDecls p m f) (name : a.name = x.name)
    {c : DeclClass} (hc : c ∈ kindClasses a.kind) (group : c ∈ [DeclClass.interface, .binding]) :
    False := by
  have inv : a ∈ (Modules.inventory p m).map (·.2) := by
    unfold Modules.visibleDecls at hv
    split at hv
    · rename_i hint
      refine List.mem_map.mpr ⟨(f, a), ?_, rfl⟩
      unfold Modules.inventory
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
        ⟨f, (record_of_decl hd).1, List.mem_map.mpr ⟨a, hv, rfl⟩⟩, ?_⟩
      simp only [Bool.and_eq_true] at hint
      simp [hint.1]
    · exact hv
  have faults : recordLocalFaults pr l3 ((Modules.inventory p m).map (·.2)) d = [] := by
    unfold type6Inventory at inventory
    dsimp only at inventory
    exact List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp inventory).2 (f, d) hd
  have hl : x.decl ∈ localsOf d := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [← PartTypes.indexed_snd (localsOf d)] at hl
  obtain ⟨⟨k, l⟩, hk, eq⟩ := List.mem_map.mp hl
  dsimp only at eq
  subst l
  unfold recordLocalFaults at faults
  dsimp only at faults
  have clean := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp faults).2 (k, x.decl) hk
  dsimp only at clean
  have lsort : x.decl.sort = .typeParam := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp, sort, localSort]
  have lname : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have lcls : x.decl.cls = .genericType := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp, sort, localClass]
  have live := no_shadow clean lsort
  have bad : (c, a.name) ∈ shadowed d.stmts ((localsOf d).eraseIdx k)
      ((Modules.inventory p m).map (·.2)) false x.decl := by
    unfold shadowed
    refine List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a, List.mem_filter.mpr ⟨inv, by simp [name, lname]⟩, ?_⟩)
    refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩
    rw [lcls]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at group
    rcases group with rfl | rfl <;> rfl
  rw [live] at bad
  cases bad

/-- The two roles cannot both succeed. A nonlocal type and a group would
have to come from one target. A local type parameter would shadow the
group's alias (MOD-4) or its module declaration (TYPE-6). -/
theorem type_not_group (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (hd : (f, d) ∈ moduleDecls p m) {v : Found}
    (get : lookup (NameScope.of pr l3 p m f d) (typeNameUse q pt s) = .ok v) :
    groupTarget (NameScope.of pr l3 p m f d) pt s q = none := by
  cases v with
  | target => exact PartTypes.ordinary_target get
  | «local» l =>
    obtain ⟨mem, allowed, spelling⟩ := Resolution.local_class get rfl
    change l ∈ localsOf d at mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    have sort : y.sort = .typeParam := by
      have c : localClass y.sort ∈ [DeclClass.genericType, .nominalType] := by
        cases hp : y.pos <;> simpa [Modules.LocalName.decl, hp, typeNameUse] using allowed
      cases h : y.sort <;> simp [h, localClass] at c <;> rfl
    have single : q.single? = some y.name := by
      cases hp : y.pos <;> simpa [Modules.LocalName.decl, hp, typeNameUse] using spelling
    unfold groupTarget
    split
    · rename_i r a c found
      obtain ⟨res, hc, adm⟩ := PartTypes.target_source rfl found
      have resolved : Modules.resolveName pr p m f .typeName y.name = some (.decl r a) := by
        simpa [PartTypes.resolved, groupUse, single, NameScope.of] using res
      exfalso
      unfold Modules.resolveName at resolved
      split at resolved
      · rename_i al hfind
        split at resolved
        · rename_i t ht
          split at resolved
          · rename_i hdom
            cases resolved
            have valid := src.genericParams (sc := NameScope.of pr l3 p m f d) hd
            have domain := (ModuleFields.local_binder_facts valid hy sort).1
            exact alias_shadow checks.aliases hd hy sort domain (List.mem_of_find?_eq_some hfind)
              (by simpa using List.find?_some hfind) ht hdom
          · cases resolved
        · cases resolved
      · split at resolved
        · rename_i a' hfind
          cases resolved
          have pred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at pred
          exact decl_shadow checks.inventory hd hy sort (List.mem_of_find?_eq_some hfind)
            pred.1 (c := c) hc adm
        · split at resolved <;> cases resolved
    · rfl

/-- TYPE-5 reports an interface or binding at the head of a written type.
The path's actual root and position supply MOD-5 coverage even when the
group lookup succeeds. -/
theorem group_head_reported (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (hd : (f, d) ∈ moduleDecls p m) {root k : Nat} {rest : TyW}
    (hw : d.constRoots[root]? = some (pt, .name q k :: rest, s)) (typeRoot : d.isTypeRoot root = true)
    {g : GroupTarget} (grp : groupTarget (NameScope.of pr l3 p m f d) pt s q = some g) :
    ∃ r, elabTy (NameScope.of pr l3 p m f d) pt s (.name q k :: rest) = .error (some r) := by
  obtain ⟨hf, mem⟩ := record_of_decl hd
  have access := Resolution.root_type_names checks hf (src.shape f d mem) (src.paths f d mem)
    hw (j := 0) rfl (.inr typeRoot)
  cases get : lookup (NameScope.of pr l3 p m f d) (typeNameUse q pt s) with
  | ok v =>
    rw [type_not_group src checks hd get] at grp
    cases grp
  | error miss =>
    rw [get] at access
    obtain ⟨r, hr⟩ := type_miss_reported (q := q) (pt := pt) (s := s) (miss := miss)
      (fun e => access (congrArg Except.error e))
    exact ⟨r, (elabTy_miss get).trans (by rw [hr])⟩

end RootNames

/-- GRAM-2 gives a const item and a binding no generic list. -/
theorem shape_generics {d : DeclView} (shaped : SourceRecord.shape d = true)
    (kind : d.kind = .constDecl ∨ d.kind = .binding) : d.header.generics = [] := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shaped
  rcases kind with k | k <;> simpa only [SourceRecord.genericHeader, k, List.isEmpty_iff] using shaped.1

/-- The ordinary types in the header are elaborated at the enclosing
declaration, field or member. A const declaration's type and a binding's
own application have no generic list from which to forward an interface. -/
private theorem header_checked {cx : TCtx} {w : TyW} {s : Site}
    (shaped : SourceRecord.shape cx.sc.d = true) (clean : TypingState.HeaderElabs cx)
    (mem : (none, w, s) ∈ cx.sc.d.constHeader) :
    cx.sc.d.header.generics = [] ∨ TypingState.NoReport cx none s w := by
  have fmt := shaped
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
  obtain ⟨_, _, _, _, const, binding, _⟩ := fmt
  simp only [DeclView.constHeader, DeclView.constHeaderPrefix, List.mem_append] at mem
  rcases mem with ((((b | param) | sig) | field) | ct)
  · obtain ⟨⟨q, xs⟩, h, _⟩ := List.mem_map.mp b
    have someB : cx.sc.d.bindsTo = some (q, xs) := by simpa using h
    rw [someB] at binding
    left
    apply shape_generics shaped
    right
    cases k : cx.sc.d.kind <;> rw [k] at binding <;> first | rfl | cases binding
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp param
    cases eq
    rcases List.mem_append.mp hx with hp | hr
    · exact .inr (clean.1 x hp)
    · exact .inr (clean.2.1 x hr)
  · obtain ⟨⟨site, a, result⟩, ha, eq⟩ := List.mem_map.mp sig
    cases eq
    exact .inr (clean.2.2.2 (site, a.ty)
      (List.mem_append_right _ (List.mem_map.mpr ⟨(site, a, result), ha, rfl⟩)))
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp field
    cases eq
    exact .inr (clean.2.2.1 x hx)
  · split at const
    · rename_i kind
      left
      apply shape_generics shaped
      left
      cases k : cx.sc.d.kind <;> rw [k] at kind <;> first | rfl | cases kind
    · rw [(Bool.and_eq_true_iff.mp const).1] at ct
      contradiction

/-- An interface head of a header type or a const formal's type would
either fail FN-3 for lack of an introduction, or produce the TYPE-5
report that `headerFaults` would emit at this root. -/
theorem header_not_interface {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
    {f : FileId} {d : DeclView} (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (hd : (f, d) ∈ moduleDecls p m) {root k : Nat} {s : Site} {q : Modules.Path} {rest : TyW}
    (hw : d.constRoots[root]? = some (none, .name q k :: rest, s))
    (typeRoot : d.isTypeRoot root = true) (other : ¬(root = 0 ∧ d.bindsTo.isSome = true))
    (mem : (none, WTok.name q k :: rest, s) ∈ d.constHeader ∨
      (s, WTok.name q k :: rest) ∈ headerTypeRoots d) :
    ∀ r i, groupTarget (NameScope.of pr l3 p m f d) none s q ≠ some (.iface r i) := by
  intro r i grp
  have clean := checks.declarations f d hd
  by_cases iface : d.kind = .interface
  · exact no_interface_head clean.arguments (.inr iface) hw other grp
  have elabs := headerElabs clean.typing
  have noReport : ∀ bad, elabTy (NameScope.of pr l3 p m f d) none s (.name q k :: rest) ≠
      .error (some bad) := by
    rcases mem with header | formal
    · rcases header_checked (src.shape f d (record_of_decl hd).2) elabs header with empty | ok
      · exact (no_interface_head clean.arguments (.inl empty) hw other grp).elim
      · exact ok
    · exact elabs.2.2.2 (s, .name q k :: rest) formal
  obtain ⟨bad, err⟩ := group_head_reported src checks hd hw typeRoot grp
  exact noReport bad err

/-! ## Bare construction heads

A member call has a nominal qualifier and may name an introduction.
A bare construction reads the constructor domain. Only a single name
can also name a constructor supplied separately by the prelude. -/

section Constructions

variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
  {r : Modules.DeclRef} {d : DeclView}

def ExtraConstructor (l3 : L3Params) (q : Modules.Path) : Prop :=
  ∃ n c, q.single? = some n ∧ (n, c) ∈ l3.prelExtra ∧ c.domain = .constructor ∧
    c.hasVariantOwner n = true

private theorem interface_target (grp : groupTarget sc pt s q = some (.iface r d)) :
    PartTypes.resolved sc q = some (.decl r d) ∧ d.kind = .interface := by
  unfold groupTarget at grp
  split at grp
  · rename_i ref a c found
    split at grp
    · cases grp
    split at grp
    · rename_i kind
      have iface : a.kind = .interface := by
        cases k : a.kind <;> rw [k] at kind <;> first | rfl | cases kind
      cases grp
      exact ⟨(PartTypes.target_source rfl found).1, iface⟩
    · cases grp
  · cases grp

private theorem qualified_construction {u : NameUse} (dom : u.domain = .constructor)
    (adm : u.admits = [.structCtor, .enumVariant]) (hs : u.path.single? = none)
    (res : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName u.path = some (.decl r d))
    (kind : d.kind = .interface) (access : lookup sc u ≠ .error .qualified) :
    lookup sc u = .error (.absent []) := by
  have fail : lookup sc u = .error (qualifiedMiss sc u) := by
    simp only [lookup, hs, dom, NameDomain.moduleDomains, List.filterMap_cons,
      List.filterMap_nil, res, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      targetClasses, kind, kindClasses, adm]
    rfl
  have either : qualifiedMiss sc u = .qualified ∨ qualifiedMiss sc u = .absent [] := by
    unfold qualifiedMiss
    split
    · exact .inl rfl
    have one : u.domain.qualifiedDomains u.admits = [.typeName] := by rw [dom, adm]; rfl
    rw [one]
    simp only [List.filterMap_cons, List.filterMap_nil, res, dom]
    cases h : (Modules.mod5Path sc.p sc.m sc.f .typeName u.path default).isSome
    · right
      simp [targetClasses, kind, kindClasses, DeclClass.domain, List.mergeSort]
    · exact .inl rfl
  rcases either with h | h
  · rw [h] at fail
    exact (access fail).elim
  · rw [fail, h]

private theorem single_construction {n : String} (hs : q.single? = some n)
    (res : Modules.resolveName sc.pr sc.p sc.m sc.f .typeName n = some (.decl r d))
    (kind : d.kind = .interface) (locals : sc.locals = localsOf sc.d)
    (only : ¬ ExtraConstructor sc.l3 q) :
    lookup sc (typeCalleeUse q pt none s) = .error (.absent []) := by
  have extra : (sc.l3.prelExtra.filter fun x => x.1 == n && x.2.domain == .constructor &&
      x.2.hasVariantOwner x.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have no : ¬(x.1 = n ∧ x.2.domain = .constructor ∧ x.2.hasVariantOwner x.1 = true) := by
      rintro ⟨eq, cls, owner⟩
      exact only ⟨x.1, x.2, by rw [eq, hs], hx, cls, owner⟩
    simpa [and_assoc] using no
  have fromModule : moduleCandidates sc .constructor n = [] := by
    simp only [moduleCandidates, NameDomain.moduleDomains, List.filterMap_cons,
      List.filterMap_nil, res, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      targetClasses, kind, kindClasses, extra]
    rfl
  have localFree (test : LocalDecl → Bool) :
      (sc.locals.filter fun l => l.name == n && l.cls.domain == .constructor && test l) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    rw [locals] at hl
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    cases hp : x.pos <;> cases k : x.sort <;>
      simp [Modules.LocalName.decl, hp, k, localClass, DeclClass.domain]
  have mine : (sc.locals.filter fun l => l.name == n && l.cls.domain == .constructor) = [] := by
    simpa using localFree (fun _ => true)
  simp only [lookup, typeCalleeUse, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    NameScope.candidates, localFree, fromModule, mine]
  simp [List.mergeSort]

/-- TYPE-6 condition 8 at a bare construction whose nominal name is an
interface. Retain the alternative of an independent prelude constructor
for a single spelling. Neither case adds a premise to argument expansion. -/
theorem interface_construction {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
    {f : FileId} {owner : DeclView} (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (hd : (f, owner) ∈ moduleDecls p m) {i : Nat} {c : Modules.CallW}
    (hc : (i, c) ∈ owner.writtenCalls) (written : c.bare.isEmpty = false)
    (bare : c.member = none)
    (grp : groupTarget (NameScope.of pr l3 p m f owner) (some i) c.site c.callee = some (.iface r d)) :
    ExtraConstructor l3 c.callee ∨
      ∀ cx : TCtx, cx.sc = NameScope.of pr l3 p m f owner → ∀ st : TState,
        let bad := type6Rej 8 c.site
          [c.callee.text, "construction type name", "struct constructor", "enum variant"]
        ((resolveCallee cx (some i) c).run st).2.staged = st.staged ++ [(.resolution, bad)] ∧
          (Modules.Stage.resolution, bad) ∈ ((callTy cx (some i) c).run st).2.staged := by
  by_cases extra : ExtraConstructor l3 c.callee
  · exact .inl extra
  right
  obtain ⟨hf, mem⟩ := record_of_decl hd
  have fmt := src.shape f owner mem
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
  have call := List.all_eq_true.mp fmt.2.2.2.2.2.2.2.2.1 (i, c) hc
  have path : SourceRecord.typePath c.callee = true := by
    simp only [written, Bool.false_eq_true, Bool.and_eq_true, and_assoc] at call
    exact call.1
  have access := Resolution.constructor_access checks hf (src.paths f owner mem) hc path
  obtain ⟨res, kind⟩ := interface_target grp
  have miss : lookup (NameScope.of pr l3 p m f owner) (typeCalleeUse c.callee (some i) none c.site)
      = .error (.absent []) := by
    cases hs : c.callee.single? with
    | none =>
      simp only [PartTypes.resolved, hs] at res
      exact qualified_construction rfl rfl hs res kind access
    | some name =>
      simp only [PartTypes.resolved, hs] at res
      exact single_construction hs res kind rfl extra
  intro cx eq st
  apply TypingState.constructionMiss (miss := .absent []) (Bool.and_eq_true_iff.mp path).2
  · rw [eq, bare, typeCallee, miss]
  · rw [bare]
    rfl

end Constructions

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

namespace L3
open Modules (Params ModId FileId DeclView Site TyW WTok)

/-- Use the original inventory, the argument checks of that program and
the shape of its own files to recover the written expansions. -/
theorem ModulesPass.expansionWitnesses {pr : Params} {l3 : L3Params} {sel p u}
    (pass : ModulesPass pr l3 sel p u) (expand : ArgumentExpansionExists)
    (resolution : ModuleResolutionSources) {m : ModId} (hm : m ∈ p.unitModules)
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ExpansionWitnesses (NameScope.of pr l3 p m f d) := by
  have checks := argumentsPass_of_sources moduleReportSources resolution pass
  exact expand pr l3 p m hm (checks m hm).1 f d hd checks pass.source.shape

/-- Reattach the trailing tokens when exhibiting the actual application.
The head ordinal counts the entire prefix, including earlier siblings. -/
theorem headItems_of_root (heads : ParameterHeadExpansions)
    {pr : Params} {l3 : L3Params} {sel p u} (pass : ModulesPass pr l3 sel p u)
    {m : ModId} (hm : m ∈ p.unitModules) {f : FileId} {d : DeclView}
    (hd : (f, d) ∈ moduleDecls p m) {root : Nat} {pt : Point} {w : TyW} {s : Site}
    (hw : d.constRoots[root]? = some (pt, w, s)) :
    HeadItems (NameScope.of pr l3 p m f d) pt s w := by
  intro pre q k rest post items split free take guard
  have count := taken_count take
  have flat := Selection.partition_items take
  rw [List.append_nil] at flat
  apply heads pr l3 sel p u pass m hm f d hd root pre.length pt s q items
  · refine ⟨w, pre, rest ++ post, post, hw, rfl, ?_, .inr ⟨rfl, ?_, .inr free⟩⟩
    · rw [count]
      have longer := takeItems_append take post
      rw [List.nil_append] at longer
      exact takeItems_mono longer (by rw [List.length_append]; omega)
    · rw [count, split, List.append_assoc, List.cons_append]
  · rw [count, flat]
    exact guard

/-- The reader of the enclosing application may have consumed trailing
tokens after this item. Determinism identifies the selected list. -/
theorem ItemsAt.expands {sc : NameScope} {pt : Point} {s : Site} {k : Nat} {rest tail : TyW}
    {items : List TyW} (h : ItemsAt sc pt s k rest)
    (take : takeItems (rest.length + 1) k rest = some (items, tail)) :
    ∃ ys, Expands sc pt s items ys := by
  obtain ⟨ws, after, ys, read, exp⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (takeItems_unique read take)
  exact ⟨ys, exp⟩

/-! ## Selecting an application in a complete root -/

section

variable {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {ws : List TyW}
  {xs : List Argument}

/-- The outer type name may be an interface even though a nested
interface application belongs to the enclosing argument list. -/
def RootItems (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∀ pre tok k rest, w = pre ++ tok :: rest →
    (ApplicationToken sc pt s k tok ∨ (pre = [] ∧ ∃ q, tok = .name q k)) →
      ItemsAt sc pt s k rest

theorem RootItems.of_item (exp : Expands sc pt s [w] xs) (heads : HeadItems sc pt s w)
    (complete : SourceRecord.arguments 1 w = true)
    (outer : ∀ q n ts, w = .name q n :: ts →
      ∀ r i, groupTarget sc pt s q ≠ some (.iface r i)) :
    RootItems sc pt s w := by
  intro pre tok k rest eq hit
  refine items_at_head ([w].flatten.length + 1) exp (by simpa using heads)
    (by simpa using complete) (Nat.lt_succ_self _) pre tok k rest (by simpa using eq) ?_
  rcases hit with app | ⟨rfl, q, rfl⟩
  · exact app
  · exact .typeName q (outer q k rest eq)

/-- A stored list supplies its own derivation at the synthetic head.
For later tokens only the first token of the original stream is skipped. -/
theorem RootItems.of_list {tok : WTok} (exp : Expands sc pt s ws xs)
    (heads : HeadItems sc pt s (tok :: w))
    (each : ∀ v ∈ ws, SourceRecord.arguments 1 v = true)
    (read : takeItems (w.length + 1) (itemWidth tok) w = some (ws, [])) :
    RootItems sc pt s (tok :: w) := by
  intro pre t k rest eq hit
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨ht, hr⟩ := eq
    subst t
    subst rest
    have width : itemWidth tok = k := by
      rcases hit with h | ⟨_, q, eq⟩
      · cases h <;> simp [itemWidth]
      · rw [eq]; rfl
    rw [width] at read
    exact ⟨ws, [], xs, read, exp⟩
  | cons a pre =>
    have flat := Selection.partition_items read
    rw [List.append_nil] at flat
    simp only [List.cons_append, List.cons.injEq] at eq
    exact items_at_head (ws.flatten.length + 1) exp (by rw [flat]; exact heads.tail)
      each (Nat.lt_succ_self _) pre t k rest (flat.trans eq.2)
      (hit.resolve_right (by rintro ⟨h, _⟩; cases h))

/-- Source shape leaves a destructuring head with zero arguments. The
same case handles a literal suffix consisting of a single type name. -/
theorem RootItems.leaf {tok : WTok} (heads : HeadItems sc pt s [tok])
    (width : itemWidth tok = 0) : RootItems sc pt s [tok] :=
  .of_list (.nil _ _ _) heads (by simp) (by simp [width, takeItems_zero])

theorem RootItems.literal {text : String} (heads : HeadItems sc pt s w)
    (shape : SourceRecord.literal text w = true) : RootItems sc pt s w := by
  unfold SourceRecord.literal at shape
  split at shape
  · intro pre t k rest eq
    cases pre <;> simp at eq
  · exact .leaf heads rfl
  · exact .leaf heads rfl
  · cases shape

/-- The declaration stores a binding's root at its declaration span.
The judgment of the binding itself uses the argument span. -/
theorem ExpansionWitnesses.binding_at_root (e : ExpansionWitnesses sc) {q : Modules.Path}
    (bind : sc.d.bindsTo = some (q, ws)) : ∃ ys, Expands sc none sc.d.site ws ys := by
  obtain ⟨_, ys, _, exp⟩ := e.binding q ws bind
  exact ⟨ys, expansion_at exp _⟩

theorem ConstApplication.expand_of_roots {root head : Nat} {dom : Modules.Domain} {q : Modules.Path}
    (app : ConstApplication sc root head pt s dom q ws)
    (roots : ∀ ts, sc.d.constRoots[root]? = some (pt, ts, s) → RootItems sc pt s ts) :
    ∃ ys, Expands sc pt s ws ys := by
  obtain ⟨ts, pre, rest, tail, hw, rfl, read, hit⟩ := app
  rcases hit with ⟨_, eq⟩ | ⟨_, eq, free⟩
  · exact (roots ts hw pre _ _ rest eq (.inl (.callable q))).expands read
  · refine (roots ts hw pre _ _ rest eq ?_).expands read
    rcases free with zero | hg
    · exact .inr ⟨List.length_eq_zero_iff.mp zero, q, rfl⟩
    · exact .inl (.typeName q (by intro r i; simp [hg]))

end

end L3

end Kernel
