import Whitefoot.TypeProof.ConstApplications
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ArgumentWitnesses
import Whitefoot.TypeProof.ApplicationChecks
import Whitefoot.TypeProof.ApplicationItems
import Whitefoot.TypeProof.WrittenUses
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleInputCompose
import Whitefoot.TypeProof.ModuleVerdicts
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.Names
import Whitefoot.TypeProof.RootFields

/-! # Complete expansion of const applications (L3, piece 14.4.2, #1383)

`constApplicationExpansions_of` derives `ConstApplicationExpansions` from
the expansion of the written items (`ArgumentExpansionExists`) and of the
items written on a head whose expansion reads none of them
(`ParameterHeadExpansions`). The name resolution the argument checks
need is `moduleResolutionSources_of_inventory`.
`constApplicationExpansions_of_checks` takes both premises from the
binding cycle and application report checks.

Each const root is a written type, a binding's interface application, an
initializer's construction, a call's explicit or construction list, a
destructuring, a binding entry or a literal suffix. A head inside a root
is found again in the derivation of the root's expansion. The source
shape gives every item complete boundaries. -/

namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Site TyW WTok)
open ArgumentExpansion.Prefix (children)

/-! ## Item boundaries

`SourceRecord.arguments n ts` counts `n` complete items in `ts`, and
`SourceRecord.shape` requires it of every list of written arguments.
`ArgumentExpansion.Prefix` splits and replays such a stream. -/

theorem children_fn (q : Modules.Path) (k : Nat) : children (.fnArg q k) = k := Nat.zero_add k

/-- A complete item reads its own children to the end. -/
theorem own_items {tok : WTok} {r : TyW} (h : SourceRecord.arguments 1 (tok :: r) = true) :
    ∃ its, takeItems (r.length + 1) (children tok) r = some (its, []) ∧
      ∀ v ∈ its, SourceRecord.arguments 1 v = true := by
  rw [ArgumentExpansion.Prefix.head tok r 0, Bool.and_eq_true] at h
  obtain ⟨its, rest, take, _, _, done, each⟩ :=
    ArgumentExpansion.Prefix.split (m := 0) (n := children tok) h.2 (Nat.lt_succ_self r.length)
  have empty : rest = [] := by simpa [SourceRecord.arguments] using done
  rw [empty] at take
  exact ⟨its, take, each⟩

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

/-- Only ask for the children of an atom in the selected token stream.
The prefix and suffix put that atom back at its original root and offset. -/
def HeadItems (sc : NameScope) (pt : Point) (s : Site) (ts : TyW) : Prop :=
  ∀ pre q k rest post items, ts = pre ++ (WTok.name q k :: rest) ++ post →
    groupTarget sc pt s q = none → takeItems (rest.length + 1) k rest = some (items, []) →
    (∃ t a, shapeTy sc pt s (.name q k :: rest) = .ok t ∧ (∀ d ts cs fs, t ≠ .named d ts cs fs) ∧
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
  ⟨[], rest, [], RootArguments.takeItems_zero _ _, .nil _ _ _⟩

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
          exact BindingProjection.take_more take _ (by rw [List.length_append]; omega)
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
        | callable => exact absurd read (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _)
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
        | fnArg q0 k0 a0 => exact absurd read (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _)
        | run =>
          rw [ArgumentExpansion.Prefix.head _ _ 0] at cw
          simp at cw
        | prim kw => simp [children, RootArguments.takeItems_zero] at take
        | const c => simp [children, RootArguments.takeItems_zero] at take
    | nominal sc pt s q0 n0 rest0 items0 d ts cs fs args _ take0 _ e0 ih0 =>
      intro heads complete short pre tok k rest h hit
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at heads h short
      have cw := complete _ (List.mem_singleton_self _)
      obtain ⟨its, take, each⟩ := own_items cw
      have take' : takeItems (rest0.length + 1) n0 rest0 = some (its, []) := take
      have same : its = items0 := (Prod.mk.inj (Option.some.inj (take'.symm.trans take0))).1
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
          obtain ⟨x, hx⟩ :=
            (ArgumentExpansion.qualified found (by rintro rfl; cases hw)).2 w hw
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
          simpa [children] using take
        have same : its = items0 := (Prod.mk.inj (Option.some.inj (take'.symm.trans take0))).1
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
          obtain ⟨x, hx⟩ := ArgumentExpansion.introduction_names found w hw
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
  simp only [hj, outside, grp, introductionFault, Bool.false_eq_true, ↓reduceIte] at one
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

section RootNames

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {f : FileId}
  {d : DeclView} {s : Site} {q : Modules.Path}

/-- The two roles cannot both succeed. A nonlocal type and a group would
have to come from one target. A local type parameter would shadow the
group's alias (MOD-4) or its module declaration (TYPE-6). -/
theorem type_not_group (checks : ModuleReports pr l3 p m) (hd : (f, d) ∈ moduleDecls p m)
    {v : Found} (get : lookup (NameScope.of pr l3 p m f d) (typeNameUse q none s) = .ok v) :
    groupTarget (NameScope.of pr l3 p m f d) none s q = none := by
  cases v with
  | target => exact PartTypes.ordinary_target get
  | «local» l => exact RootFields.no_group checks hd get

/-- TYPE-5 reports an interface or binding at the head of a written type.
The path's actual root and position supply MOD-5 coverage even when the
group lookup succeeds. -/
theorem group_head_reported (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (hd : (f, d) ∈ moduleDecls p m) {root k : Nat} {rest : TyW}
    (hw : d.constRoots[root]? = some (none, .name q k :: rest, s)) (typeRoot : d.isTypeRoot root = true)
    {g : GroupTarget} (grp : groupTarget (NameScope.of pr l3 p m f d) none s q = some g) :
    ∃ r, elabTy (NameScope.of pr l3 p m f d) none s (.name q k :: rest) = .error (some r) := by
  obtain ⟨hf, mem⟩ := ModuleInput.mem_moduleDecls hd
  have access := Resolution.root_type_names checks hf (src.shape f d mem) (src.paths f d mem)
    hw (j := 0) rfl (.inr typeRoot)
  cases get : lookup (NameScope.of pr l3 p m f d) (typeNameUse q none s) with
  | ok v =>
    rw [type_not_group checks hd get] at grp
    cases grp
  | error miss =>
    rw [get] at access
    cases hr : missRejection (typeNameUse q none s) miss with
    | none => exact (access (by rw [RootFields.miss_qualified hr])).elim
    | some r => exact ⟨r, (RootFields.head_miss get).trans (by rw [hr])⟩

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
  have noReport : ∀ bad, formTy (NameScope.of pr l3 p m f d) none s (.name q k :: rest) ≠
      .error (some bad) := by
    rcases mem with header | formal
    · rcases header_checked (src.shape f d (ModuleInput.mem_moduleDecls hd).2) elabs header with empty | ok
      · exact (no_interface_head clean.arguments (.inl empty) hw other grp).elim
      · exact ok
    · exact elabs.2.2.2 (s, .name q k :: rest) formal
  obtain ⟨bad, err⟩ := group_head_reported src checks hd hw typeRoot grp
  exact noReport bad (by simp only [formTy, err])

/-- Use the original inventory, the argument checks of that program and
the shape of its own files to recover the written expansions. -/
theorem ModulesPass.expansionWitnesses {pr : Params} {l3 : L3Params} {sel p u}
    (pass : ModulesPass pr l3 sel p u) (expand : ArgumentExpansionExists)
    {m : ModId} (hm : m ∈ p.unitModules)
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ExpansionWitnesses (NameScope.of pr l3 p m f d) := by
  have checks := argumentsPass_of_sources moduleReportSources
    (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce) pass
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
      exact BindingProjection.take_more take post (by rw [List.length_append]; omega)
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
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans take))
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
    (read : takeItems (w.length + 1) (children tok) w = some (ws, [])) :
    RootItems sc pt s (tok :: w) := by
  intro pre t k rest eq hit
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨ht, hr⟩ := eq
    subst t
    subst rest
    have width : children tok = k := by
      rcases hit with h | ⟨_, q, eq⟩
      · cases h <;> simp [children]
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
    (width : children tok = 0) : RootItems sc pt s [tok] :=
  .of_list (.nil _ _ _) heads (by simp) (by simp [width, RootArguments.takeItems_zero])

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

/-- A written type row. Its witness expands the referent list, which is
the row itself except for a run or the prelude `Run`. The outer type name
of the row itself is no interface. -/
theorem RootItems.of_written (exp : Expands sc pt s (referentItems sc pt s w) xs)
    (heads : HeadItems sc pt s w) (shape : ArgumentExpansion.TypeRowShape w)
    (outer : ∀ q n ts, w = .name q n :: ts → ∀ r i, groupTarget sc pt s q ≠ some (.iface r i)) :
    RootItems sc pt s w := by
  rcases shape with complete | ⟨ts, rfl, complete⟩
  · by_cases same : referentItems sc pt s w = [w]
    · rw [same] at exp
      exact .of_item exp heads complete outer
    cases w with
    | nil => simp [SourceRecord.arguments] at complete
    | cons tok rest =>
      cases tok
      case name q k =>
        rw [referentItems] at same
        split at same
        · rename_i dom cls get
          split at same
          · rename_i items take
            have eq : referentItems sc pt s (.name q k :: rest) = items := by
              simp [referentItems, get, take]
            rw [eq] at exp
            obtain ⟨its, own, each⟩ := own_items complete
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (own.symm.trans take))
            exact .of_list exp heads each own
          · exact (same rfl).elim
        · exact (same rfl).elim
      case run =>
        rw [ArgumentExpansion.Prefix.head _ _ 0] at complete
        simp at complete
      all_goals exact (same rfl).elim
  · have each : ∀ v ∈ [ts], SourceRecord.arguments 1 v = true := by simpa using complete
    have read : takeItems (ts.length + 1) (children .run) ts = some ([ts], []) := by
      simpa [children] using ArgumentExpansion.Prefix.whole each
    have exp' : Expands sc pt s [ts] xs := exp
    exact .of_list exp' heads each read

end

/-! ## Each root of a declaration -/

section Roots

variable {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Modules.Program}
  {u : Modules.BoundUnit} {m : ModId} {f : FileId} {d : DeclView}

/-- Every header type is written outside the statements. -/
theorem headerTypes_point {row : ConstRoot} (mem : row ∈ ArgumentExpansion.headerTypes d) :
    row.1 = none := by
  simp only [ArgumentExpansion.headerTypes, List.mem_append, List.mem_map] at mem
  rcases mem with (((⟨_, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩) | ⟨_, _, rfl⟩) | ct)
  · rfl
  · rfl
  · rfl
  · split at ct
    · cases ct
    · obtain rfl := List.mem_singleton.mp ct
      rfl

private theorem outside {i : Nat} (h : i ≠ 0 ∨ d.bindsTo = none) :
    ¬(i = 0 ∧ d.bindsTo.isSome = true) := by
  rintro ⟨rfl, b⟩
  rcases h with h | h
  · exact h rfl
  · simp [h] at b

/-- A binding entry is one complete item in its declaring record. -/
theorem entry_complete (shaped : SourceRecord.shape d = true) {e : Modules.BindEntry}
    (he : e ∈ d.entries) : SourceRecord.arguments 1 (entryItem e) = true := by
  have fmt := shaped
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
  obtain ⟨_, _, _, _, _, _, _, entries, _⟩ := fmt
  have ok := List.all_eq_true.mp entries e he
  simp only [Bool.and_eq_true] at ok
  have full := ArgumentExpansion.Prefix.complete (List.all_eq_true.mp ok.2)
  rw [List.length_append] at full
  rw [ArgumentExpansion.Prefix.entry_item shaped he]
  unfold entryStream
  rw [ArgumentExpansion.Prefix.head _ _ 0]
  simp only [ok.1.2, children, Nat.zero_add, full, Bool.true_and]

/-- At each const root of a declaration that passes the module checks, the
expansion of the root gives the items at each of its application heads. -/
theorem root_items (expand : ArgumentExpansionExists) (heads : ParameterHeadExpansions)
    (pass : ModulesPass pr l3 sel p u) (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    {root : Nat} {pt : Point} {w : TyW} {s : Site} (hw : d.constRoots[root]? = some (pt, w, s)) :
    RootItems (NameScope.of pr l3 p m f d) pt s w := by
  have wit := pass.expansionWitnesses expand hm hd
  have hs := headItems_of_root heads pass hm hd hw
  have shaped : SourceRecord.shape d = true := pass.source.shape f d (ModuleInput.mem_moduleDecls hd).2
  have checks : ModuleReports pr l3 p m := (moduleReportSources pr l3 sel p u pass m hm).2
  have mem := List.mem_of_getElem? hw
  simp only [DeclView.constRoots, List.mem_append] at mem
  rcases mem with ((header | app) | generic) | suffix
  · rw [ArgumentExpansion.header_eq, List.mem_append] at header
    rcases header with binding | ordinary
    · -- The interface application a binding declares, at root zero.
      obtain ⟨⟨q, xs⟩, hx, eq⟩ := List.mem_map.mp binding
      have bind : d.bindsTo = some (q, xs) := by simpa using hx
      simp only [appRoot, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      have role : ArgumentExpansion.Actuals d none d.site xs := .binding (.inl ⟨rfl, q, bind⟩)
      have each := role.complete shaped
      obtain ⟨ys, exp⟩ := wit.binding_at_root bind
      exact .of_list exp hs each (ArgumentExpansion.Prefix.whole each)
    · -- Parameter, result, signature, field and const declaration types.
      have point : pt = none := headerTypes_point ordinary
      subst point
      obtain ⟨written, rowShape⟩ := ArgumentExpansion.header_row shaped ordinary
      obtain ⟨i, hi, typeRoot, other⟩ := ArgumentExpansion.header_at ordinary
      obtain ⟨xs, exp, -, -⟩ := wit.written none s w (.inl written)
      refine .of_written exp hs rowShape ?_
      intro q n ts eq
      subst eq
      exact header_not_interface pass.source checks hd hi typeRoot (outside other)
        (.inl (by rw [ArgumentExpansion.header_eq]; exact List.mem_append_right _ ordinary))
  · simp only [DeclView.applicationRoots, List.mem_append] at app
    rcases app with (((init | call) | destr) | entry)
    · -- An initializer's construction.
      obtain ⟨c, hc, eq⟩ := List.mem_map.mp init
      simp only [appRoot, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      have each := (ArgumentExpansion.Actuals.initializer c hc).complete shaped
      obtain ⟨_, xs, _, exp⟩ := wit.initializer c hc
      exact .of_list exp hs each (ArgumentExpansion.Prefix.whole each)
    · -- The explicit and the construction list of a written call.
      obtain ⟨⟨i, c⟩, hc, inside⟩ := List.mem_flatMap.mp call
      try dsimp only at inside
      obtain ⟨⟨xs, targs⟩, ⟨ys, bare⟩⟩ := wit.call i c hc
      rcases List.mem_append.mp inside with explicit | construction
      · split at explicit <;> try contradiction
        have eq := List.mem_singleton.mp explicit
        simp only [appRoot, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        have each := (ArgumentExpansion.Actuals.call i c hc (.inr rfl)).complete shaped
        refine .of_list targs hs each ?_
        rw [children_fn]
        exact ArgumentExpansion.Prefix.whole each
      · split at construction <;> try contradiction
        have eq := List.mem_singleton.mp construction
        simp only [appRoot, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        have each := (ArgumentExpansion.Actuals.call i c hc (.inl rfl)).complete shaped
        exact .of_list bare hs each (ArgumentExpansion.Prefix.whole each)
    · -- A destructuring head, which the source shape gives no arguments.
      obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp destr
      have fmt := shaped
      simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
      obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := fmt
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).2
      try dsimp only at hr
      split at hr <;> try contradiction
      rename_i q args _ _ _ _ eq
      have e := List.mem_singleton.mp hr
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [eq, Bool.and_eq_true, List.isEmpty_iff] at ok
      obtain rfl := ok.2
      simp only [List.length_nil, List.flatten_nil] at hs ⊢
      exact .leaf hs rfl
    · -- A binding entry, a written function item with its qualifier.
      obtain ⟨e, he, eq⟩ := List.mem_map.mp entry
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      obtain ⟨xs, exp, -, -⟩ := wit.written none e.site (entryItem e) (.inr ⟨rfl, e, he, rfl, rfl⟩)
      -- A shaped record's entry is its raw stream, its own referent.
      have stream := ArgumentExpansion.Prefix.entry_item shaped he
      rw [stream] at exp
      have exp' : Expands (NameScope.of pr l3 p m f d) none e.site [entryStream e] xs := exp
      have complete := entry_complete shaped he
      rw [stream] at complete
      refine .of_item exp' hs complete ?_
      intro q n ts eq
      simp at eq
  · -- A const formal's type.
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp generic
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    obtain ⟨i, hi, typeRoot, other⟩ := ArgumentExpansion.generic_at (d := d)
      (row := (none, g.ty, d.site)) (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have written : ((none : Point), g.ty, d.site) ∈ expansionItems d := by
      apply ArgumentExpansion.type_written
      simp only [DeclView.writtenTypes, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)))))
    obtain ⟨hmem, kind⟩ := List.mem_filter.mp hg
    have fmt := shaped
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
    have full := ArgumentExpansion.argument_of_type
      (Resolution.generic_const_ok (SourceRecord.generic_ok fmt.1 hmem) (eq_of_beq kind))
    obtain ⟨xs, exp, -, -⟩ := wit.written none d.site g.ty (.inl written)
    refine .of_written exp hs (.inl full) ?_
    intro q n ts eq
    rw [eq] at hi
    exact header_not_interface pass.source checks hd hi typeRoot (outside other)
      (.inr (by rw [← eq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)))
  · -- A literal suffix.
    obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp suffix
    obtain ⟨atom, ha, eq⟩ := List.mem_filterMap.mp hr
    have fmt := shaped
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
    obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := fmt
    have ok := List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).1 atom ha
    cases atom <;> try contradiction
    dsimp only at eq
    split at eq <;> cases eq
    change SourceRecord.literal _ _ = true at ok
    exact .literal hs ok

end Roots

end L3

open L3

/-- Every const application of a program that passes the module checks
has a complete expansion of its list. -/
theorem constApplicationExpansions_of (expand : ArgumentExpansionExists)
    (heads : ParameterHeadExpansions) : ConstApplicationExpansions := by
  intro pr l3 sel p u pass m hm f d hd
  dsimp only
  intro slot a _ _ pt s dom q items app
  exact app.expand_of_roots fun ts hw => root_items expand heads pass hm hd hw

/-- Both premises follow from the binding cycle and application report
checks, the premises of the written argument witnesses. -/
theorem constApplicationExpansions_of_checks (cycles : BindingCycleChecks)
    (reports : ApplicationReportChecks) : ConstApplicationExpansions :=
  constApplicationExpansions_of (argumentExpansionExists_of cycles reports)
    (parameterHeadExpansions_of cycles reports)

/-- The full reader returns that expansion, the only one the list has. -/
theorem constApplication_read (expand : ArgumentExpansionExists) (heads : ParameterHeadExpansions) :
    AtConstApplications fun sc _ pt s _ _ items =>
      ∃ xs, FullArguments.read sc pt s items = some xs ∧ Expands sc pt s items xs ∧
        ∀ ys, Expands sc pt s items ys → ys = xs := by
  intro pr l3 sel p u pass m hm f d hd
  dsimp only
  intro slot a hel origin pt s dom q items app
  obtain ⟨xs, exp⟩ := constApplicationExpansions_of expand heads pr l3 sel p u pass m hm f d hd
    slot a hel origin pt s dom q items app
  exact ⟨xs, (FullArguments.reads.exactly _ _ _ _ _).mpr exp, exp,
    fun ys other => expands_functional other exp⟩

theorem constApplicationExpansions : ConstApplicationExpansions :=
  constApplicationExpansions_of argumentExpansionExists parameterHeadExpansions

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.L3
export Kernel.L3.RootArguments (takeItems_zero)
end Kernel.L3
