import Whitefoot.TypeProof.RootFields
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.TypeProof.ApplicationItems
import Whitefoot.TypeProof.ArgumentScopes
import Whitefoot.TypeProof.SelectedCalls
import Whitefoot.TypeProof.WrittenConsts
import Whitefoot.TypeProof.ForwardedTokens

/-! # Where every const of a use comes from (#1553)

A const of an expanded argument sits at the top of a const position,
below nominal and function arguments, or is an operand of one that does.
Expansion gives a top const in three ways: a direct const item, which
`ConstApplicationFacts` and `ConstCoverage` make a written const of its
application; a forwarded parameter; and a const of a binding, read in the
binding's own record, which has no parameters. Each item of an expansion
lies in a root of its record, so a nested application is again an
application of that record. A member's signature is read in its interface
and substituted by the introduction's forwarding. -/

namespace Kernel
namespace L3
namespace Traced

open Modules (DeclView TyW WTok Site)

/-! ## Tops and operands -/

/-- A const at the top of a const position of an argument, below its
nominal and function arguments. -/
inductive Top : Argument → CArg → Prop where
  | self (c : CArg) : Top (.constant c) c
  | nominal (d) (xs : List Argument) (x : Argument) (c : CArg) : x ∈ xs → Top x c → Top (.nominal d xs) c
  | function (r) (xs : List Argument) (x : Argument) (c : CArg) : x ∈ xs → Top x c →
      Top (.function r xs) c

/-- A const and its operands, at any depth. -/
inductive Operand : CArg → CArg → Prop where
  | self (c : CArg) : Operand c c
  | left (o : String) (x y c : CArg) : Operand x c → Operand (.op o x y) c
  | right (o : String) (x y c : CArg) : Operand y c → Operand (.op o x y) c

theorem split_subterm {a b : Argument} (h : Subterm a b) :
    ∀ c, b = .constant c → ∃ t, Top a t ∧ Operand t c := by
  induction h with
  | self a =>
    intro c e
    subst e
    exact ⟨c, .self c, .self c⟩
  | nominal d xs x _ hx _ ih =>
    intro c e
    obtain ⟨t, ht, ho⟩ := ih c e
    exact ⟨t, .nominal d xs x t hx ht, ho⟩
  | function r xs x _ hx _ ih =>
    intro c e
    obtain ⟨t, ht, ho⟩ := ih c e
    exact ⟨t, .function r xs x t hx ht, ho⟩
  | left o x y _ _ ih =>
    intro c e
    obtain ⟨t, ht, ho⟩ := ih c e
    cases ht
    exact ⟨.op o x y, .self _, .left o x y c ho⟩
  | right o x y _ _ ih =>
    intro c e
    obtain ⟨t, ht, ho⟩ := ih c e
    cases ht
    exact ⟨.op o x y, .self _, .right o x y c ho⟩

theorem Operand.traced {sc : NameScope} {t c : CArg} (h : Operand t c) :
    ConstFrom sc t → ConstFrom sc c := by
  induction h with
  | self => exact id
  | left o x y c _ ih => exact fun f => ih (.left o x y f)
  | right o x y c _ ih => exact fun f => ih (.right o x y f)

theorem Operand.closed {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {t c : CArg}
    (h : Operand t c) : ClosedConst pr l3 p t → ClosedConst pr l3 p c := by
  induction h with
  | self => exact id
  | left o x y c _ ih => exact fun f => ih (.left o x y f)
  | right o x y c _ ih => exact fun f => ih (.right o x y f)

/-! ## Forwarded and substituted tops -/

theorem forwards_top {sc : NameScope} {gi : Nat} {g : Modules.Generic} {x : Argument} {t : CArg}
    (hx : x ∈ forwards sc gi g) (top : Top x t) : ∃ k, t = .param k := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    split at top
    · cases top
    · cases top
      exact ⟨_, rfl⟩
  · obtain ⟨⟨i, n⟩, _, he⟩ := List.mem_filterMap.mp hx
    change (if n.startsWith s!"#{gi}." then some (Argument.fnParam i) else none) = some x at he
    split at he
    · cases he
      cases top
    · contradiction

theorem forwards_params {sc : NameScope} {gi : Nat} {g : Modules.Generic} {c : CArg}
    (hc : c ∈ constants (forwards sc gi g)) : ∃ k, c = .param k := by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hc
  cases x <;> simp at he
  subst he
  exact forwards_top hx (.self _)

theorem getD_param {ρ : List CArg} (h : ∀ c ∈ ρ, ∃ j, c = .param j) :
    ∀ (k : Nat) (dflt : CArg), (∃ j, dflt = .param j) → ∃ j, ρ.getD k dflt = .param j := by
  induction ρ with
  | nil => intro k dflt hd; simpa using hd
  | cons c ρ ih =>
    intro k dflt hd
    cases k with
    | zero => simpa using h c List.mem_cons_self
    | succ k => simpa using ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) k dflt hd

/-- A parameter substituted by a forwarding is a parameter. -/
theorem param_forwarded {sc : NameScope} {gi : Nat} {g : Modules.Generic} (k : Nat) :
    ∃ j, (CArg.param k).subst (constants (forwards sc gi g)) = .param j :=
  getD_param (fun _ hc => forwards_params hc) k (.param k) ⟨k, rfl⟩

theorem substitute_top {xs : List Argument} {a : Argument} {t : CArg} (top : Top a t) :
    ∀ b, substitute xs b = some a →
      (∃ t', Top b t' ∧ t = t'.subst (constants xs)) ∨ ∃ y ∈ xs, Top y t := by
  induction top with
  | self c =>
    intro b h
    cases b with
    | typeParam j =>
      simp only [substitute, actual] at h
      exact .inr ⟨_, (List.mem_filter.mp (List.mem_of_getElem? h)).1, .self c⟩
    | fnParam j =>
      simp only [substitute, actual] at h
      exact .inr ⟨_, (List.mem_filter.mp (List.mem_of_getElem? h)).1, .self c⟩
    | constant c' =>
      simp only [substitute, Option.some.injEq, Argument.constant.injEq] at h
      exact .inl ⟨c', .self c', h.symm⟩
    | nominal d ys =>
      rw [substitute] at h
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e
    | function r ys =>
      rw [substitute] at h
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e
    | _ => simp [substitute] at h
  | nominal d ys x c hx top ih =>
    intro b h
    cases b with
    | typeParam j =>
      simp only [substitute, actual] at h
      exact .inr ⟨_, (List.mem_filter.mp (List.mem_of_getElem? h)).1, .nominal d ys x c hx top⟩
    | fnParam j =>
      simp only [substitute, actual] at h
      exact .inr ⟨_, (List.mem_filter.mp (List.mem_of_getElem? h)).1, .nominal d ys x c hx top⟩
    | nominal d' zs =>
      rw [substitute] at h
      obtain ⟨ys', hs, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨z, hz, ez⟩ := subst_member hs hx
      rcases ih z ez with ⟨t', ht', eq⟩ | other
      · exact .inl ⟨t', .nominal _ zs z t' hz ht', eq⟩
      · exact .inr other
    | function r zs =>
      rw [substitute] at h
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e
    | _ => simp [substitute] at h
  | function r ys x c hx top ih =>
    intro b h
    cases b with
    | typeParam j =>
      simp only [substitute, actual] at h
      exact .inr ⟨_, (List.mem_filter.mp (List.mem_of_getElem? h)).1, .function r ys x c hx top⟩
    | fnParam j =>
      simp only [substitute, actual] at h
      exact .inr ⟨_, (List.mem_filter.mp (List.mem_of_getElem? h)).1, .function r ys x c hx top⟩
    | function r' zs =>
      rw [substitute] at h
      obtain ⟨ys', hs, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨z, hz, ez⟩ := subst_member hs hx
      rcases ih z ez with ⟨t', ht', eq⟩ | other
      · exact .inl ⟨t', .function _ zs z t' hz ht', eq⟩
      · exact .inr other
    | nominal d zs =>
      rw [substitute] at h
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e
    | _ => simp [substitute] at h

theorem atom_top {ty : Ty} {a : Argument} {t : CArg} (notNamed : ∀ d ts cs fgs fas, ty ≠ .named d ts cs fgs fas)
    (part : typePart a = some ty) (top : Top a t) : False := by
  cases top with
  | self => simp [typePart] at part
  | nominal d xs _ _ _ _ =>
    simp only [typePart, Option.some.injEq] at part
    exact notNamed _ _ _ part.symm
  | function => simp [typePart] at part

/-! ## Reading prefix items

`SourceRecord.arguments n` accepts exactly the token lists that hold `n`
prefix-encoded items, and `takeItems` reads those items back. -/

/-- The item count `takeItems` reads after a token. -/
def innerOf : WTok → Nat
  | .name _ k => k
  | .fnArg _ k a => a + k
  | .run => 1
  | _ => 0

theorem take_cons (f n : Nat) (tok : WTok) (ts : TyW) :
    takeItems (f + 1) (n + 1) (tok :: ts) =
      match takeItems f (innerOf tok) ts with
      | none => none
      | some (subs, r) =>
        match takeItems f n r with
        | none => none
        | some (more, r') => some ((tok :: subs.flatten) :: more, r') := by
  cases tok <;> rfl

theorem take_succ {f n : Nat} {ts : TyW} {ws : List TyW} {r : TyW}
    (h : takeItems f n ts = some (ws, r)) : takeItems (f + 1) n ts = some (ws, r) := by
  induction f generalizing n ts ws r with
  | zero =>
    cases n <;> simp [takeItems] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [takeItems]
  | succ f ih =>
    cases n with
    | zero =>
      simp [takeItems] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [takeItems]
    | succ n =>
      cases ts with
      | nil => cases h
      | cons tok ts =>
        rw [take_cons] at h ⊢
        split at h
        · contradiction
        next subs mid hsubs =>
          split at h
          · contradiction
          next more r' hmore =>
            cases h
            simp only [ih hsubs, ih hmore]

theorem take_add {a b f : Nat} {xs : TyW} {ws : List TyW} {r : TyW}
    (h : takeItems f (a + b) xs = some (ws, r)) :
    ∃ ws1 mid ws2, takeItems f a xs = some (ws1, mid) ∧ takeItems f b mid = some (ws2, r) ∧
      ws = ws1 ++ ws2 := by
  induction a generalizing f xs ws r with
  | zero => exact ⟨[], xs, ws, by simp [takeItems], by simpa using h, rfl⟩
  | succ a ih =>
    rw [Nat.add_right_comm] at h
    cases f with
    | zero => simp [takeItems] at h
    | succ f =>
      cases xs with
      | nil => simp [takeItems] at h
      | cons tok xs =>
        rw [take_cons] at h
        split at h
        · contradiction
        next subs mid0 hsubs =>
          split at h
          · contradiction
          next more r' hmore =>
            cases h
            obtain ⟨m1, mid, m2, h1, h2, rfl⟩ := ih hmore
            refine ⟨(tok :: subs.flatten) :: m1, mid, m2, ?_, take_succ h2, rfl⟩
            rw [take_cons, hsubs]
            simp only [h1]

theorem take_args : ∀ (ts : TyW) (n : Nat), SourceRecord.arguments n ts = true →
    ∃ ws, takeItems (ts.length + 1) n ts = some (ws, []) ∧ ws.flatten = ts := by
  intro ts
  induction ts with
  | nil =>
    intro n h
    cases n with
    | zero => exact ⟨[], by simp [takeItems], rfl⟩
    | succ n => simp [SourceRecord.arguments] at h
  | cons t ts ih =>
    intro n h
    cases n with
    | zero => simp [SourceRecord.arguments] at h
    | succ n =>
      have next : SourceRecord.arguments (innerOf t + n) ts = true := by
        rw [Nat.add_comm]
        cases t with
        | prim kw =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at h
          exact h.2
        | name q k =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at h
          exact h.2
        | fnArg q k a =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at h
          exact h.2
        | const c =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at h
          exact h.2
        | run => simp [SourceRecord.arguments] at h
      obtain ⟨ws, take, flat⟩ := ih _ next
      obtain ⟨subs, mid, more, h1, h2, rfl⟩ := take_add take
      refine ⟨(t :: subs.flatten) :: more, ?_, ?_⟩
      · rw [List.length_cons, take_cons, h1]
        simp only [h2]
      · rw [← flat]
        simp [List.flatten_append]

theorem take_items : ∀ (ws : List TyW), (∀ w ∈ ws, SourceRecord.arguments 1 w = true) →
    takeItems (ws.flatten.length + 1) ws.length ws.flatten = some (ws, []) := by
  intro ws
  induction ws with
  | nil => intro _; simp [takeItems]
  | cons w ws ih =>
    intro h
    have rest := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hw := h w List.mem_cons_self
    cases w with
    | nil => simp [SourceRecord.arguments] at hw
    | cons t wt =>
      have inner : SourceRecord.arguments (innerOf t) wt = true := by
        cases t <;>
          simp only [SourceRecord.arguments, Bool.and_eq_true, innerOf, Nat.zero_add, Bool.false_eq_true] at hw ⊢ <;>
          exact hw.2
      obtain ⟨subs, take, flat⟩ := take_args wt _ inner
      have first := BindingProjection.take_more take ws.flatten
        (more := (wt ++ ws.flatten).length + 1) (by simp only [List.length_append]; omega)
      have others := BindingProjection.take_more rest []
        (more := (wt ++ ws.flatten).length + 1) (by simp only [List.length_append]; omega)
      rw [List.nil_append] at first
      rw [List.append_nil, List.append_nil] at others
      show takeItems ((t :: (wt ++ ws.flatten)).length + 1) (ws.length + 1) (t :: (wt ++ ws.flatten)) =
        some ((t :: wt) :: ws, [])
      rw [List.length_cons, take_cons, first]
      simp only [others, flat]

theorem items_args {xs : List TyW} (h : SourceRecord.items xs = true) :
    ∀ w ∈ xs, SourceRecord.arguments 1 w = true :=
  List.all_eq_true.mp h

/-! ## Where an item of an expansion sits -/

/-- An item at a position of an application of `sc` at `pt`. -/
def AppItem (sc : NameScope) (pt : Point) (w : TyW) : Prop :=
  ∃ (root head : Nat) (s : Site) (dom : Modules.Domain) (q : Modules.Path) (items : List TyW) (i : Nat),
    ConstApplication sc root head pt s dom q items ∧ items[i]? = some w

/-- An item whose tokens lie together in a root written at `pt`. -/
def Placed (sc : NameScope) (pt : Point) (w : TyW) : Prop :=
  ∃ (root : Nat) (ws : TyW) (s : Site) (pre tail : TyW),
    sc.d.constRoots[root]? = some (pt, ws, s) ∧ ws = pre ++ w ++ tail

/-- A const item of a record with parameters that elaborates only to a
parameter: a qualifier's name of a binder its introduction declares. -/
def ParamItem (sc : NameScope) (pt : Point) (w : TyW) : Prop :=
  sc.d.header.generics ≠ [] ∧ ∃ c, w = [.const c] ∧
    ∀ s a, elabConst sc pt s c = .ok a → ∃ k, a = .param k

/-- Where a written item of an expansion sits: at an application's
position; in a root, when it is no const item; a bare name, which has no
items of its own; or a qualifier's name of a const binder. -/
def Seat (sc : NameScope) (pt : Point) (w : TyW) : Prop :=
  AppItem sc pt w ∨ ((w ≠ [] → Placed sc pt w) ∧ ∀ c, w ≠ [.const c]) ∨ (∃ q, w = [.name q 0]) ∨
    ParamItem sc pt w

def Seats (sc : NameScope) (pt : Point) (ws : List TyW) : Prop := ∀ w ∈ ws, Seat sc pt w

variable {sc : NameScope} {pt : Point} {s : Site}

theorem AppItem.placed {w : TyW} (h : AppItem sc pt w) : Placed sc pt w := by
  obtain ⟨root, head, s, dom, q, items, i, ⟨w0, pre, rest, tail, hr, _, take, form⟩, hi⟩ := h
  have parts := Selection.partition_items take
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hi)
  obtain ⟨tok, rfl⟩ : ∃ tok, w0 = pre ++ tok :: rest := by
    rcases form with ⟨_, e⟩ | ⟨_, e, _⟩
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  refine ⟨root, _, s, pre ++ tok :: xs.flatten, ys.flatten ++ tail, hr, ?_⟩
  rw [← parts]
  simp [List.flatten_append]

theorem app_seats {root head : Nat} {dom : Modules.Domain} {q : Modules.Path}
    {items : List TyW} (app : ConstApplication sc root head pt s dom q items) : Seats sc pt items := by
  intro w hw
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
  exact .inl ⟨root, head, s, dom, q, items, i, app, hi⟩

theorem nested_nominal {q : Modules.Path} {n : Nat} {rest : TyW} {items : List TyW}
    (placed : Placed sc pt (.name q n :: rest)) (plain : groupTarget sc pt s q = none)
    (take : takeItems (rest.length + 1) n rest = some (items, [])) : Seats sc pt items := by
  obtain ⟨root, ws, s0, pre, tail, hr, rfl⟩ := placed
  have count := taken_count take
  have more := BindingProjection.take_more take tail (more := (rest ++ tail).length + 1)
    (by simp only [List.length_append]; omega)
  rw [List.nil_append] at more
  have plain' : groupTarget sc pt s0 q = none := by
    rw [group_site] at plain ⊢
    exact plain
  have app : ConstApplication sc root pre.length pt s0 .typeName q items := by
    refine ⟨_, pre, rest ++ tail, tail, hr, rfl, by rw [count]; exact more, .inr ⟨rfl, ?_, .inr plain'⟩⟩
    rw [count]
    simp
  exact app_seats app

theorem nested_function {q : Modules.Path} {n : Nat} {rest : TyW} {items : List TyW}
    (placed : Placed sc pt (.fnArg q n :: rest))
    (take : takeItems (rest.length + 1) n rest = some (items, [])) : Seats sc pt items := by
  obtain ⟨root, ws, s0, pre, tail, hr, rfl⟩ := placed
  have count := taken_count take
  have more := BindingProjection.take_more take tail (more := (rest ++ tail).length + 1)
    (by simp only [List.length_append]; omega)
  rw [List.nil_append] at more
  have app : ConstApplication sc root pre.length pt s0 .callable q items := by
    refine ⟨_, pre, rest ++ tail, tail, hr, rfl, by rw [count]; exact more, .inl ⟨rfl, ?_⟩⟩
    rw [count]
    simp
  exact app_seats app

theorem nominal_seats {q : Modules.Path} {n : Nat} {rest : TyW} {items : List TyW}
    (seat : Seat sc pt (.name q n :: rest)) (plain : groupTarget sc pt s q = none)
    (take : takeItems (rest.length + 1) n rest = some (items, [])) : Seats sc pt items := by
  rcases seat with app | ⟨placed, _⟩ | ⟨q', e⟩ | ⟨_, c, e, _⟩
  · exact nested_nominal app.placed plain take
  · exact nested_nominal (placed (by simp)) plain take
  · simp only [List.cons.injEq, WTok.name.injEq] at e
    obtain ⟨⟨_, rfl⟩, rfl⟩ := e
    obtain rfl : items = [] := List.eq_nil_of_length_eq_zero (taken_count take)
    intro w hw
    cases hw
  · simp at e

theorem function_seats {q : Modules.Path} {n : Nat} {rest : TyW} {items : List TyW}
    (seat : Seat sc pt (.fnArg q n :: rest))
    (take : takeItems (rest.length + 1) n rest = some (items, [])) : Seats sc pt items := by
  rcases seat with app | ⟨placed, _⟩ | ⟨q', e⟩ | ⟨_, c, e, _⟩
  · exact nested_function app.placed take
  · exact nested_function (placed (by simp)) take
  · simp at e
  · simp at e

/-! ## Scopes whose consts are traced -/

/-- What a scope's consts must satisfy, and the sources that give it. -/
structure Admits (base sc : NameScope) (P : CArg → Prop) : Prop where
  record : Scope.RecordAt base sc
  written : ∀ slot ty a, WrittenConst sc slot ty →
    elabConst slot.source slot.point slot.sites.argument slot.value = .ok a → P a
  closed : ∀ c, ClosedConst base.pr base.l3 base.p c → P c
  params : sc.d.header.generics = [] ∨ ∀ k, P (.param k)

/-- The declaration facts and the coverage of every record of the unit. -/
def Good (base : NameScope) : Prop :=
  ∀ x, Scope.RecordAt base x → ConstApplicationFacts x ∧ ∃ errors, ConstCoverage x errors

/-- A direct const item of an application is a written const of it. -/
theorem direct_written {errors : List Staged} (facts : ConstApplicationFacts sc)
    (cov : ConstCoverage sc errors) {root head : Nat} {s0 : Site} {dom : Modules.Domain}
    {q : Modules.Path} {items : List TyW}
    (app : ConstApplication sc root head pt s0 dom q items) {i : Nat} {c : Modules.ConstW}
    (hi : items[i]? = some [.const c]) {x : CArg} (ok : elabConst sc pt s c = .ok x) :
    ∃ slot ty, WrittenConst sc slot ty ∧
      elabConst slot.source slot.point slot.sites.argument slot.value = .ok x := by
  obtain ⟨a, mem, hr, hh, hv, hs, hp⟩ := app.direct_slot hi
  have hel : elabConst a.source a.point a.sites.argument a.value = .ok x := by
    rw [hs, hp, hv]
    exact elabConst_at_site ok _
  have app' : ConstApplication sc a.root a.head pt s0 dom q items := by
    rw [hr, hh]
    exact app
  obtain ⟨agree, inputs, ⟨xs, e⟩, receives⟩ := facts a x hel (.inl mem) pt s0 dom q items app'
  obtain ⟨ty, hty⟩ := receives mem
  obtain ⟨_, _, cover⟩ := cov
  obtain ⟨_, recv, expand⟩ := cover a.root a.head pt s0 dom q items app'
  have hrecv : a.receiver = some ty := (recv agree a mem rfl rfl ty).mpr hty
  obtain ⟨_, _, third⟩ := expand inputs xs e
  exact ⟨a, ty, ((third agree a ty rfl rfl).1).mp ⟨mem, hrecv⟩, hel⟩

variable {base : NameScope}

theorem Admits.direct {P : CArg → Prop} (adm : Admits base sc P) (good : Good base)
    {c : Modules.ConstW} {a : CArg} (seat : Seat sc pt [.const c])
    (ok : elabConst sc pt s c = .ok a) : P a := by
  rcases seat with ⟨root, head, s0, dom, q, items, i, app, hi⟩ | ⟨_, notConst⟩ | ⟨q, e⟩ |
      ⟨nonempty, c', e, param⟩
  · obtain ⟨facts, errors, cov⟩ := good sc adm.record
    obtain ⟨slot, ty, hw, hel⟩ := direct_written facts cov app hi ok
    exact adm.written slot ty a hw hel
  · exact absurd rfl (notConst c)
  · simp at e
  · simp only [List.cons.injEq, WTok.const.injEq, and_true] at e
    subst e
    obtain ⟨k, rfl⟩ := param s a ok
    rcases adm.params with empty | all
    · exact absurd empty nonempty
    · exact all k

theorem record_shape (fmt : SourceFormat base.p) {dst : NameScope} (rd : Scope.RecordAt base dst) :
    SourceRecord.shape dst.d = true := by
  obtain ⟨m, _, f, d, mem, rfl⟩ := rd
  unfold moduleDecls at mem
  obtain ⟨file, _, atFile⟩ := List.mem_flatMap.mp mem
  obtain ⟨decl, hd, e⟩ := List.mem_map.mp atFile
  change (file, decl) = (f, d) at e
  obtain ⟨hf, he⟩ := Prod.mk.inj e
  subst file
  subst decl
  exact fmt.shape f d hd

/-- A record with no parameters traces its consts to its own written
consts: a binding's and a constant's. -/
theorem closedAdmits (fmt : SourceFormat base.p) {dst : NameScope} (rd : Scope.RecordAt base dst)
    (kind : dst.d.kind = .constDecl ∨ dst.d.bindsTo.isSome = true) :
    Admits base dst (ClosedConst base.pr base.l3 base.p) := by
  have empty := rd.noGenerics fmt kind
  refine ⟨rd, ?_, fun _ h => h, .inl empty⟩
  intro slot ty a hw hel
  obtain ⟨m, hm, f, d, hd, rfl⟩ := rd
  exact .written m f d slot ty a hm hd empty hw hel

theorem no_introduction {r : Modules.DeclRef} {items : List TyW}
    (empty : sc.d.header.generics = []) : introductionOf sc r items = none := by
  simp [introductionOf, introductions, empty, Modules.indexed]

theorem scope_decl' {r : Modules.DeclRef} {d : DeclView} {src : NameScope}
    (read : scopeOf sc r d = some src) : src.d = d := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp read
  rfl

theorem binding_root {d : DeclView} {q : Modules.Path} {items : List TyW}
    (h : d.bindsTo = some (q, items)) :
    d.constRoots[0]? = some (none, .name q items.length :: items.flatten, d.site) := by
  simp [Modules.DeclView.constRoots, Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, h,
    appRoot]

theorem shape_bindsTo {d : DeclView} (shape : SourceRecord.shape d = true) {q : Modules.Path}
    {items : List TyW} (h : d.bindsTo = some (q, items)) : SourceRecord.items items = true := by
  simp only [SourceRecord.shape, Bool.and_eq_true] at shape
  have g := shape.1.1.1.2
  rw [h] at g
  simp only [Option.all, Bool.and_eq_true] at g
  exact g.2

theorem binding_seats (fmt : SourceFormat base.p) {bsc : NameScope} {b : DeclView}
    {target : Modules.Path} {items : List TyW} (rb : Scope.RecordAt base bsc) (hd : bsc.d = b)
    (h : b.bindsTo = some (target, items)) : Seats bsc none items := by
  have shape := record_shape fmt rb
  rw [hd] at shape
  have args := items_args (shape_bindsTo shape h)
  have root : bsc.d.constRoots[0]? = some (none, .name target items.length :: items.flatten, b.site) := by
    rw [hd]
    exact binding_root h
  have app : ConstApplication bsc 0 0 none b.site .typeName target items :=
    ⟨.name target items.length :: items.flatten, [], items.flatten, [], root, rfl, take_items items args,
      .inr ⟨rfl, rfl, .inl rfl⟩⟩
  exact app_seats app

/-- An entry's root holds its raw stream, which is its item when the
stream splits back into the stored lists. -/
theorem entry_root {d : DeclView} {e : Modules.BindEntry} (he : e ∈ d.entries) :
    (none, entryStream e, e.site) ∈ d.constRoots := by
  have app : (none, entryStream e, e.site) ∈ d.applicationRoots := by
    simp only [Modules.DeclView.applicationRoots, List.mem_append]
    exact .inr (List.mem_map.mpr ⟨e, he, rfl⟩)
  simp only [Modules.DeclView.constRoots, List.mem_append, app, true_or, or_true]

theorem entryItem_of_ne {e : Modules.BindEntry} (ne : entryItem e ≠ []) :
    entryItem e = entryStream e := by
  by_cases h : EntryIntact e
  · rw [entryItem, ite_eq_left h]
  · exfalso
    exact ne (by rw [entryItem, ite_eq_right h])

/-- An unreadable entry is an empty item, and a readable one starts with
its function token, so neither is a single const. -/
theorem entry_not_const {e : Modules.BindEntry} {c : Modules.ConstW}
    (eq : entryItem e = [.const c]) : False := by
  by_cases h : EntryIntact e
  · rw [entryItem, ite_eq_left h, entryStream] at eq
    simp at eq
  · rw [entryItem, ite_eq_right h] at eq
    simp at eq

theorem entry_seats {d : DeclView} (hd : sc.d = d) : Seats sc none (d.entries.map entryItem) := by
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  refine .inr (.inl ⟨fun ne => ?_, fun c eq => entry_not_const eq⟩)
  rw [entryItem_of_ne ne]
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (entry_root (hd ▸ he : e ∈ sc.d.entries))
  exact ⟨k, _, e.site, [], [], hk, by simp⟩

/-! ## Expansion -/

theorem expansion (good : Good base) (fmt : SourceFormat base.p)
    {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW} {xs : List Argument}
    (e : Expands sc pt s ws xs) :
    ∀ P, Admits base sc P → Seats sc pt ws → Selection.Written sc.d ws.flatten →
      ∀ x ∈ xs, ∀ t, Top x t → P t := by
  induction e with
  | nil => intro _ _ _ _ x hx; cases hx
  | append sc pt s w ws ys zs _ _ ihw ihs =>
    intro P adm seats written x hx t top
    rw [List.flatten_cons] at written
    rcases List.mem_append.mp hx with hy | hz
    · refine ihw P adm ?_ ?_ x hy t top
      · intro v hv
        rw [List.mem_singleton.mp hv]
        exact seats w List.mem_cons_self
      · intro tok htok
        exact written tok (List.mem_append_left _ (by simpa using htok))
    · refine ihs P adm ?_ ?_ x hz t top
      · exact fun v hv => seats v (List.mem_cons_of_mem _ hv)
      · exact fun tok htok => written tok (List.mem_append_right _ htok)
  | const sc pt s c a ok =>
    intro P adm seats _ x hx t top
    obtain rfl := List.mem_singleton.mp hx
    cases top
    exact adm.direct good (seats _ List.mem_cons_self) ok
  | atom sc pt s w ty a _ _ notNamed part =>
    intro P _ _ _ x hx t top
    obtain rfl := List.mem_singleton.mp hx
    exact (atom_top notNamed part top).elim
  | nominal sc pt s q n rest items d ts cs fgs fas args plain take _ _ ih =>
    intro P adm seats written x hx t top
    obtain rfl := List.mem_singleton.mp hx
    cases top with
    | nominal _ _ y _ hy ty =>
      refine ih P adm (nominal_seats (seats _ List.mem_cons_self) plain take) ?_ y hy t ty
      exact (show Selection.Written sc.d (.name q n :: rest) by simpa using written).nested take
  | formal =>
    intro P _ _ _ x hx t top
    obtain rfl := List.mem_singleton.mp hx
    cases top
  | function sc pt s q n rest items target r args _ _ _ take _ ih =>
    intro P adm seats written x hx t top
    obtain rfl := List.mem_singleton.mp hx
    cases top with
    | function _ _ y _ hy ty =>
      refine ih P adm (function_seats (seats _ List.mem_cons_self) take) ?_ y hy t ty
      exact (show Selection.Written sc.d (.fnArg q n :: rest) by simpa using written).nested take
  | boundMember sc pt s q r b j src args selected ht _ _ hp _ ih =>
    intro P adm _ written x hx t top
    obtain rfl := List.mem_singleton.mp hx
    let groupPath : Modules.Path := { q with comps := q.comps.dropLast }
    have short := (fnArgTarget_member_prefix ht).1
    have hq := written (.fnArg q 0) (by simp) groupPath
      (by simp [WTok.paths, Modules.Path.callablePaths, groupPath, short])
    have hw : Selection.Written sc.d [[.name groupPath 0]].flatten := by
      intro tok mem name path
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at mem
      subst tok
      simp [WTok.paths, WTok.path?] at path
      simpa only [path] using hq
    refine ih P adm ?_ hw x (List.mem_of_getElem? hp) t top
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact .inr (.inr (.inl ⟨_, rfl⟩))
  | binding sc pt s q r b bsc target items dst args entries hg hb ht _ _ _ _ _ ia ie =>
    intro P adm _ written x hx t top
    have hq := written (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
    obtain ⟨u, v⟩ := adm.record.selected
    have vb := v.scope (v.binding hq hg) hb
    have rb : Scope.RecordAt base bsc := Scope.RecordAt.follow adm.record hb vb
    have hd : bsc.d = b := scope_decl' hb
    have closed : Admits base bsc (ClosedConst base.pr base.l3 base.p) :=
      closedAdmits fmt rb (.inr (by simp [hd, ht]))
    rcases List.mem_append.mp hx with ha | he
    · exact adm.closed t (ia _ closed (binding_seats fmt rb hd ht)
        (hd.symm ▸ Selection.written_binding ht) x ha t top)
    · exact adm.closed t (ie _ closed (entry_seats hd)
        (hd.symm ▸ Selection.written_entries b) x he t top)
  | group sc pt s q n rest items r d gi g _ _ found =>
    intro P adm _ _ x hx t top
    obtain ⟨k, rfl⟩ := forwards_top hx top
    rcases adm.params with empty | all
    · rw [no_introduction empty] at found
      cases found
    · exact all k

/-! ## Written items and the referent of a reference -/

/-- The items a written item stands for once a reference wrapper is
removed (`referentItems`): a run's element, the items of a `Run`
application, or the item itself. -/
theorem referent_seats {w : TyW} (seat : Seat sc pt w)
    (run : ∀ rest, w = .run :: rest → Seat sc pt rest) (s : Site) :
    Seats sc pt (referentItems sc pt s w) := by
  have one : Seats sc pt [w] := by
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact seat
  unfold referentItems
  split
  · next rest =>
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact run rest rfl
  · next q k rest =>
    split
    · next n cls hl =>
      split
      · next items take => exact nominal_seats seat (PartTypes.ordinary_target hl) take
      · exact one
    · exact one
  · exact one

/-- An item of an application with one item's tokens, or the items its
reference wraps. -/
theorem AppItem.referent {w : TyW} (item : AppItem sc pt w)
    (args : SourceRecord.arguments 1 w = true) (s : Site) :
    Seats sc pt (referentItems sc pt s w) :=
  referent_seats (.inl item) (fun rest e => by subst e; simp [SourceRecord.arguments] at args) s

/-- The written shapes of a root that is itself a written item. -/
def RootShape (w : TyW) : Prop :=
  SourceRecord.typeTokens w = true ∨ (∃ ts, w = .run :: ts ∧ SourceRecord.typeTokens ts = true) ∨
    (∃ kw, w = [.prim kw]) ∨ (∃ q, w = [.name q 0]) ∨ w = []

theorem tokens_not_const {w : TyW} (h : SourceRecord.typeTokens w = true) (c : Modules.ConstW) :
    w ≠ [.const c] := by
  intro e
  subst e
  simp [SourceRecord.typeTokens] at h

theorem seat_of_root {w : TyW} {s0 : Site} (root : w ≠ [] → (pt, w, s0) ∈ sc.d.constRoots)
    (shape : RootShape w) (s : Site) : Seats sc pt (referentItems sc pt s w) := by
  have placed : w ≠ [] → Placed sc pt w := fun ne => by
    obtain ⟨k0, hk⟩ := List.mem_iff_getElem?.mp (root ne)
    exact ⟨k0, w, s0, [], [], hk, by simp⟩
  have notConst : ∀ c, w ≠ [.const c] := by
    intro c
    rcases shape with tt | ⟨ts, rfl, _⟩ | ⟨kw, rfl⟩ | ⟨q, rfl⟩ | rfl
    · exact tokens_not_const tt c
    all_goals simp
  refine referent_seats (.inr (.inl ⟨placed, notConst⟩)) (fun rest e => ?_) s
  subst e
  obtain ⟨k0, hk⟩ := List.mem_iff_getElem?.mp (root (by simp))
  have tts : SourceRecord.typeTokens rest = true := by
    rcases shape with tt | ⟨ts, e, tts⟩ | ⟨kw, e⟩ | ⟨q, e⟩ | e
    · simp [SourceRecord.typeTokens] at tt
    · cases e
      exact tts
    all_goals simp at e
  exact .inr (.inl ⟨fun _ => ⟨k0, _, s0, [.run], [], hk, by simp⟩, tokens_not_const tts⟩)

/-- An application root of `sc`: a head token over its items. -/
theorem root_app {xs : List TyW} {q : Modules.Path} {dom : Modules.Domain} {tok : WTok} {s0 : Site}
    (root : (pt, tok :: xs.flatten, s0) ∈ sc.d.constRoots)
    (head : (dom = .callable ∧ tok = .fnArg q xs.length) ∨ (dom = .typeName ∧ tok = .name q xs.length))
    (args : ∀ w ∈ xs, SourceRecord.arguments 1 w = true) :
    ∃ k0, ConstApplication sc k0 0 pt s0 dom q xs := by
  obtain ⟨k0, hk⟩ := List.mem_iff_getElem?.mp root
  refine ⟨k0, tok :: xs.flatten, [], xs.flatten, [], hk, rfl, take_items xs args, ?_⟩
  rcases head with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, .inl rfl⟩

theorem seats_of_root {xs : List TyW} {q : Modules.Path} {dom : Modules.Domain} {tok : WTok} {s0 : Site}
    (root : xs ≠ [] → (pt, tok :: xs.flatten, s0) ∈ sc.d.constRoots)
    (head : (dom = .callable ∧ tok = .fnArg q xs.length) ∨ (dom = .typeName ∧ tok = .name q xs.length))
    (args : ∀ w ∈ xs, SourceRecord.arguments 1 w = true) : Seats sc pt xs := by
  cases xs with
  | nil => intro w hw; cases hw
  | cons x xs =>
    obtain ⟨k0, app⟩ := root_app (root (by simp)) head args
    exact app_seats (root := k0) (head := 0) (s := s0) app

theorem seat_of_arg {xs : List TyW} {q : Modules.Path} {dom : Modules.Domain} {tok : WTok} {s0 : Site}
    (root : (pt, tok :: xs.flatten, s0) ∈ sc.d.constRoots)
    (head : (dom = .callable ∧ tok = .fnArg q xs.length) ∨ (dom = .typeName ∧ tok = .name q xs.length))
    (args : ∀ w ∈ xs, SourceRecord.arguments 1 w = true) {w : TyW} (hw : w ∈ xs) (s : Site) :
    Seats sc pt (referentItems sc pt s w) := by
  obtain ⟨k0, app⟩ := root_app root head args
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
  exact (show AppItem sc pt w from ⟨k0, 0, s0, dom, q, xs, i, app, hi⟩).referent (args w hw) s

/-! ## The roots and shapes of written items -/

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  revert h
  cases a <;> cases b <;> decide

theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  revert h
  cases a <;> cases b <;> decide

theorem header_mem {d : DeclView} {x : ConstRoot} (h : x ∈ d.constHeader) : x ∈ d.constRoots := by
  simp only [Modules.DeclView.constRoots, List.mem_append, h, true_or]

theorem sig_root {d : DeclView} {site : Site} {sig : Modules.FnSigW}
    (inc : ∀ x ∈ (sig.params.map fun p => (site, p, false)) ++ (sig.results.map fun p => (site, p, true)),
      x ∈ d.signatureTypeRoots)
    {p : Modules.Param} (hp : p ∈ sig.params ++ sig.results) : (none, p.ty, site) ∈ d.constRoots := by
  apply header_mem
  simp only [Modules.DeclView.constHeader, List.mem_append]
  refine .inl (.inl (.inr ?_))
  rcases List.mem_append.mp hp with param | result
  · exact List.mem_map.mpr ⟨(site, p, false),
      inc _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, param, rfl⟩)), rfl⟩
  · exact List.mem_map.mpr ⟨(site, p, true),
      inc _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, result, rfl⟩)), rfl⟩

theorem member_root {d : DeclView} {mem : Modules.MemberView} (hm : mem ∈ d.members)
    {p : Modules.Param} (hp : p ∈ mem.sig.params ++ mem.sig.results) :
    (none, p.ty, mem.site) ∈ d.constRoots := by
  apply sig_root _ hp
  intro x hx
  unfold Modules.DeclView.signatureTypeRoots
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨mem, hm, hx⟩)

theorem formal_root {d : DeclView} {sig : Modules.FnSigW}
    (hs : sig ∈ d.header.generics.filterMap (·.fnSig)) {p : Modules.Param}
    (hp : p ∈ sig.params ++ sig.results) : (none, p.ty, d.site) ∈ d.constRoots := by
  apply sig_root _ hp
  intro x hx
  unfold Modules.DeclView.signatureTypeRoots
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨sig, hs, hx⟩)

theorem constTy_root {d : DeclView} (ne : d.constTy ≠ []) : (none, d.constTy, d.site) ∈ d.constRoots := by
  have nonempty : d.constTy.isEmpty = false := by
    cases h : d.constTy with
    | nil => exact absurd h ne
    | cons => rfl
  apply header_mem
  simp [Modules.DeclView.constHeader, nonempty]

theorem call_roots {d : DeclView} {i : Nat} {c : Modules.CallW} (h : (i, c) ∈ d.writtenCalls) :
    (c.bare ≠ [] → (some i, .name c.callee c.bare.length :: c.bare.flatten, c.site) ∈ d.constRoots) ∧
    (c.targs ≠ [] → (some i, .fnArg c.callee c.targs.length :: c.targs.flatten, c.site) ∈ d.constRoots) := by
  have empty {xs : List TyW} (ne : xs ≠ []) : xs.isEmpty = false := by
    cases xs with
    | nil => exact absurd rfl ne
    | cons => rfl
  constructor
  · intro ne
    have app : (some i, .name c.callee c.bare.length :: c.bare.flatten, c.site) ∈ d.applicationRoots := by
      simp only [Modules.DeclView.applicationRoots, List.mem_append]
      refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))
      apply List.mem_append_right
      simp [empty ne, appRoot]
    simp only [Modules.DeclView.constRoots, List.mem_append, app, true_or, or_true]
  · intro ne
    have app : (some i, .fnArg c.callee c.targs.length :: c.targs.flatten, c.site) ∈ d.applicationRoots := by
      simp only [Modules.DeclView.applicationRoots, List.mem_append]
      refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))
      apply List.mem_append_left
      simp [empty ne, appRoot]
    simp only [Modules.DeclView.constRoots, List.mem_append, app, true_or, or_true]

theorem initializer_root {d : DeclView} {c : Modules.CallW} (h : c ∈ d.initializerCalls) :
    (none, .name c.callee c.bare.length :: c.bare.flatten, c.site) ∈ d.constRoots := by
  have app : (none, .name c.callee c.bare.length :: c.bare.flatten, c.site) ∈ d.applicationRoots := by
    simp only [Modules.DeclView.applicationRoots, List.mem_append]
    exact .inl (.inl (.inl (List.mem_map.mpr ⟨c, h, rfl⟩)))
  simp only [Modules.DeclView.constRoots, List.mem_append, app, true_or, or_true]

theorem parameter_shape {x : Modules.Param} (h : SourceRecord.parameter x = true) : RootShape x.ty := by
  unfold SourceRecord.parameter at h
  split at h
  · next ts e => exact .inr (.inl ⟨ts, e, band_right h⟩)
  · exact .inl (band_right h)

theorem signature_shape {ps rs : List Modules.Param} (h : SourceRecord.signature ps rs = true)
    {x : Modules.Param} (hx : x ∈ ps ++ rs) : RootShape x.ty := by
  unfold SourceRecord.signature at h
  rcases List.mem_append.mp hx with p | r
  · exact parameter_shape (List.all_eq_true.mp (band_left h) x p)
  · exact .inl (band_right (List.all_eq_true.mp (band_right h) x r))

theorem literal_shape {text : String} {w : TyW} (h : SourceRecord.literal text w = true) : RootShape w := by
  unfold SourceRecord.literal at h
  split at h
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inr (.inr (.inl ⟨_, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  · cases h

theorem fn_generic {g : Modules.Generic} (valid : SourceRecord.genericParam g = true)
    {sig : Modules.FnSigW} (h : g.fnSig = some sig) :
    SourceRecord.signature sig.params sig.results = true := by
  unfold SourceRecord.genericParam at valid
  split at valid <;> simp_all

theorem const_generic {g : Modules.Generic} (valid : SourceRecord.genericParam g = true)
    (kind : g.kind = "const") : SourceRecord.typeTokens g.ty = true := by
  unfold SourceRecord.genericParam at valid
  split at valid <;> simp_all

theorem values_tail {n : Nat} {t : Modules.CVTok} {ts : List Modules.CVTok}
    (h : SourceRecord.values (n + 1) (t :: ts) = true) : ∃ m, SourceRecord.values m ts = true := by
  cases t with
  | float text suffix =>
    simp only [SourceRecord.values] at h
    split at h
    · exact ⟨_, h⟩
    · cases h
  | _ =>
    simp only [SourceRecord.values] at h
    first | exact ⟨_, h⟩ | exact ⟨_, band_right h⟩

theorem values_items : ∀ (ts : List Modules.CVTok) (n : Nat), SourceRecord.values n ts = true →
    ∀ q xs v fs, Modules.CVTok.construct q xs v fs ∈ ts → SourceRecord.items xs = true := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons t ts ih =>
    intro n hv q xs v fs mem
    cases n with
    | zero => simp [SourceRecord.values] at hv
    | succ n =>
      rcases List.mem_cons.mp mem with rfl | mem
      · simp only [SourceRecord.values] at hv
        exact band_right (band_left hv)
      · obtain ⟨m, hm⟩ := values_tail hv
        exact ih m hm q xs v fs mem

theorem initializer_construct {d : DeclView} {c : Modules.CallW} (h : c ∈ d.initializerCalls) :
    ∃ q v fs, Modules.CVTok.construct q c.bare v fs ∈ d.cvalue := by
  unfold Modules.DeclView.initializerCalls at h
  obtain ⟨⟨i, q, args, v⟩, hi, rfl⟩ := List.mem_map.mp h
  obtain ⟨tok, htok, he⟩ := List.mem_filterMap.mp (List.mem_of_getElem? (indexed_iff.mp hi))
  cases tok <;> simp at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨_, _, _, htok⟩

/-- The source format of a record, read part by part. -/
structure Shaped (d : DeclView) : Prop where
  generics : SourceRecord.genericHeader d = true
  signature : SourceRecord.signature d.header.params d.header.results = true
  members : ∀ m ∈ d.members, SourceRecord.signature m.sig.params m.sig.results = true
  fields : ∀ f ∈ d.fields, SourceRecord.typeTokens f.ty = true
  constTy : (SourceRecord.typeTokens d.constTy = true ∧ SourceRecord.values 1 d.cvalue = true) ∨
    (d.constTy = [] ∧ d.cvalue = [])
  bindsTo : ∀ q xs, d.bindsTo = some (q, xs) → SourceRecord.items xs = true
  entries : ∀ e ∈ d.entries, SourceRecord.items (e.qualifier ++ e.targs) = true
  calls : ∀ i c, (i, c) ∈ d.writtenCalls → SourceRecord.items c.bare = true ∧ SourceRecord.items c.targs = true
  literals : ∀ st ∈ d.stmts, ∀ text sfx site, Modules.AtomW.lit text sfx site ∈ st.exprs.flatMap Modules.ExprW.atoms →
    SourceRecord.literal text sfx = true
  destructures : ∀ st ∈ d.stmts, ∀ q xs a b c e, st.kind = .letDestr q xs a b c e → xs = []

theorem shaped {d : DeclView} (h : SourceRecord.shape d = true) : Shaped d := by
  simp only [SourceRecord.shape, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨gen, sig⟩, mems⟩, fields⟩, cnst⟩, _⟩, binds⟩, entries⟩, calls⟩, stmts⟩ := h
  refine ⟨gen, sig, fun m hm => List.all_eq_true.mp mems m hm, fun f hf => List.all_eq_true.mp fields f hf,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split at cnst
    · exact .inl ⟨band_right (band_left cnst), band_right cnst⟩
    · exact .inr ⟨List.isEmpty_iff.mp (band_left cnst), List.isEmpty_iff.mp (band_right cnst)⟩
  · intro q xs hb
    rw [hb] at binds
    exact band_right binds
  · intro e he
    exact band_right (List.all_eq_true.mp entries e he)
  · intro i c hc
    have all := List.all_eq_true.mp calls (i, c) hc
    exact ⟨band_right (band_left all), band_right all⟩
  · intro st hst text sfx site hatom
    exact List.all_eq_true.mp (band_left (List.all_eq_true.mp stmts st hst)) _ hatom
  · intro st hst q xs a b c e hk
    have all := band_right (List.all_eq_true.mp stmts st hst)
    rw [hk] at all
    exact List.isEmpty_iff.mp (band_right all)

/-- A written type of a record sits where its root does. -/
theorem type_seat (d : Shaped sc.d) {w : TyW} (h : (pt, w, s) ∈ sc.d.writtenTypes) :
    Seats sc pt (referentItems sc pt s w) := by
  simp only [Modules.DeclView.writtenTypes, List.mem_append] at h
  rcases h with ((((param | gen) | field) | constTy) | stmt) | call
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp param
    cases eq
    refine seat_of_root (s0 := sc.d.site) (fun _ => header_mem ?_) (signature_shape d.signature hx) _
    simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))))
  · obtain ⟨g, hg, eq⟩ := List.mem_map.mp gen
    cases eq
    have hm := (List.mem_filter.mp hg)
    have kind : g.kind = "const" := beq_iff_eq.mp hm.2
    refine seat_of_root (s0 := sc.d.site) (fun _ => ?_)
      (.inl (const_generic (SourceRecord.generic_ok d.generics hm.1) kind)) _
    simp only [Modules.DeclView.constRoots, List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨g, hg, rfl⟩))
  · obtain ⟨f, hf, eq⟩ := List.mem_map.mp field
    cases eq
    refine seat_of_root (s0 := f.site) (fun _ => header_mem ?_) (.inl (d.fields f hf)) _
    simp only [Modules.DeclView.constHeader, List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · by_cases e : sc.d.constTy.isEmpty = true
    · simp [e] at constTy
    · simp only [e, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at constTy
      cases constTy
      refine seat_of_root (s0 := sc.d.site) (fun ne => constTy_root ne) ?_ _
      rcases d.constTy with ⟨tt, _⟩ | ⟨empty, _⟩
      · exact .inl tt
      · exact .inr (.inr (.inr (.inr empty)))
  · obtain ⟨⟨i, st⟩, hst, mem⟩ := List.mem_flatMap.mp stmt
    have inStmts : st ∈ sc.d.stmts := List.mem_of_getElem? (indexed_iff.mp hst)
    rcases List.mem_append.mp mem with lit | destr
    · obtain ⟨atom, hatom, he⟩ := List.mem_filterMap.mp lit
      cases atom with
      | lit text sfx site =>
        dsimp only at he
        split at he
        · contradiction
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          refine seat_of_root (s0 := site) (fun _ => ?_)
            (literal_shape (d.literals st inStmts text sfx _ hatom)) _
          simp only [Modules.DeclView.constRoots, List.mem_append]
          refine .inr (List.mem_flatMap.mpr ⟨(i, st), hst, List.mem_filterMap.mpr ⟨_, hatom, ?_⟩⟩)
          simp_all
      | _ => simp at he
    · dsimp only at destr
      split at destr
      · rename_i q args _ _ _ _ kind
        obtain ⟨w', hw', _⟩ := List.mem_map.mp destr
        rw [d.destructures st inStmts q args _ _ _ _ kind] at hw'
        cases hw'
      · contradiction
  · obtain ⟨⟨i, c⟩, hc, mem⟩ := List.mem_flatMap.mp call
    obtain ⟨w', hw', eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨bare, targs⟩ := d.calls i c hc
    rcases List.mem_append.mp hw' with hb | ht
    · exact seat_of_arg ((call_roots hc).1 (List.ne_nil_of_mem hb)) (.inr ⟨rfl, rfl⟩)
        (items_args bare) hb _
    · exact seat_of_arg ((call_roots hc).2 (List.ne_nil_of_mem ht)) (.inl ⟨rfl, rfl⟩)
        (items_args targs) ht _

/-- How a record's binding entries are written: with no qualifier, or with
a qualifier of bare names and const binder names and no trailing list. -/
def EntriesSeated (sc : NameScope) : Prop :=
  ∀ e ∈ sc.d.entries, e.qualifier = [] ∨
    (e.targs = [] ∧ ∀ w ∈ e.qualifier, (∃ q, w = [.name q 0]) ∨ ParamItem sc none w)

/-- A qualified callable selects the formal member of an introduction in
scope that its qualifier names [FN-3]. -/
theorem qualified_target {q : Modules.Path} {qualifier : List TyW} {target : FnArgTarget}
    (ne : qualifier.isEmpty = false) (hit : fnArgTarget sc q pt s qualifier = .ok target) :
    (∃ j, target = .formal j) ∧ ∃ r gi g, introductionOf sc r qualifier = some (gi, g) := by
  unfold fnArgTarget at hit
  dsimp only at hit
  split at hit
  · simp [ne] at hit
  · rename_i r iface group
    simp only [fnArgIntroduction, ne, Bool.false_eq_true, ↓reduceIte] at hit
    cases introEq : introductionOf sc r qualifier with
    | none => simp [introEq] at hit
    | some introPair =>
      obtain ⟨gi, g⟩ := introPair
      cases idx : iface.members.findIdx? (·.name == q.comps.getLast?.getD "") with
      | none => simp [introEq, idx] at hit
      | some j =>
        simp only [introEq, idx] at hit
        split at hit <;> try contradiction
        rename_i k pos
        cases hit
        exact ⟨⟨k, rfl⟩, r, gi, g, introEq⟩
  · simp [ne] at hit

/-- A lookup that succeeds finds its one candidate, so a local candidate
is what it finds. -/
theorem found_local {u : NameUse} {n : String} {x : Found} {l : LocalDecl}
    (single : u.path.single? = some n) (notLabel : (u.domain == .label) = false)
    (hit : lookup sc u = .ok x) (cand : Found.local l ∈ sc.candidates u) : x = .local l := by
  unfold lookup at hit
  rw [single] at hit
  simp only [notLabel, Bool.false_eq_true, ↓reduceIte] at hit
  generalize sc.candidates u = cs at hit cand
  rcases cs with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · dsimp only at hit
    split at hit <;> cases hit
  · simp only [Except.ok.injEq] at hit
    subst hit
    exact (List.mem_singleton.mp cand).symm
  · dsimp only at hit
    split at hit <;> cases hit

/-- The binder a group introduction of the record declares under a const
name is a candidate of a const name use of that name in the header. -/
theorem binder_candidate (locals : sc.locals = localsOf sc.d) {g : Modules.Generic}
    (hg : g ∈ sc.d.header.generics) (kind : g.kind = "interface") {b : String} (hb : b ∈ g.binders)
    (lower : Modules.isTypeId b = false) (site : Site) :
    ∃ l, Found.local l ∈ sc.candidates (constNameUse b none site) := by
  have group : Modules.groupBinder b = (.constParam, .value) := by
    simp [Modules.groupBinder, lower]
  have mem : ∃ ln ∈ sc.d.localDecls, ln.name = b ∧ ln.sort = .constParam ∧ ln.pos = .header := by
    refine ⟨⟨b, some (Modules.groupBinder b).2, (Modules.groupBinder b).1, .header, none, sc.d.site⟩,
      ?_, rfl, by rw [group], rfl⟩
    unfold Modules.DeclView.localDecls
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (.inl ?_))))
    refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
    simp only [kind, beq_self_eq_true, ↓reduceIte]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨ln, hln, name, sort, pos⟩ := mem
  refine ⟨ln.decl, ?_⟩
  unfold NameScope.candidates
  have single : (constNameUse b none site).path.single? = some b := rfl
  rw [single]
  dsimp only
  refine List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨ln.decl, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩), ?_⟩
  · rw [locals]
    exact List.mem_map.mpr ⟨ln, hln, rfl⟩
  · simp [Modules.LocalName.decl, pos, sort, name, localClass, localSort, DeclSort.region, DeclClass.domain,
      Region.covers, Region.coversHeader, constNameUse]
  · simp only [Found.cls, Modules.LocalName.decl, pos, sort, localClass, constNameUse]
    all_goals first | rfl | decide

/-- A const name of such a binder elaborates to a parameter. -/
theorem binder_param (locals : sc.locals = localsOf sc.d) {g : Modules.Generic}
    (hg : g ∈ sc.d.header.generics) (kind : g.kind = "interface") {b : String} (hb : b ∈ g.binders)
    (lower : Modules.isTypeId b = false) :
    ParamItem sc none [.const ⟨.name b, none⟩] := by
  refine ⟨List.ne_nil_of_mem hg, ⟨.name b, none⟩, rfl, fun site a ok => ?_⟩
  rcases elabConst_shape ok with ⟨term, _⟩ | ⟨_, _, _, _, _, hop, _⟩
  · change elabCTerm sc none site (.name b) = .ok a at term
    rw [elabCTerm] at term
    cases e : lookup sc (constNameUse b none site) with
    | error miss => rw [e] at term; cases term
    | ok y =>
      obtain ⟨l, cand⟩ := binder_candidate locals hg kind hb lower site
      obtain rfl := found_local (u := constNameUse b none site) (n := b) rfl rfl e cand
      rw [e] at term
      cases term
      exact ⟨_, rfl⟩
  · cases hop

/-- A const item that is one name is an IDENT, so no TYPEID [GRAM-1]. -/
theorem const_name_item {n : String} (args : SourceRecord.arguments 1 [.const ⟨.name n, none⟩] = true) :
    Modules.isTypeId n = false := by
  simp only [SourceRecord.arguments, Bool.and_eq_true] at args
  have valid : SourceRecord.constArgument ⟨.name n, none⟩ = true := by
    first | exact args.1 | exact args
  exact ForwardedTokens.ident_kind (Bool.and_eq_true_iff.mp valid).1

/-- The entries of a record the module check accepts are seated: a
qualified entry selects a formal member, so it has no trailing list, and
its qualifier writes the binder names of an introduction. -/
theorem entries_seated (locals : sc.locals = localsOf sc.d) (shape : Shaped sc.d)
    (ok : argumentFaults sc = []) (names : ArgumentNamesResolved sc) : EntriesSeated sc := by
  intro e he
  cases ne : e.qualifier.isEmpty with
  | true => exact .inl (List.isEmpty_iff.mp ne)
  | false =>
    have check := (ArgumentExpansion.clean ok).entries e he
    unfold entryArgumentFaults at check
    cases hit : fnArgTarget sc e.fn none e.site e.qualifier with
    | error miss =>
      simp only [hit] at check
      exact .inl (ArgumentExpansion.missingTable_of_failed hit (names.2.2.2 e he) check).1
    | ok t =>
      obtain ⟨⟨j, rfl⟩, r, gi, g, intro⟩ := qualified_target ne hit
      simp only [hit] at check
      have noTargs : e.targs = [] := by
        cases ht : e.targs.isEmpty with
        | true => exact List.isEmpty_iff.mp ht
        | false => simp [extraFnArgs, FnArgTarget.takesArguments, ht] at check
      unfold introductionOf at intro
      have test := List.find?_some intro
      have equal : g.binders.map some = e.qualifier.map itemName := eq_of_beq test
      have chosen : (gi, g) ∈ introductions sc r := List.mem_of_find?_eq_some intro
      have hg : g ∈ sc.d.header.generics :=
        List.mem_of_getElem? (indexed_iff.mp (List.mem_filter.mp chosen).1)
      have kind : g.kind = "interface" := by
        have h := (List.mem_filter.mp chosen).2
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.1
      refine .inr ⟨noTargs, fun w hw => ?_⟩
      have inside : itemName w ∈ e.qualifier.map itemName := List.mem_map.mpr ⟨w, hw, rfl⟩
      rw [← equal] at inside
      obtain ⟨b, hb, named⟩ := List.mem_map.mp inside
      have args := items_args (shape.entries e he) w (List.mem_append_left _ hw)
      unfold itemName at named
      split at named
      · rename_i q
        exact .inl ⟨q, rfl⟩
      · cases named
        exact .inr (binder_param locals hg kind hb (const_name_item args))
      · cases named

theorem expansion_seat (d : Shaped sc.d) (plain : EntriesSeated sc) {w : TyW}
    (h : (pt, w, s) ∈ expansionItems sc.d) : Seats sc pt (referentItems sc pt s w) := by
  simp only [expansionItems, nonInitializerItems, List.mem_append] at h
  rcases h with ((((types | formal) | member) | entry) | binding) | init
  · exact type_seat d types
  · obtain ⟨w', hw, eq⟩ := List.mem_map.mp formal
    cases eq
    obtain ⟨sig, hs, mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨g, hg, hsig⟩ := List.mem_filterMap.mp hs
    exact seat_of_root (fun _ => formal_root hs hp)
      (signature_shape (fn_generic (SourceRecord.generic_ok d.generics hg) hsig) hp) _
  · obtain ⟨m, hm, item⟩ := List.mem_flatMap.mp member
    obtain ⟨w', hw, eq⟩ := List.mem_map.mp item
    cases eq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact seat_of_root (fun _ => member_root hm hp) (signature_shape (d.members m hm) hp) _
  · obtain ⟨e, he, item⟩ := List.mem_flatMap.mp entry
    obtain ⟨w', hw, eq⟩ := List.mem_map.mp item
    cases eq
    rcases plain e he with bare | ⟨noTargs, named⟩
    · have root := entry_root he
      have flat : entryStream e = .fnArg e.fn (e.qualifier ++ e.targs).length :: (e.qualifier ++ e.targs).flatten := by
        simp [entryStream, bare]
      rw [flat] at root
      exact seat_of_arg root (.inl ⟨rfl, rfl⟩) (items_args (d.entries e he)) hw _
    · rw [noTargs, List.append_nil] at hw
      refine referent_seats ?_ (fun rest isRun => ?_) _
      · rcases named _ hw with ⟨q, rfl⟩ | param
        · exact .inr (.inr (.inl ⟨q, rfl⟩))
        · exact .inr (.inr (.inr param))
      · subst isRun
        rcases named _ hw with ⟨q, bad⟩ | ⟨_, c, bad, _⟩ <;> simp at bad
  · cases hb : sc.d.bindsTo with
    | none => simp [hb] at binding
    | some pair =>
      obtain ⟨q, args⟩ := pair
      simp only [hb, Option.map_some, Option.getD_some] at binding
      obtain ⟨w', hw, eq⟩ := List.mem_map.mp binding
      cases eq
      have root : (none, .name q args.length :: args.flatten, sc.d.site) ∈ sc.d.constRoots :=
        List.mem_of_getElem? (binding_root hb)
      exact seat_of_arg root (.inr ⟨rfl, rfl⟩) (items_args (d.bindsTo q args hb)) hw _
  · obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp init
    obtain ⟨w', hw, eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨q, v, fs, construct⟩ := initializer_construct hc
    have bare : SourceRecord.items c.bare = true := by
      rcases d.constTy with ⟨_, values⟩ | ⟨_, empty⟩
      · exact values_items _ _ values q c.bare v fs construct
      · rw [empty] at construct
        cases construct
    exact seat_of_arg (initializer_root hc) (.inr ⟨rfl, rfl⟩) (items_args bare) hw _

theorem entry_item_seat {e : Modules.BindEntry} (he : e ∈ sc.d.entries) (s : Site) :
    Seats sc none (referentItems sc none s (entryItem e)) := by
  have same : referentItems sc none s (entryItem e) = [entryItem e] := by
    by_cases h : EntryIntact e
    · rw [entryItem, ite_eq_left h]
      first | rfl | simp [referentItems, entryStream]
    · rw [entryItem, ite_eq_right h]
      first | rfl | simp [referentItems]
  rw [same]
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (entry_root he)
  intro v hv
  rw [List.mem_singleton.mp hv]
  refine .inr (.inl ⟨fun ne => ?_, fun c eq => entry_not_const eq⟩)
  rw [entryItem_of_ne ne]
  exact ⟨k, _, e.site, [], [], hk, by simp⟩

theorem written_seat (d : Shaped sc.d) (plain : EntriesSeated sc) {w : TyW}
    (hw : WrittenItem sc pt s w) : Seats sc pt (referentItems sc pt s w) := by
  rcases hw with item | ⟨rfl, e, he, rfl, rfl⟩
  · exact expansion_seat d plain item
  · exact entry_item_seat he _

/-! ## Uses -/

theorem item_traced (good : Good base) (fmt : SourceFormat base.p) {P : CArg → Prop}
    (adm : Admits base sc P) {w : TyW} (seats : Seats sc pt (referentItems sc pt s w))
    (written : Selection.Written sc.d w) {a : Argument} (h : ItemAt sc pt s w a) {t : CArg}
    (top : Top a t) : P t := by
  obtain ⟨xs, e, ha⟩ := h
  exact expansion good fmt e P adm seats (written.referent sc pt s) a ha t top

theorem selfAdmits (rd : Scope.RecordAt base sc) : Admits base sc (ConstFrom sc) := by
  refine ⟨rd, fun slot ty a hw hel => .written slot ty a hw hel, ?_, .inr fun k => .param k⟩
  obtain ⟨m, _, f, d, _, rfl⟩ := rd
  exact fun c h => .closed c h

theorem group_scope {g : Modules.Generic} {r : Modules.DeclRef} {src : NameScope}
    (h : groupScope sc g = some (r, src)) : ∃ d, scopeOf sc r d = some src := by
  unfold groupScope at h
  split at h
  · split at h
    next r' d _ =>
      split at h
      · obtain ⟨dst, he, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        exact ⟨d, he⟩
      · contradiction
    · contradiction
  · contradiction

theorem memberAdmits (rd : Scope.RecordAt base sc) {gi : Nat} {g : Modules.Generic}
    {r : Modules.DeclRef} {isc : NameScope} (hg : sc.d.header.generics[gi]? = some g)
    (kind : g.kind = "interface") (group : groupScope sc g = some (r, isc)) :
    Scope.RecordAt base isc ∧
      Admits base isc (fun c => ConstFrom sc (c.subst (constants (forwards sc gi g)))) := by
  obtain ⟨u, v⟩ := rd.selected
  have vi := v.member (List.mem_of_getElem? hg) group
  obtain ⟨d, hd⟩ := group_scope group
  have ri : Scope.RecordAt base isc := Scope.RecordAt.follow rd hd vi
  refine ⟨ri, ri, fun slot ty a hw hel => .member gi g r isc slot ty a hg kind group hw hel, ?_, ?_⟩
  · obtain ⟨m, _, f, d', _, rfl⟩ := rd
    exact fun c h => .memberClosed gi g r isc c hg kind group h
  · refine .inr fun k => ?_
    obtain ⟨j, hj⟩ := param_forwarded (sc := sc) (gi := gi) (g := g) k
    show ConstFrom sc ((CArg.param k).subst (constants (forwards sc gi g)))
    rw [hj]
    exact .param j

theorem call_traced (good : Good base) (fmt : SourceFormat base.p) (d : Shaped sc.d) {P : CArg → Prop}
    (adm : Admits base sc P) {a : Argument} (h : Call sc s a) {t : CArg} (top : Top a t) : P t := by
  obtain ⟨i, c, hc, _, ht⟩ := h
  have hw := (Selection.written_call hc).2
  have seats : Seats sc (some i) c.targs :=
    seats_of_root (call_roots hc).2 (.inl ⟨rfl, rfl⟩) (items_args (d.calls i c hc).2)
  simp only [TargetOf] at ht
  split at ht
  · obtain ⟨_, _, rfl⟩ := ht
    cases top
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ht
    cases top
  · obtain ⟨args, hx, rfl⟩ := ht
    cases top with
    | function _ _ y _ hy ty => exact expansion good fmt hx P adm seats hw y hy t ty
  · obtain ⟨_, args, hx, rfl⟩ := ht
    cases top with
    | function _ _ y _ hy ty => exact expansion good fmt hx P adm seats hw y hy t ty
  · contradiction

theorem construction_traced (good : Good base) (fmt : SourceFormat base.p) (d : Shaped sc.d)
    {P : CArg → Prop} (adm : Admits base sc P) {id : DeclId} {xs : List Argument}
    (h : Construction sc s id xs) {t : CArg} (top : Top (.nominal id xs) t) : P t := by
  obtain ⟨pt, c, hw, _, _, e⟩ := h
  cases top with
  | nominal _ _ y _ hy ty =>
    rcases hw with ⟨i, rfl, hc⟩ | ⟨rfl, hc⟩
    · exact expansion good fmt e P adm
        (seats_of_root (call_roots hc).1 (.inr ⟨rfl, rfl⟩) (items_args (d.calls i c hc).1))
        (Selection.written_call hc).1 y hy t ty
    · obtain ⟨q, v, fs, construct⟩ := initializer_construct hc
      have bare : SourceRecord.items c.bare = true := by
        rcases d.constTy with ⟨_, values⟩ | ⟨_, empty⟩
        · exact values_items _ _ values q c.bare v fs construct
        · rw [empty] at construct
          cases construct
      exact expansion good fmt e P adm
        (seats_of_root (fun _ => initializer_root hc) (.inr ⟨rfl, rfl⟩) (items_args bare))
        (Selection.written_ctor hc) y hy t ty

theorem member_traced (good : Good base) (fmt : SourceFormat base.p) (rd : Scope.RecordAt base sc)
    {a : Argument} (h : MemberUse sc s a) {t : CArg} (top : Top a t) : ConstFrom sc t := by
  obtain ⟨_, gi, g, hg, r, isc, group, mem, hm, w, b, hw, item, hs⟩ := h
  have d := shaped (record_shape fmt rd)
  have kind : g.kind = "interface" :=
    introduction_kind (SourceRecord.generic_ok d.generics (List.mem_of_getElem? hg)) group
  obtain ⟨ri, adm⟩ := memberAdmits rd hg kind group
  have di := shaped (record_shape fmt ri)
  rcases substitute_top top b hs with ⟨t', top', rfl⟩ | ⟨y, hy, ty⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact item_traced good fmt adm
      (seat_of_root (fun _ => member_root hm hp) (signature_shape (di.members mem hm) hp) _)
      (Selection.written_member hm hw) item top'
  · obtain ⟨k, rfl⟩ := forwards_top hy ty
    exact .param k

theorem use_traced (good : Good base) (fmt : SourceFormat base.p) (rd : Scope.RecordAt base sc)
    (plain : EntriesSeated sc) {a : Argument} (h : (∃ s, Use sc s a) ∨ SignatureItem sc a)
    {t : CArg} (top : Top a t) : ConstFrom sc t := by
  have d := shaped (record_shape fmt rd)
  have adm := selfAdmits rd
  rcases h with ⟨s, call | member | ⟨pt, w, written, item⟩ | ⟨id, xs, hc, rfl⟩⟩ | signature
  · exact call_traced good fmt d adm call top
  · exact member_traced good fmt rd member top
  · refine item_traced good fmt adm (written_seat d plain written) ?_ item top
    rcases written with hr | ⟨_, e, he, _, rfl⟩
    · exact Selection.written_expansion hr
    · exact Selection.written_entry he
  · exact construction_traced good fmt d adm hc top
  · rcases signature with member | ⟨w, hw, item⟩
    · exact member_traced good fmt rd member top
    · rcases List.mem_append.mp hw with sig | formal
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp sig
        refine item_traced good fmt adm
          (seat_of_root (s0 := sc.d.site) (fun _ => header_mem ?_) (signature_shape d.signature hp) _) ?_ item top
        · simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, List.mem_append]
          exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))))
        · apply Selection.written_raw (pt := none) (s := sc.d.site)
          simp only [rawItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append]
          exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
            (List.mem_map.mpr ⟨p, hp, rfl⟩))))))))))
      · obtain ⟨sig, hs, mem⟩ := List.mem_flatMap.mp formal
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
        obtain ⟨g, hg, hsig⟩ := List.mem_filterMap.mp hs
        refine item_traced good fmt adm (seat_of_root (fun _ => formal_root hs hp)
          (signature_shape (fn_generic (SourceRecord.generic_ok d.generics hg) hsig) hp) _) ?_ item top
        apply Selection.written_raw (pt := none) (s := sc.d.site)
        simp only [rawItems, nonInitializerItems, List.mem_append]
        exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, formal, rfl⟩)))))

theorem constant_scope {src : NameScope} {s : Site} (h : (s, src) ∈ constantSources sc) :
    ∃ m n, constantScope sc m n = some src := by
  obtain ⟨⟨i, st⟩, _, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨pl, _, he⟩ := List.mem_filterMap.mp hr
  split at he
  next m name d _ =>
    obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp he
    cases eq
    exact ⟨m, name, ha⟩
  · contradiction

theorem constant_traced (good : Good base) (fmt : SourceFormat base.p) (rd : Scope.RecordAt base sc)
    (home : sc = base) {s : Site} {src : NameScope} (hs : (s, src) ∈ constantSources sc) {a : Argument}
    (item : ItemAt src none src.d.site src.d.constTy a) {t : CArg} (top : Top a t) :
    ClosedConst base.pr base.l3 base.p t := by
  obtain ⟨u, v⟩ := rd.selected
  have vs := v.constant hs
  obtain ⟨m, n, target⟩ := constant_scope hs
  have selected : src.m ∈ sc.p.unitModules := by
    have formed : Modules.boundUnit sc.p = .ok u := v.formed
    simp only [Modules.Program.unitModules, formed]
    exact vs.home
  subst home
  obtain ⟨rs, kind⟩ := Scope.constantRecord target selected
  have adm := closedAdmits fmt rs (.inl kind)
  have ds := shaped (record_shape fmt rs)
  refine item_traced good fmt adm (seat_of_root (s0 := src.d.site) (fun ne => constTy_root ne) ?_ _)
    (Selection.written_const _) item top
  rcases ds.constTy with ⟨tt, _⟩ | ⟨empty, _⟩
  · exact .inl tt
  · exact .inr (.inr (.inr (.inr empty)))

end Traced
end L3

open L3 L3.Traced in
/-- #1553, from the declaration facts. -/
theorem constsTraced_of (sources : ConstApplicationSources) : ConstsTraced := by
  intro pr l3 sel p u pass m hm f d hd sc
  have home : Scope.RecordAt sc sc := ⟨m, hm, f, d, hd, rfl⟩
  have good : Good sc := by
    intro x rx
    obtain ⟨m', hm', f', d', hd', rfl⟩ := rx
    exact ⟨sources pr l3 sel p u pass m' hm' f' d' hd',
      _, (constArgumentSources pr l3 p m' hm' f' d' hd').2.2.2⟩
  have fmt : SourceFormat sc.p := pass.source
  have reports := (moduleReportSources pr l3 sel p u pass m hm).2
  have plain : EntriesSeated sc :=
    entries_seated rfl (shaped (record_shape fmt home)) (reports.declarations f d hd).arguments
      (Resolution.names pass.source reports hd)
  refine ⟨?_, ?_⟩
  · intro a use c sub
    obtain ⟨t, top, op⟩ := split_subterm sub c rfl
    exact op.traced (use_traced good fmt home plain use top)
  · intro s src hs a item c sub
    obtain ⟨t, top, op⟩ := split_subterm sub c rfl
    exact op.closed (constant_traced good fmt home rfl hs item top)

/-- `RootArgumentsLiteral` from the premises still open: the application
sources (#1379), quiet boundary consts (#1658, after the slot cover of #1672) and the module verdicts. -/
example (sources : ConstApplicationSources) (boundary : BoundaryConstsQuiet)
    (verdicts : ModuleVerdictSources) : RootArgumentsLiteral :=
  rootArgumentsLiteral_of (constsTraced_of sources) boundary verdicts inventoryConditionsGiveOnce

end Kernel
