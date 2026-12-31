module

public import Whitefoot.TypeProof.ApplicationItems
public import Whitefoot.TypeProof.Shapes

/-! # The application projection of FN-3 expansion

The shape reader gives each type without its function arguments. A
binding's application supplies type and const arguments. Its entries are
functions, so they contribute nothing to this projection. The stable table lets us follow the derivation in the scope of each declaration.
-/

@[expose] public section


namespace Kernel.L3.BindingProjection

open Modules (DeclRef DeclView Site TyW WTok)

variable {sc src dst : NameScope} {pt : Point} {s : Site} {ws : List TyW}
  {xs ys : List Argument} {w : TyW} {t : Ty} {q : Modules.Path} {r : DeclRef} {b : DeclView}

/-! ## The ordered projection -/

def column : Argument → Option TArg
  | .constant c => some (.c c)
  | a => (typePart a).map fun t => .ty (strip t)

def project (xs : List Argument) : List TArg := xs.filterMap column

theorem project_append (xs ys : List Argument) :
    project (xs ++ ys) = project xs ++ project ys := List.filterMap_append

theorem project_forwards (sc : NameScope) (i : Nat) (g : Modules.Generic) :
    project (forwards sc i g) = g.binders.map fun b =>
      if Modules.isTypeId b then TArg.ty (.param (typeParamIndex sc.d b))
      else TArg.c (.param (constParamIndex sc.d b)) := by
  rw [forwards, project_append]
  have empty : project ((Modules.indexed (fnBinders sc)).filterMap fun (j, n) =>
      if n.startsWith s!"#{i}." then some (Argument.fnParam j) else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨⟨j, n⟩, _, eq⟩ := List.mem_filterMap.mp ha
    dsimp only at eq
    split at eq <;> cases eq
    rfl
  rw [empty, List.append_nil]
  generalize g.binders = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold project at *
    cases h : Modules.isTypeId b <;> simp [h, column, typePart, strip, ih]

theorem projected_columns (xs : List Argument) :
    ((project xs).filterMap fun | .ty t => some t | _ => none) = (typeParts xs).map strip ∧
    ((project xs).filterMap fun | .c c => some c | _ => none) = constants xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    unfold project constants at *
    cases a <;> simp [List.filterMap_cons, column, typePart, typeParts, ih.1, ih.2]

def NoFunctions (xs : List Argument) : Prop := ∀ a ∈ xs, a.kind ≠ .fn

theorem no_functions (h : xs.map (some ·.kind) = interfacePositions b) : NoFunctions xs := by
  intro a ha fn
  have mem : some a.kind ∈ xs.map (some ·.kind) := List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [fn, h, interfacePositions] at mem
  obtain ⟨g, _, eq⟩ := List.mem_map.mp mem
  split at eq
  · cases eq
  · split at eq <;> cases eq

theorem project_kinds (h : NoFunctions xs) : (project xs).map TArg.kind = xs.map Argument.kind := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold project at tail ⊢
    cases a <;> first | exact (head rfl).elim | simp [column, typePart, TArg.kind, Argument.kind, tail]

/-! ## Entry lists and interface headers -/

def Functions (ws : List TyW) : Prop :=
  ∀ w ∈ ws, ∃ q n a rest, w = .fnArg q n a :: rest

private theorem functions (h : Expands sc pt s ws xs) (tokens : Functions ws) :
    xs.length = ws.length ∧ ∀ a ∈ xs, a.kind = .fn := by
  induction h with
  | nil => simp
  | append sc pt s w ws xs ys _ _ ih more =>
    obtain ⟨n, a⟩ := ih (fun t ht => by
      obtain rfl := List.mem_singleton.mp ht
      exact tokens _ List.mem_cons_self)
    obtain ⟨m, b⟩ := more (fun t ht => tokens t (List.mem_cons_of_mem _ ht))
    refine ⟨by simp [n, m, Nat.add_comm], ?_⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (a z) (b z)
  | formal | function => simp [Argument.kind]
  | boundMember _ _ _ _ _ _ _ _ _ _ _ _ _ _ fn _ => simp [fn]
  | atom sc pt s w t a _ read _ _ =>
    obtain ⟨q, n, k, rest, rfl⟩ := tokens _ List.mem_cons_self
    exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ read).elim
  | _ =>
    obtain ⟨_, _, _, _, impossible⟩ := tokens _ List.mem_cons_self
    cases impossible

theorem entries (h : Expands sc pt s (b.entries.map entryItem) xs) :
    xs.length = b.entries.length ∧ ∀ a ∈ xs, a.kind = .fn := by
  have all : Functions (b.entries.map entryItem) := by
    intro w hw
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
    by_cases intact : EntryIntact e
    · rw [entryItem, ite_eq_left intact, entryStream]
      exact ⟨_, _, _, _, rfl⟩
    · rw [entryItem, ite_eq_right intact] at hw
      exact (h.noEmptyItem hw).elim
  simpa only [List.length_map] using functions h all

theorem project_entries (h : Expands sc pt s (b.entries.map entryItem) xs) :
    project xs = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  have k := (entries h).2 a ha
  cases a <;> first | rfl | contradiction

private theorem supplies_none (h : Expands sc pt s ws xs) (point : pt = none)
    (no : NoFunctions xs) : ws.any (suppliesFunction sc) = false := by
  induction h with
  | nil | const => rfl
  | append sc pt s w ws xs ys _ _ ih more =>
    have a := ih point (fun x hx => no x (List.mem_append_left _ hx))
    have b := more point (fun y hy => no y (List.mem_append_right _ hy))
    simpa [b] using a
  | formal | function => exact (no _ List.mem_cons_self rfl).elim
  | boundMember _ _ _ _ _ _ _ _ _ _ _ _ _ _ fn _ => exact (no _ List.mem_cons_self fn).elim
  | atom sc pt s w t a plain read _ _ =>
    subst pt
    cases w with
    | nil => rfl
    | cons tok ts =>
      cases tok with
      | fnArg => exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ read).elim
      | name q n =>
        have target : groupTarget sc none sc.d.site q = none := plain q n ts rfl
        simp [suppliesFunction, target]
      | _ => rfl
  | nominal sc pt s q _ _ _ _ _ _ _ _ plain _ _ _ _ =>
    subst pt
    change groupTarget sc none sc.d.site q = none at plain
    simp [suppliesFunction, plain]
  | group sc pt s q _ _ _ r d _ _ target _ _ =>
    subst pt
    change groupTarget sc none sc.d.site q = some (.iface r d) at target
    simp [suppliesFunction, target]
  | binding sc pt s q r b _ _ _ _ args es target _ _ _ _ _ _ expansion _ _ =>
    subst pt
    obtain ⟨len, kinds⟩ := entries expansion
    have empty : es = [] := by
      cases es with
      | nil => rfl
      | cons e es => exact (no e (List.mem_append_right _ List.mem_cons_self) (kinds _ List.mem_cons_self)).elim
    have noneLeft : b.entries = [] := List.length_eq_zero_iff.mp (by rw [← len, empty]; rfl)
    change groupTarget sc none sc.d.site q = some (.binding r b) at target
    simp [suppliesFunction, target, noneLeft]

/-! ## Type heads -/

/-- At a type root the reader does not expand a group at the head. -/
theorem scan_root (ok : shapeTy sc pt s w = .ok t) :
    ∃ m, (scan sc pt s false (w.length + 1) 1 w).run [] = .ok (([.ty t], []), m) := by
  unfold shapeTy at ok
  split at ok <;> try contradiction
  rename_i ty he
  cases ok
  unfold shapeArgs at he
  let op := bindingShapes (FullArguments.bound sc.p) sc
  change ((shapeItems op sc pt s false (w.length + 1) 1 w).run []).map Prod.fst = _ at he
  cases run : (shapeItems op sc pt s false (w.length + 1) 1 w).run [] with
  | error => rw [run] at he; cases he
  | ok result =>
    obtain ⟨⟨args, tail⟩, memo⟩ := result
    rw [run] at he
    cases he
    obtain ⟨m, done, _⟩ := items (sound (FullArguments.bound sc.p) sc) sc pt s false _ _ _
      (r := []) (empty sc) run
    exact ⟨m, done⟩

theorem scan_type (plain : ∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none)
    (ok : shapeTy sc pt s w = .ok t) :
    ∃ m, (scan sc pt s true (w.length + 1) 1 w).run [] = .ok (([.ty t], []), m) := by
  have same : scan sc pt s true (w.length + 1) 1 w = scan sc pt s false (w.length + 1) 1 w := by
    cases w with
    | nil => rfl
    | cons tok ts =>
      cases tok with
      | fnArg => exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ok).elim
      | name q n => simp only [scan, List.length_cons, shapeItems, plain q n ts rfl,
          Bool.false_eq_true, ↓reduceIte]
      | _ => simp only [scan, List.length_cons, shapeItems]
  rw [same]
  exact scan_root ok

theorem parsed_of {m m' : Memo} {n fuel : Nat} {ts : TyW} {as : List TArg}
    (ok : (scan sc pt s true fuel n ts).run m = .ok ((as, []), m')) :
    Parsed sc pt s true n ts as [] := by
  simpa only [List.append_nil] using (continues ok).replay []

theorem join {ts us : TyW} {n k : Nat} {as bs : List TArg}
    (first : Parsed sc pt s true n ts as []) (next : Parsed sc pt s true k us bs []) :
    Parsed sc pt s true (n + k) (ts ++ us) (as ++ bs) [] :=
  continues (first.run (ts.length + 1) (Nat.lt_succ_self _) []) us next

/-- The head identifies the declaration. Read its arguments in the
stable table to determine both columns, even when groups are nested. -/
theorem nominal_type {n : Nat} {rest : TyW} {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (plain : groupTarget sc pt s q = none)
    (take : takeItems (rest.length + 1) n rest = some (ws, []))
    (ok : shapeTy sc pt s (.name q n :: rest) = .ok (.named d ts cs fs))
    (parse : Parsed sc pt s true ws.length ws.flatten (project xs) []) :
    ts = (typeParts xs).map strip ∧ cs = constants xs ∧ fs = [] := by
  have flat : ws.flatten = rest := by simpa using Selection.partition_items take
  rw [flat, taken_count take] at parse
  obtain ⟨found, _, lookupEq, _⟩ := shapeTy_name ok
  obtain ⟨m, success⟩ := scan_type (by
    intro p k t eq
    cases eq
    exact plain) ok
  have sub := parse.run (rest.length + 1) (Nat.lt_succ_self _) []
  simp only [scan, List.length_cons, shapeItems, plain, ↓reduceIte, lookupEq] at success
  rw [StateT.run_bind, sub] at success
  change (Except.ok (([TArg.ty (namedTy found (project xs) sc)], []), []) :
    Except (Option Modules.Rejection) _) = .ok (([.ty (.named d ts cs fs)], []), m) at success
  have eq := TArg.ty.inj (List.cons.inj (Prod.mk.inj (Prod.mk.inj (Except.ok.inj success)).1).1).1
  obtain ⟨types, consts⟩ := projected_columns xs
  unfold namedTy at eq
  split at eq <;> cases eq <;> exact ⟨types, consts, rfl⟩

/-! ## Binding applications -/

private theorem located (h : scopeOf sc r b = some src) : src.d = b := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

private theorem application {target : Modules.Path} (loc : scopeOf sc r b = some src)
    (written : b.bindsTo = some (target, ws)) (dest : BindingTarget src target dst)
    (args : Expands src none (b.sitesAt 0 0 b.site).argument ws xs)
    (kinds : xs.map (some ·.kind) = interfacePositions dst.d)
    (members : b.entries.map (·.member) = dst.d.members.map (·.name))
    (parse : Parsed src none b.site true ws.length ws.flatten (project xs) []) :
    stable sc ⟨r, b⟩ = some (project xs) := by
  obtain ⟨ir, iface, targetEq, scope⟩ := dest
  have no := no_functions kinds
  have free := supplies_none args rfl no
  have order : (project xs).map (some ·.kind) = interfacePositions dst.d := by
    rw [← kinds]
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map some) (project_kinds no)
  rw [located scope] at order members
  change groupTarget src none b.site target = some (.iface ir iface) at targetEq
  have run := parse.run (ws.flatten.length + 1) (Nat.lt_succ_self _) []
  rw [scan, stable_scope loc] at run
  rw [fixed sc]
  apply step_ok.mpr
  refine ⟨[], ?_⟩
  have passes : ((scopeOf src ir iface).isNone ||
      b.entries.map (·.member) != iface.members.map (·.name) || ws.any (suppliesFunction src)) =
      false := by simp [scope, members, free]
  simp only [bindingShapeStep, loc, written, targetEq, passes, Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, use_ok.mpr run]
  change (if (!([] : TyW).isEmpty || (project xs).map (some ·.kind) != interfacePositions iface)
      then (throw none : ItemElab (List TArg)) else pure (project xs)).run [] = _
  rw [order]
  simp
  <;> rfl

private theorem project_function {a : Argument} (fn : a.kind = .fn) : project [a] = [] := by
  cases a <;> first | rfl | (cases fn; done)

private theorem atom_column {a : Argument} (part : typePart a = some t)
    (atom : ∀ d ts cs fs, t ≠ .named d ts cs fs) : project [a] = [.ty t] := by
  cases a <;> simp [typePart] at part <;> subst t <;>
    first
    | exact (atom _ _ _ _ rfl).elim
    | simp [project, column, typePart, strip]

/-- The site is the location for a diagnostic. A successful application
can use either the argument span or the binding's own span. -/
theorem parsed (h : Expands sc pt s ws xs) (site : Site) :
    Parsed sc pt site true ws.length ws.flatten (project xs) [] := by
  induction h generalizing site with
  | nil => exact Parsed.nil []
  | append sc pt s w ws xs ys _ _ first rest =>
    have head := first site
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
      List.length_nil] at head
    rw [List.flatten_cons, List.length_cons, project_append, Nat.add_comm]
    exact join head (rest site)
  | const sc pt s c a read =>
    apply parsed_of (m := []) (m' := []) (fuel := 2)
    simp only [List.length_cons, List.length_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, scan, shapeItems, elabConst_at_site read site]
    rfl
  | atom sc pt s w t a plain read atom part =>
    obtain ⟨m, ok⟩ := scan_type (s := site) (fun p n ts eq => plain p n ts eq) (shapeTy_at_site read site)
    rw [atom_column part atom]
    simpa using parsed_of ok
  | nominal sc pt s q n rest ws d ts cs fs xs plain take read _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := nominal_type plain take read (ih s)
    have head : ∀ q' n' ts, WTok.name q n :: rest = .name q' n' :: ts →
        groupTarget sc pt site q' = none := by
      intro q' n' ts eq
      cases eq
      exact plain
    obtain ⟨m, ok⟩ := scan_type head (shapeTy_at_site read site)
    simpa [project, column, typePart, strip_named] using parsed_of ok
  | formal sc pt s q a rest qualifier j take _ =>
    have replay := take_more take [] (show rest.length ≤ rest.length + 2 by omega)
    simp only [List.append_nil] at replay
    apply parsed_of (m := []) (m' := []) (fuel := rest.length + 2)
    simp only [scan, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil, shapeItems, Nat.add_zero, replay, ↓reduceIte]
    rfl
  | function sc pt s q n rest items target r args _ _ _ take _ _ =>
    have replay := take_more take [] (show rest.length ≤ rest.length + 2 by omega)
    simp only [List.append_nil] at replay
    apply parsed_of (m := []) (m' := []) (fuel := rest.length + 2)
    simp only [scan, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil, shapeItems, Nat.zero_add, replay, ↓reduceIte]
    rfl
  | boundMember sc pt s q r b j src args selected _ _ _ _ fn _ =>
    rw [project_function fn]
    apply parsed_of (m := []) (m' := []) (fuel := 2)
    simp only [scan, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil, shapeItems, takeItems, ↓reduceIte]
    rfl
  | group sc pt s q n rest items r d gi g target take introEq =>
    change groupTarget sc pt site q = some (.iface r d) at target
    have replay := take_more take [] (show rest.length ≤ rest.length + 2 by omega)
    simp only [List.append_nil] at replay
    rw [project_forwards]
    apply parsed_of (m := []) (m' := []) (fuel := rest.length + 2)
    simp only [scan, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil, shapeItems, replay, ↓reduceIte, target, introEq]
    simp
    <;> rfl
  | binding sc pt s q r b src target ws dst args es group loc written dest sub kinds members ent ih _ =>
    have known := application loc written dest sub kinds members (ih b.site)
    change groupTarget sc pt site q = some (.binding r b) at group
    rw [project_append, project_entries ent, List.append_nil]
    apply parsed_of (m := []) (m' := []) (fuel := 2)
    simp only [scan, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
      List.length_nil, shapeItems, group, ↓reduceIte, show (0 != 0) = false from rfl, Bool.false_eq_true,
      read, known]
    simp
    <;> rfl

/-- The one type a written type expands to has the type's shape. -/
theorem expanded_shape (h : Expands sc pt s [w] xs)
    (plain : ∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none)
    (ok : shapeTy sc pt s w = .ok t) : (typeParts xs).map strip = [t] := by
  obtain ⟨m, scanned⟩ := scan_type plain ok
  have read := (parsed h s).run (w.length + 1)
    (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact Nat.lt_succ_self _) []
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
    List.length_nil, Nat.zero_add] at read
  rw [scanned] at read
  have eq := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj read)).1).1
  rw [← (projected_columns xs).1, ← eq]
  rfl

/-- The application read by the checker from an empty cache. -/
theorem binding_application {target : Modules.Path} (loc : scopeOf sc r b = some src)
    (written : b.bindsTo = some (target, ws)) (dest : BindingTarget src target dst)
    (args : Expands src none (b.sitesAt 0 0 b.site).argument ws xs)
    (kinds : xs.map (some ·.kind) = interfacePositions dst.d)
    (members : b.entries.map (·.member) = dst.d.members.map (·.name)) :
    ∃ m, (bindingShapes (FullArguments.bound sc.p) sc r b).run [] = .ok (project xs, m) :=
  binding_ok (application loc written dest args kinds members (parsed args b.site))

end Kernel.L3.BindingProjection
