import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.ArgumentScopes
import Whitefoot.TypeProof.SelectedItems
import Whitefoot.TypeProof.ModuleFields

/-! # The binding paths of a complete argument list

Only a binding in the current list contributes its arguments to these
positions. A nested type or function argument has its own application.
Accessibility follows from the expansion itself, including on records
for which no global binding graph has been checked. -/

namespace Kernel.L3.ConstPaths

open Modules (DeclRef DeclView Site TyW WTok)
open FullArguments (Key key source_key)

variable {sc src : NameScope} {pt : Point} {s : Site} {ws : List TyW}
  {x y z : Key} {ds : List Key} {xs : List Argument}

/-- Information about introductions needed at this level only. -/
def Forwarding (sc : NameScope) (pt : Point) (ws : List TyW) : Prop :=
  ∀ (q : Modules.Path) (args : List TyW) r i g,
    (.name q args.length :: args.flatten) ∈ ws →
    introductionOf sc r args = some (i, g) →
    args = g.binders.map binderItem ∧ ForwardedNames sc pt g

private def Picks (sc : NameScope) (pt : Point) (ws : List TyW) (k : Key) : Prop :=
  ∃ q r b src, [.name q 0] ∈ ws ∧ groupTarget sc pt default q = some (.binding r b) ∧
    scopeOf sc r b = some src ∧ key src = k

private def Child (base : NameScope) (x y : Key) : Prop :=
  ∃ q args, y.d.bindsTo = some (q, args) ∧ Picks (y.scope base) none args x

private inductive Chain (r : Key → Key → Prop) : Key → Key → Prop where
  | refl {x : Key} : Chain r x x
  | step {x y z : Key} : Chain r x y → r y z → Chain r x z

private theorem Chain.prepend {r : Key → Key → Prop} (path : Chain r y z) (edge : r x y) :
    Chain r x z := by
  induction path with
  | refl => exact .step .refl edge
  | step _ h ih => exact .step (ih edge) h

-- Rotate a purported cycle by one edge and use accessibility at the child.
private theorem no_return {r : Key → Key → Prop} (a : Acc r z) :
    ∀ y, r y z → ¬ Chain r z y := by
  induction a with
  | intro z _ ih =>
    intro y edge path
    cases path with
    | refl => exact ih _ edge _ edge .refl
    | step tail last => exact ih _ edge _ last (tail.prepend edge)

private def Available (sc : NameScope) (pt : Point) (ws : List TyW) (ds : List Key) : Prop :=
  ∀ y, Picks sc pt ws y → ∀ x, Chain (Child sc) x y → x ∈ ds

private theorem Picks.mem (pick : Picks sc pt ws x) : x ∈ constDeclarations sc.p := by
  obtain ⟨_, _, _, _, _, _, scope, rfl⟩ := pick
  exact (source_key scope).2.2

private theorem initial : Available sc pt ws (constDeclarations sc.p) := by
  intro y pick x path
  have h := pick.mem
  clear pick
  induction path with
  | refl => exact h
  | step _ edge ih =>
    obtain ⟨_, _, _, next⟩ := edge
    exact ih next.mem

private theorem Picks.mono {us : List TyW} (h : ws ⊆ us) (pick : Picks sc pt ws x) :
    Picks sc pt us x := by
  obtain ⟨q, r, b, t, mem, rest⟩ := pick
  exact ⟨q, r, b, t, h mem, rest⟩

private theorem descend {before after : List Key} {args : List TyW} {target : Modules.Path}
    (same : (key src).scope sc = src) (written : src.d.bindsTo = some (target, args))
    (acc : Acc (Child sc) (key src))
    (haveKeys : ∀ x, Chain (Child sc) x (key src) → x ∈ before ++ key src :: after) :
    Available src none args (before ++ after) := by
  intro y pick x path
  have edge : Child sc y (key src) := ⟨target, args, written, by rwa [same]⟩
  have rel : Child src = Child sc := by
    conv => lhs; rw [← same]
    rfl
  rw [rel] at path
  have mem := haveKeys x (.step path edge)
  rcases List.mem_append.mp mem with left | right
  · exact List.mem_append.mpr (.inl left)
  · rcases List.mem_cons.mp right with eq | tail
    · subst x
      exact (no_return acc y edge path).elim
    · exact List.mem_append.mpr (.inr tail)

/-! ## Agreement in a binding's own scope -/

private theorem interface_lookup {q : Modules.Path} {r : DeclRef} {d : DeclView}
    (locals : sc.locals = localsOf sc.d) (empty : sc.d.header.generics = [])
    (group : groupTarget sc none default q = some (.iface r d)) :
    lookup sc (constNominalUse q none) = .ok (.target (.decl r d) .interface) := by
  have selected : ∃ cls, lookup sc (groupUse q none default) = .ok (.target (.decl r d) cls) ∧
      d.kind = .interface := by
    unfold groupTarget at group
    split at group <;> try contradiction
    rename_i t a cls h
    split at group
    · cases group
    · split at group <;> try contradiction
      rename_i hk
      have kind : a.kind = .interface := by
        cases e : a.kind <;> rw [e] at hk <;> first | rfl | contradiction
      cases group
      exact ⟨cls, h, kind⟩
  obtain ⟨cls, found, kind⟩ := selected
  have resolved : PartTypes.resolved sc q = some (.decl r d) :=
    (PartTypes.target_source rfl found).1
  have free : ∀ pred : LocalDecl → Bool,
      (((sc.locals.filter pred).map Found.local).filter
        (fun x => [DeclClass.interface, .genericType, .nominalType].contains x.cls)) = [] := by
    intro pred
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    have h := (List.mem_filter.mp hl).1
    rw [locals] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have ne : a.sort ≠ .typeParam := by
      intro eq
      have bad := ModuleFields.local_binder (by simp [empty]) ha eq
      rw [empty] at bad
      contradiction
    have clsEq : (Found.local a.decl).cls = localClass a.sort := by
      cases hp : a.pos <;> simp [Found.cls, Modules.LocalName.decl, hp]
    rw [clsEq]
    cases hs : a.sort <;> first | decide | exact (ne hs).elim
  cases hs : q.single? with
  | none =>
    simp only [PartTypes.resolved, hs] at resolved
    simp only [lookup, constNominalUse, typeNameUse, hs, NameDomain.moduleDomains,
      List.filterMap_cons, List.filterMap_nil, resolved, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, targetClasses, kind, kindClasses]
    rfl
  | some name =>
    simp only [PartTypes.resolved, hs] at resolved
    simp only [lookup, constNominalUse, typeNameUse, hs, show (NameDomain.nominal == .label) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, NameScope.candidates, List.filter_append, free, List.nil_append,
      moduleCandidates, NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, resolved,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, targetClasses, kind, kindClasses]
    rfl

/-! ## Descent and independent reuse -/

private def Ready (sc : NameScope) (pt : Point) (ws : List TyW) : Prop :=
  (∀ k, Picks sc pt ws k → Acc (Child sc) k) ∧
  (CompleteRecords sc.p → Forwarding sc pt ws →
    ∀ ds, Available sc pt ws ds → ConstSourceInputs sc pt ds ws)

private theorem ordinary {w : TyW}
    (plain : ∀ q n ts, w = WTok.name q n :: ts → groupTarget sc pt default q = none) :
    Ready sc pt [w] := by
  refine ⟨?_, fun _ _ _ _ => .ordinary plain .nil⟩
  rintro k ⟨q, r, b, t, mem, group, _⟩
  rw [plain q 0 [] (List.mem_singleton.mp mem).symm] at group
  cases group

private theorem cons {w : TyW} (first : Ready sc pt [w]) (rest : Ready sc pt ws) :
    Ready sc pt (w :: ws) := by
  constructor
  · rintro k ⟨q, r, b, t, mem, h⟩
    rcases List.mem_cons.mp mem with eq | later
    · exact first.1 k ⟨q, r, b, t, List.mem_singleton.mpr eq, h⟩
    · exact rest.1 k ⟨q, r, b, t, later, h⟩
  · intro records forward ds avail
    have sub {us : List TyW} (incl : us ⊆ w :: ws) (h : Ready sc pt us) :
        ConstSourceInputs sc pt ds us :=
      h.2 records (fun q args r i g m => forward q args r i g (incl m))
        ds (fun k pick => avail k (pick.mono incl))
    have tail := sub (us := ws) (fun _ m => List.mem_cons_of_mem _ m) rest
    have head := sub (us := [w]) (by simp) first
    cases head with
    | ordinary plain _ => exact .ordinary plain tail
    | forward group found args names _ => exact .forward group found args names tail
    | binding group scope written agree splitAt inside _ =>
      exact .binding group scope written agree splitAt inside tail

private theorem binding {q target : Modules.Path} {r : DeclRef} {b : DeclView}
    {args : List TyW} {dst : NameScope}
    (group : groupTarget sc pt default q = some (.binding r b))
    (scope : scopeOf sc r b = some src) (written : b.bindsTo = some (target, args))
    (selected : BindingTarget src target dst) (nested : Ready src none args) :
    Ready sc pt [[.name q 0]] := by
  obtain ⟨decl, same, _⟩ := source_key scope
  have body : src.d.bindsTo = some (target, args) := by rw [decl, written]
  have rel : Child src = Child sc := by
    conv => lhs; rw [← same]
    rfl
  have acc : Acc (Child sc) (key src) := by
    constructor
    rintro child ⟨path, items, h, pick⟩
    change src.d.bindsTo = _ at h
    rw [body] at h
    cases h
    rw [same] at pick
    rw [← rel]
    exact nested.1 _ pick
  constructor
  · rintro k ⟨path, _, _, t, mem, chosen, read, rfl⟩
    cases List.mem_singleton.mp mem
    rw [group] at chosen
    cases chosen
    rw [scope] at read
    cases read
    exact acc
  · intro records _ ds avail
    have selectedHere : SelectsBinding sc pt default [[.name q 0]] r b src :=
      ⟨_, List.mem_cons_self, q, List.mem_cons_self, group, scope⟩
    have closed : src.d.header.generics = [] := by
      rw [decl]
      exact records.closedBindings (sc := sc) pt default _ b (.here _ _ _ _ _ _ _ selectedHere)
    have noForward : Forwarding src none args := by
      intro path items ref i g _ found
      simp [introductionOf, introductions, closed, Modules.indexed] at found
    have localScope : src.locals = localsOf src.d := by
      rw [← same]
      rfl
    obtain ⟨ir, iface, named, _⟩ := selected
    rw [group_site] at named
    have keep := avail (key src) ⟨q, r, b, src, List.mem_cons_self, group, scope, rfl⟩
    obtain ⟨before, after, eq⟩ := List.append_of_mem (keep _ .refl)
    refine .binding group scope written
      ⟨ir, iface, .interface, named, interface_lookup localScope closed named⟩ eq ?_ .nil
    rw [eq] at keep
    exact nested.2 (by rw [(binding_source selectedHere).1]; exact records) noForward _
      (descend same body acc keep)

private theorem ready (e : Expands sc pt s ws xs) : Ready sc pt ws := by
  induction e with
  | nil =>
    refine ⟨?_, fun _ _ _ _ => .nil⟩
    rintro _ ⟨_, _, _, _, mem, _⟩
    contradiction
  | append _ _ _ _ _ _ _ _ _ ih more => exact cons ih more
  | const | formal | function | boundMember =>
    exact ordinary (by intro _ _ _ h; cases h)
  | atom sc pt s w _ _ plain _ _ =>
    apply ordinary
    intro q n ts h
    rw [← group_site sc pt s]
    exact plain q n ts h
  | nominal sc pt s q _ _ _ _ _ _ _ plain _ _ _ _ =>
    rw [group_site] at plain
    exact ordinary (by rintro _ _ _ ⟨⟩; exact plain)
  | binding _ _ _ _ _ _ _ _ _ _ _ _ group scope target dst _ _ _ _ ih _ =>
    rw [group_site] at group
    exact binding group scope target dst ih
  | group sc pt s q n ts args r d i g group take found =>
    rw [group_site] at group
    have tokens : args.flatten = ts := by simpa using Selection.partition_items take
    have len := taken_count take
    subst ts n
    constructor
    · rintro _ ⟨path, _, _, _, mem, chosen, _⟩
      have heads := (List.cons.inj (List.mem_singleton.mp mem)).1
      injection heads with eq _
      subst path
      rw [group] at chosen
      cases chosen
    · intro _ forward _ _
      obtain ⟨written, names⟩ := forward q args r i g List.mem_cons_self found
      exact .forward group found written names .nil

theorem inputs (records : CompleteRecords sc.p) (forward : Forwarding sc pt ws)
    (e : Expands sc pt s ws xs) :
    ConstSourceInputs sc pt (constDeclarations sc.p) ws :=
  (ready e).2 records forward _ initial

end Kernel.L3.ConstPaths
