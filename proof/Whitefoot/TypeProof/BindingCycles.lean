import Whitefoot.TypeProof.WrittenCycles
import Whitefoot.Modules.Acyclic
import Whitefoot.TypeProof.Names

/-! # FN-3 condition 7

A reported cycle starts with an edge, even when it returns immediately.
Only the direction from a written walk to a report needs to know that
a walk returning to its module never left it. -/

namespace Kernel
namespace L3.BindingCycles

open Modules (DeclRef DeclView FileId ModId Params Site TyW)
open WrittenCycles (Along)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m n : ModId} {sc : NameScope}
  {d : DeclView} {x y z start : DeclRef}

/-! ## The written edges -/

private abbrev named (sc : NameScope) (s : Site) (w : TyW) : List DeclRef :=
  w.filterMap fun
    | .name q 0 =>
      match lookup sc (groupUse q none s) with
      | .ok (.target (.decl r b) _) => if b.kind == .binding then some r else none
      | _ => none
    | _ => none

private theorem named_iff {s : Site} {w : TyW} :
    y ∈ named sc s w ↔
      ∃ q b, Modules.WTok.name q 0 ∈ w ∧ groupTarget sc none s q = some (.binding y b) := by
  rw [named, List.mem_filterMap]
  constructor
  · rintro ⟨tok, mem, h⟩
    split at h <;> try contradiction
    rename_i q
    split at h <;> try contradiction
    rename_i r b c get
    split at h <;> try contradiction
    rename_i kind
    cases h
    exact ⟨q, b, mem, by simp only [groupTarget, get, kind, ite_true]⟩
  · rintro ⟨q, b, mem, h⟩
    refine ⟨.name q 0, mem, ?_⟩
    unfold groupTarget at h
    split at h <;> try contradiction
    rename_i get
    repeat' split at h
    all_goals cases h
    simp only [*, ite_true]

private theorem member_iff {pt : Point} {s : Site} {q : Modules.Path} :
    bindingMemberDependency sc pt s q = some y ↔ ∃ b j, DeclaredMember sc pt s q y b j := by
  constructor
  · intro h
    unfold bindingMemberDependency at h
    split at h <;> try contradiction
    rename_i r b group
    obtain ⟨i, decl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, idx, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨b, j, DeclaredMember.of_interface group decl idx⟩
  · rintro ⟨b, j, group, src, target, args, ir, i, loc, app, found, idx⟩
    have decl : declaredBindingInterface sc y b = some i :=
      declaredBindingInterface_iff.mpr ⟨src, target, args, ir, loc, app, found⟩
    simp [bindingMemberDependency, group, decl, idx]

private theorem raw_iff :
    y ∈ (rawTokens d).filterMap (fun (pt, s, q, _, a, _) =>
      if a == 0 then bindingMemberDependency sc pt s q else none) ↔
    ∃ pt s q k rest, (pt, s, q, k, 0, rest) ∈ rawTokens d ∧
      ∃ b j, DeclaredMember sc pt s q y b j := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨pt, s, q, k, a, rest⟩, ht, h⟩
    cases a with
    | zero => exact ⟨pt, s, q, k, rest, ht, member_iff.mp h⟩
    | succ a => simp at h
  · rintro ⟨pt, s, q, k, rest, ht, h⟩
    exact ⟨(pt, s, q, k, 0, rest), ht, member_iff.mpr h⟩

private theorem deps_iff :
    y ∈ bindingDeps sc d ↔
      (∃ w s, ((s = d.site ∧ ∃ iface items, d.bindsTo = some (iface, items) ∧ w ∈ items) ∨
        (∃ e ∈ d.entries, s = e.site ∧ w ∈ e.qualifier ++ e.targs)) ∧
        ∃ q b, Modules.WTok.name q 0 ∈ w ∧ groupTarget sc none s q = some (.binding y b)) ∨
      (∃ e ∈ d.entries, e.qualifier = [] ∧ ∃ b j, DeclaredMember sc none e.site e.fn y b j) ∨
      (∃ pt s q k rest, (pt, s, q, k, 0, rest) ∈ rawTokens d ∧
        ∃ b j, DeclaredMember sc pt s q y b j) := by
  change y ∈ ((d.bindsTo.map (·.2)).getD []).flatMap (named sc d.site) ++
    d.entries.flatMap (fun e =>
      (if e.qualifier.isEmpty then (bindingMemberDependency sc none e.site e.fn).toList else []) ++
      (e.qualifier ++ e.targs).flatMap (named sc e.site)) ++
    (rawTokens d).filterMap (fun (pt, s, q, _, a, _) =>
      if a == 0 then bindingMemberDependency sc pt s q else none) ↔ _
  simp only [List.mem_append, List.mem_flatMap, named_iff, raw_iff]
  constructor
  · rintro ((⟨w, hw, h⟩ | ⟨e, he, h | ⟨w, hw, h⟩⟩) | raw)
    · cases eq : d.bindsTo with
      | none => simp [eq] at hw
      | some pair =>
        exact .inl ⟨w, _, .inl ⟨rfl, pair.1, pair.2, rfl, by simpa [eq] using hw⟩, h⟩
    · split at h
      · rename_i empty
        exact .inr (.inl ⟨e, he, by simpa using empty, member_iff.mp (by simpa using h)⟩)
      · contradiction
    · exact .inl ⟨w, _, .inr ⟨e, he, rfl, hw⟩, h⟩
    · exact .inr (.inr raw)
  · rintro (⟨w, s, (⟨rfl, iface, items, eq, hw⟩ | ⟨e, he, rfl, hw⟩), h⟩ |
      ⟨e, he, empty, h⟩ | raw)
    · exact .inl (.inl ⟨w, by simpa [eq] using hw, h⟩)
    · exact .inl (.inr ⟨e, he, .inr ⟨w, hw, h⟩⟩)
    · exact .inl (.inr ⟨e, he, .inl (by simp [empty, member_iff.mpr h])⟩)
    · exact .inr raw

private theorem member_along (res : LookupExtendsResolve) {pt : Point} {s : Site}
    {q : Modules.Path} {name : String} {j : Nat}
    (get : DeclaredMember sc pt s q (.decl n name) d j) :
    Along sc.p sc.m n := by
  have h := get.1
  unfold fnArgGroup at h
  obtain ⟨_, _, target⟩ := Option.bind_eq_some_iff.mp h
  exact WrittenCycles.binding_along res target

private theorem step_along (res : LookupExtendsResolve) {a b : String}
    (h : BindingStep pr l3 p (.decl m a) (.decl n b)) : Along p m n := by
  obtain ⟨_, _, f, d, _, _, eq, h⟩ := h
  cases eq
  rcases h with ⟨_, _, _, _, _, _, get⟩ | ⟨_, _, _, _, _, get⟩ | ⟨_, _, _, _, _, _, _, _, get⟩
  · exact WrittenCycles.binding_along res get
  · exact member_along res get
  · exact member_along res get

private theorem walk_along (res : LookupExtendsResolve) (hm : m ∈ p.unitModules)
    {a : String} (w : Walk (BindingStep pr l3 p) x (.decl m a)) :
    ∃ n ∈ p.unitModules, ∃ b, x = .decl n b ∧ Along p n m := by
  generalize e : DeclRef.decl m a = dst at w
  induction w with
  | refl => exact ⟨m, hm, a, e.symm, .inl rfl⟩
  | next x y _ h _ ih =>
    obtain ⟨n, _, b, rfl, tail⟩ := ih e
    have src := h
    obtain ⟨k, hk, f, d, _, _, rfl, _⟩ := src
    exact ⟨k, hk, d.name, rfl, (step_along res h).trans tail⟩

/-! ## The module's search graph -/

private abbrev Rows := List (NameScope × DeclView)

private abbrev rows (pr : Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Rows :=
  (moduleDecls p m).map fun (f, d) => (NameScope.of pr l3 p m f d, d)

private abbrev refOf (sc : NameScope) (d : DeclView) := DeclRef.decl sc.m d.name

private abbrev deps (ds : Rows) (x : DeclRef) : List DeclRef :=
  ((ds.find? fun (sc, d) => d.kind == .binding && refOf sc d == x).map
    fun (sc, d) => bindingDeps sc d).getD []

private abbrev keys (ds : Rows) := ds.map fun (sc,d) => refOf sc d

private theorem binding_kind {k : Modules.DeclKind} (h : (k == .binding) = true) :
    k = .binding := by
  cases k <;> first | rfl | contradiction

private theorem selected {ds : Rows} (h : y ∈ deps ds x) :
    ∃ sc d, (sc,d) ∈ ds ∧ d.kind = .binding ∧ refOf sc d = x ∧ y ∈ bindingDeps sc d := by
  unfold deps at h
  cases eq : ds.find? (fun (sc, d) => d.kind == .binding && refOf sc d == x) with
  | none => simp [eq] at h
  | some pair =>
    obtain ⟨sc,d⟩ := pair
    have test := List.find?_some eq
    change (d.kind == .binding && refOf sc d == x) = true at test
    obtain ⟨k, r⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨sc, d, List.mem_of_find?_eq_some eq, binding_kind k,
      eq_of_beq r, by simpa only [eq, Option.map_some, Option.getD_some] using h⟩

private theorem step_of_mem (hm : m ∈ p.unitModules) (h : y ∈ deps (rows pr l3 p m) x) :
    BindingStep pr l3 p x y := by
  obtain ⟨sc, d, mem, kind, rfl, edge⟩ := selected h
  obtain ⟨⟨f, d'⟩, hd, eq⟩ := List.mem_map.mp mem
  obtain ⟨hs, hd'⟩ := Prod.mk.inj eq
  subst sc d
  exact ⟨m, hm, f, d', hd, kind, rfl, deps_iff.mp edge⟩

private theorem in_inventory {f : FileId} (mem : (f,d) ∈ moduleDecls p m) (k : d.kind = .binding) :
    (f,d) ∈ Modules.inventory p m := by
  have keep : (d.kind != .func) = true := by rw [k]; rfl
  exact List.mem_filter.mpr ⟨mem, by simp [keep]⟩

private theorem mem_of_step (unique : Modules.InventoryOnce p m) {a : String}
    (h : BindingStep pr l3 p (.decl m a) y) : y ∈ deps (rows pr l3 p m) (.decl m a) := by
  obtain ⟨k, _, f, d, hd, kind, eq, edge⟩ := h
  obtain ⟨em, ea⟩ := DeclRef.decl.inj eq
  subst k a
  let sc := NameScope.of pr l3 p m f d
  have mem : (sc,d) ∈ rows pr l3 p m := List.mem_map.mpr ⟨(f,d), hd, rfl⟩
  unfold deps
  cases get : (rows pr l3 p m).find?
      (fun (s, e) => e.kind == .binding && refOf s e == .decl m d.name) with
  | none =>
    have miss := List.find?_eq_none.mp get (sc,d) mem
    simp [kind, sc, refOf, NameScope.of] at miss
    contradiction
  | some pair =>
    obtain ⟨s, e⟩ := pair
    have test := List.find?_some get
    obtain ⟨⟨g, b⟩, hb, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some get)
    obtain ⟨hs, he⟩ := Prod.mk.inj eq
    subst s e
    change (b.kind == .binding && DeclRef.decl m b.name == .decl m d.name) = true at test
    obtain ⟨kb, name⟩ := Bool.and_eq_true_iff.mp test
    have k := binding_kind kb
    have eq := unique _ (in_inventory hb k) _ (in_inventory hd kind)
      (DeclRef.decl.inj (eq_of_beq name)).2 (by simp [kind, k])
    cases eq
    exact deps_iff.mpr edge

private abbrev Edge (ds : Rows) (x y : DeclRef) := y ∈ deps ds x

/-- The first edge and every subsequent edge of a return are visible
to the search in the module of the start. -/
private theorem local_return (res : LookupExtendsResolve) (acyclic : Modules.AcceptedGraphAcyclic)
    (hm : m ∈ p.unitModules) (unique : Modules.InventoryOnce p m) {a b : String}
    (h : BindingStep pr l3 p (.decl m a) y) (w : Walk (BindingStep pr l3 p) y (.decl m b)) :
    Edge (rows pr l3 p m) (.decl m a) y ∧
    Walk (Edge (rows pr l3 p m)) y (.decl m b) := by
  have unit : ∃ u, Modules.boundUnit p = .ok u := by
    unfold Modules.Program.unitModules at hm
    split at hm
    · exact ⟨_, by assumption⟩
    all_goals contradiction
  obtain ⟨u, hu⟩ := unit
  generalize eq : DeclRef.decl m b = dst at w
  induction w generalizing a with
  | refl => exact ⟨mem_of_step unique h, .refl _⟩
  | next y z dst e tail ih =>
    subst dst
    obtain ⟨n, hn, name, rfl, back⟩ := walk_along res hm (.next y z _ e tail)
    have same := WrittenCycles.same_module acyclic hu hm hn (step_along res h) back
    subst n
    obtain ⟨edge, rest⟩ := ih e rfl
    exact ⟨mem_of_step unique h, .next _ _ _ edge rest⟩

/-! ## One breadth-first round -/

private abbrev Paths := List (List DeclRef)

private abbrev extend (ds : Rows) (seen : List DeclRef) (ps : Paths) : Paths :=
  ps.flatMap fun path =>
    ((path.head?.map (deps ds)).getD []).filterMap fun z =>
      if seen.contains z then none else some (z :: path)

private abbrev keep (acc : Paths) (path : List DeclRef) : Paths :=
  if acc.any (·.head? == path.head?) then acc else acc ++ [path]

private abbrev heads (ps : Paths) := ps.filterMap (·.head?)

variable {ds : Rows} {ps : Paths} {seen path : List DeclRef}

private theorem retained {acc : Paths} (h : path ∈ ps.foldl keep acc) :
    path ∈ acc ∨ path ∈ ps := by
  induction ps generalizing acc with
  | nil => exact .inl h
  | cons a ps ih =>
    rcases ih (acc := keep acc a) h with ha | hm
    · unfold keep at ha
      split at ha
      · exact .inl ha
      · rcases List.mem_append.mp ha with old | eq
        · exact .inl old
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp eq)))
    · exact .inr (List.mem_cons_of_mem _ hm)

private theorem keep_heads {acc : Paths} (h : x ∈ heads acc ∨ x ∈ heads ps) :
    x ∈ heads (ps.foldl keep acc) := by
  induction ps generalizing acc with
  | nil => simpa [heads] using h
  | cons a ps ih =>
    apply ih (acc := keep acc a)
    rcases h with old | new
    · left
      unfold keep
      split
      · exact old
      · obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp old
        exact List.mem_filterMap.mpr ⟨q, List.mem_append.mpr (.inl hq), eq⟩
    · obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp new
      rcases List.mem_cons.mp hp with rfl | later
      · left
        unfold keep
        split
        · rename_i hit
          obtain ⟨q, hq, test⟩ := List.any_eq_true.mp hit
          exact List.mem_filterMap.mpr ⟨q, hq, (eq_of_beq test).trans eq⟩
        · exact List.mem_filterMap.mpr ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), eq⟩
      · exact .inr (List.mem_filterMap.mpr ⟨p, later, eq⟩)

private abbrev fresh (ds : Rows) (seen : List DeclRef) (ps : Paths) :=
  (extend ds seen ps).foldl keep []

private theorem discover (hx : x ∈ heads ps) (e : Edge ds x y) (new : y ∉ seen) :
    y ∈ heads (fresh ds seen ps) := by
  obtain ⟨p, hp, head⟩ := List.mem_filterMap.mp hx
  apply keep_heads
  right
  refine List.mem_filterMap.mpr ⟨y :: p, List.mem_flatMap.mpr ⟨p, hp, ?_⟩, rfl⟩
  exact List.mem_filterMap.mpr ⟨y, by simpa [head] using e, by simp [new]⟩

/-! ## Every returned path consists of written edges -/

private theorem snoc {step : DeclRef → DeclRef → Prop}
    (h : Route step y x path) (e : step y z) : Route step z x (path ++ [z]) := by
  induction path generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact ⟨e, rfl⟩
  | cons a path ih => exact ⟨h.1, ih h.2⟩

private def Sound (step : DeclRef → DeclRef → Prop) (start : DeclRef) (ps : Paths) : Prop :=
  ∀ p ∈ ps, ∃ x, p.head? = some x ∧ Route step x start p.reverse

private theorem advance (hm : m ∈ p.unitModules)
    (sound : Sound (BindingStep pr l3 p) start ps) :
    Sound (BindingStep pr l3 p) start (fresh (rows pr l3 p m) seen ps) := by
  intro path hp
  have mem := (retained hp).resolve_left (by simp)
  obtain ⟨prev, hp, edge⟩ := List.mem_flatMap.mp mem
  obtain ⟨x, head, route⟩ := sound prev hp
  obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp edge
  split at eq <;> try contradiction
  cases eq
  refine ⟨z, rfl, ?_⟩
  rw [List.reverse_cons]
  exact snoc route (step_of_mem hm (by simpa [head] using hz))

private theorem search_sound (hm : m ∈ p.unitModules) (fuel : Nat)
    (sound : Sound (BindingStep pr l3 p) start ps)
    (get : bindingCycle (deps (rows pr l3 p m)) start fuel ps seen = some path) :
    ∃ y tail, path = y :: tail ∧ BindingStep pr l3 p start y ∧ Route (BindingStep pr l3 p) start y tail := by
  induction fuel generalizing ps seen with
  | zero => contradiction
  | succ fuel ih =>
    rw [bindingCycle] at get
    split at get
    · rename_i found hit
      obtain ⟨x, head, route⟩ := sound found (List.mem_of_find?_eq_some hit)
      have test := List.find?_some hit
      have eq : found.head? = some start := eq_of_beq test
      rw [eq] at head
      cases head
      cases get
      cases rev : found.reverse with
      | nil =>
        have : found = [] := by simpa using rev
        simp [this] at eq
      | cons y tail =>
        rw [rev] at route
        exact ⟨y, tail, rfl, route⟩
    · dsimp only at get
      split at get <;> try contradiction
      exact ih (advance hm sound) get

/-! ## A return cannot be missed -/

private abbrev Avoid (step : DeclRef → DeclRef → Prop) (seen : List DeclRef)
    (x y : DeclRef) := step x y ∧ y ∉ seen

/-- Cut immediately after the last visit to a listed vertex. -/
private theorem suffix {step : DeclRef → DeclRef → Prop} (xs : List DeclRef)
    (w : Walk step x z) : Walk (Avoid step xs) x z ∨
      ∃ y ∈ xs, Walk (Avoid step xs) y z := by
  induction w with
  | refl => exact .inl (.refl _)
  | next a b c e _ ih =>
    rcases ih with rest | hit
    · by_cases hb : b ∈ xs
      · exact .inr ⟨b, hb, rest⟩
      · exact .inl (.next _ _ _ ⟨e, hb⟩ rest)
    · exact .inr hit

private theorem cut {step : DeclRef → DeclRef → Prop} (hx : x ∈ seen)
    (w : Walk step x z) : ∃ y ∈ seen, Walk (Avoid step seen) y z :=
  (suffix seen w).elim (fun h => ⟨x, hx, h⟩) id

private theorem combine {step : DeclRef → DeclRef → Prop} {more : List DeclRef}
    (w : Walk (Avoid (Avoid step seen) more) x z) :
    Walk (Avoid step (seen ++ more)) x z := by
  induction w with
  | refl => exact .refl _
  | next _ _ _ e _ ih =>
    exact .next _ _ _ ⟨e.1.1, fun h => (List.mem_append.mp h).elim e.1.2 e.2⟩ ih

private def unseen (xs seen : List DeclRef) := xs.filter fun r => !seen.contains r

private theorem decrease {more xs : List DeclRef} (mem : y ∈ xs) (old : y ∉ seen)
    (new : y ∈ more) : (unseen xs (seen ++ more)).length < (unseen xs seen).length := by
  have eq : unseen xs (seen ++ more) = unseen (unseen xs seen) more := by
    unfold unseen
    rw [List.filter_filter]
    congr 1
    funext r
    simp [Bool.not_or, Bool.and_comm]
  rw [eq]
  have sub : (unseen (unseen xs seen) more).Sublist (unseen xs seen) := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro same
  have h : y ∈ unseen xs seen := by simp [unseen, mem, old]
  have miss : y ∉ unseen (unseen xs seen) more := by simp [unseen, new]
  exact miss ((sub.eq_of_length same).symm ▸ h)

private theorem source_key (edge : Edge ds x y) : x ∈ keys ds := by
  obtain ⟨sc, d, mem, _, rfl, _⟩ := selected edge
  exact List.mem_map.mpr ⟨(sc,d), mem, rfl⟩

private theorem local_key (last : start ∈ keys ds) (w : Walk (Avoid (Edge ds) seen) y start) :
    y ∈ keys ds := by
  cases w with
  | refl => exact last
  | next _ _ _ e _ => exact source_key e.1

/-- A miss spends one round and discovers at least one previously unseen
local declaration on the return. Imported successors need no extra fuel. -/
private theorem search_complete (last : start ∈ keys ds) (fuel : Nat)
    (bound : (unseen (keys ds) seen).length < fuel) (hx : x ∈ heads ps)
    (w : Walk (Avoid (Edge ds) seen) x start) :
    ∃ path, bindingCycle (deps ds) start fuel ps seen = some path := by
  induction fuel generalizing x ps seen with
  | zero => omega
  | succ fuel ih =>
    rw [bindingCycle]
    split
    · exact ⟨_, rfl⟩
    · rename_i miss
      change ∃ path, (if (fresh ds seen ps).isEmpty then none else
        bindingCycle (deps ds) start fuel (fresh ds seen ps) (seen ++ heads (fresh ds seen ps))) =
        some path
      cases w with
      | refl =>
        obtain ⟨path, mem, h⟩ := List.mem_filterMap.mp hx
        have no := List.find?_eq_none.mp miss path mem
        simp [h] at no
      | next x y last' step rest =>
        have hy := discover hx step.1 step.2
        have ne : (fresh ds seen ps).isEmpty = false := by
          cases e : fresh ds seen ps with
          | nil => simp [e, heads] at hy
          | cons => rfl
        simp only [ne, Bool.false_eq_true, ↓reduceIte]
        have smaller := decrease (local_key last rest) step.2 hy
        obtain ⟨z, hz, tail⟩ := cut hy rest
        exact ih (by omega) hz (combine tail)

/-! ## Reports in declaration order -/

private abbrev search (ds : Rows) (start : DeclRef) :=
  let succ := (deps ds start).eraseDups
  bindingCycle (deps ds) start (ds.length + 1) (succ.map ([·])) succ

private theorem complete (edge : Edge ds start y) (back : Walk (Edge ds) y start) :
    ∃ path, search ds start = some path := by
  have mem : y ∈ (deps ds start).eraseDups := List.mem_eraseDups.mpr edge
  obtain ⟨z, hz, tail⟩ := cut mem back
  refine search_complete (source_key edge) _ ?_ ?_ tail
  · apply Nat.lt_succ_of_le
    have count : (keys ds).length = ds.length := List.length_map _
    rw [← count]
    exact List.length_filter_le _ _
  · exact List.mem_filterMap.mpr ⟨[z], List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩

private theorem sound (hm : m ∈ p.unitModules)
    (h : search (rows pr l3 p m) start = some path) :
    ∃ y tail, path = y :: tail ∧ BindingStep pr l3 p start y ∧ Route (BindingStep pr l3 p) start y tail := by
  refine search_sound hm _ ?_ h
  intro q mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  exact ⟨r, rfl, step_of_mem hm (List.mem_eraseDups.mp hr), rfl⟩

private abbrev report (ds : Rows) (row : NameScope × DeclView) : Option Staged :=
  let (sc, d) := row
  if d.kind == .binding then
    (search ds (refOf sc d)).map fun cycle =>
      (Modules.Stage.semantic, condRej "FN-3" 7 d.site (cycle.map (·.name)))
  else none

private theorem staged {bad : Staged} (h : bad ∈ bindingCycleFaults pr l3 p m) :
    bad ∈ moduleStaged pr l3 p m := by
  simp only [moduleStaged, ModuleChecks.staged, moduleChecks, List.mem_append]
  exact .inl (.inl (.inl (.inr h)))

end L3.BindingCycles

open L3 L3.BindingCycles in
/-- FN-3 condition 7 judges the written bindings before expansion. -/
theorem bindingCycleChecks_of (res : LookupExtendsResolve) (once : InventoryConditionsGiveOnce)
    (acyclic : Modules.AcceptedGraphAcyclic) : BindingCycleChecks := by
  intro pr l3 p m hm clean
  let ds := rows pr l3 p m
  constructor
  · intro f d mem kind y edge back
    obtain ⟨first, rest⟩ := local_return res acyclic hm (once pr l3 p m clean) edge back
    obtain ⟨path, get⟩ := complete first rest
    refine ⟨path.map (·.name), ?_⟩
    change _ ∈ ds.filterMap (report ds)
    refine List.mem_filterMap.mpr ⟨(NameScope.of pr l3 p m f d, d),
      List.mem_map.mpr ⟨(f,d), mem, rfl⟩, ?_⟩
    change (if d.kind == .binding then (search ds (.decl m d.name)).map
      (fun cycle => (Modules.Stage.semantic, condRej "FN-3" 7 d.site (cycle.map (·.name)))) else none) = _
    rw [kind, show search ds (.decl m d.name) = some path from get]
    rfl
  · intro bad hb
    refine ⟨staged hb, ?_⟩
    change bad ∈ ds.filterMap (report ds) at hb
    obtain ⟨row, mem, h⟩ := List.mem_filterMap.mp hb
    obtain ⟨⟨f,d⟩, hd, rfl⟩ := List.mem_map.mp mem
    change (if d.kind == .binding then (search ds (.decl m d.name)).map
      (fun cycle => (Modules.Stage.semantic, condRej "FN-3" 7 d.site (cycle.map (·.name)))) else none) =
      some bad at h
    split at h <;> try contradiction
    rename_i kind
    have k := binding_kind kind
    obtain ⟨path, get, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y, tail, rfl, first, rest⟩ := sound hm get
    exact ⟨f, d, hd, k, y, tail, first, rest, rfl⟩

theorem bindingCycleChecks : BindingCycleChecks :=
  bindingCycleChecks_of lookupExtendsResolve inventoryConditionsGiveOnce Modules.acceptedGraphAcyclic

end Kernel
