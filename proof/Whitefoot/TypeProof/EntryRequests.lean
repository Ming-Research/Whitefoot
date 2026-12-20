import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.EntryChecks

/-! # The sources of entry requests (L3, piece 14.4)

Enumerate one step at a time. A call site belongs to a written call,
a request site to the use that first demanded the nominal. Descending
through its fields keeps that site.
-/

namespace Kernel
open Modules (Params Site DeclRef CallW TyW withEntries)
namespace L3
namespace Discovery

variable {α β : Type}

theorem existsPair {P : α × β → Prop} : (∃ x, P x) ↔ ∃ a b, P (a, b) := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), h⟩

/-- A failed lookup contributes no witnesses. -/
def through (x : Option α) (f : α → List β) : List β :=
  match x with
  | none => []
  | some a => f a

theorem mem_through {x : Option α} {f : α → List β} {b : β} :
    b ∈ through x f ↔ ∃ a, x = some a ∧ b ∈ f a := by
  cases x <;> simp [through]

def atSite (s : Site) (xs : List α) := xs.map (s, ·)

theorem mem_atSite {s t : Site} {xs : List α} {a : α} :
    (s, a) ∈ atSite t xs ↔ s = t ∧ a ∈ xs := by
  simp [atSite, eq_comm]
  exact and_comm

/-- Keep all matching indices, including in headers with repeated names. -/
def positions (xs : List α) (f : Nat → α → List β) : List β :=
  (List.range xs.length).flatMap fun i => through xs[i]? (f i)

theorem mem_positions {xs : List α} {f : Nat → α → List β} {b : β} :
    b ∈ positions xs f ↔ ∃ i : Nat, ∃ x, xs[i]? = some x ∧ b ∈ f i x := by
  simp only [positions, List.mem_flatMap, List.mem_range, mem_through]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, x, hx, h⟩
    exact ⟨i, (List.getElem?_eq_some_iff.mp hx).1, x, hx, h⟩

def binders (sc : NameScope) (name : String) : List Argument :=
  positions (fnBinders sc) fun k n => if n = name then [.fnParam k] else []

theorem mem_binders {sc : NameScope} {name : String} {a : Argument} :
    a ∈ binders sc name ↔ ∃ k : Nat, (fnBinders sc)[k]? = some name ∧ a = .fnParam k := by
  simp only [binders, mem_positions]
  constructor
  · rintro ⟨k, n, hk, h⟩
    split at h
    · subst n
      exact ⟨k, hk, List.mem_singleton.mp h⟩
    · cases h
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, name, hk, by simp⟩

def callee (sc : NameScope) (pt : Point) (c : CallW) :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  (Id.run ((resolveCallee cx pt c).run {})).1

variable (read : FullReader)

def targets (sc : NameScope) (i : Nat) (c : CallW) : List Argument :=
  match callee sc (some i) c with
  | some (.formal g) => binders sc g.name
  | some (.member r iface name) =>
    match memberApp sc r c with
    | .ok (gi, _) =>
      positions iface.members fun j mem =>
        if mem.name = name then binders sc s!"#{gi}.{j} {mem.name}" else []
    | .error _ => []
  | some (.source m _ d) =>
    through (read sc (some i) c.site c.targs) fun xs => [.function (.decl m d.name) xs]
  | some (.prelude n) =>
    if sc.l3.exchange n = true ∨ sc.l3.opKind n = none then
      through (read sc (some i) c.site c.targs) fun xs => [.function (.prel n) xs]
    else []
  | _ => []

def calls (sc : NameScope) : List (Site × Argument) :=
  sc.d.writtenCalls.flatMap fun ic => atSite ic.2.site (targets read sc ic.1 ic.2)

def items (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : List Argument :=
  through (read sc pt s (referentItems sc pt s w)) id

def written (sc : NameScope) : List (Site × Argument) :=
  let ws := expansionItems sc.d ++ sc.d.entries.map fun e => (none, entryItem e, e.site)
  ws.flatMap fun x => atSite x.2.2 (items read sc x.1 x.2.2 x.2.1)

def members (sc : NameScope) : List Argument :=
  positions sc.d.header.generics fun gi g =>
    through (groupScope sc g) fun pair =>
      pair.2.d.members.flatMap fun mem =>
        (signatureTypes mem.sig).flatMap fun w =>
          (items read pair.2 none mem.site w).filterMap (substitute (forwards sc gi g))

def constructionSites (sc : NameScope) : List (Point × CallW) :=
  sc.d.writtenCalls.map (fun x => (some x.1, x.2)) ++ sc.d.initializerCalls.map (none, ·)

def constructs (sc : NameScope) (pt : Point) (c : CallW) : List Argument :=
  match callee sc pt c with
  | some (.construct d _) => through (read sc pt c.site c.bare) fun xs => [.nominal d xs]
  | _ => []

def constructions (sc : NameScope) : List (Site × Argument) :=
  (constructionSites sc).flatMap fun x => atSite x.2.site (constructs read sc x.1 x.2)

def uses (sc : NameScope) : List (Site × Argument) :=
  calls read sc ++ (atSite sc.d.site (members read sc) ++
    (written read sc ++ constructions read sc))

section Uses
variable {read : FullReader} (hr : ReadsArguments read)
variable {sc : NameScope} {s : Site} {a : Argument}
include hr

theorem mem_targets {i : Nat} {c : CallW} :
    a ∈ targets read sc i c ↔ TargetOf sc i c a := by
  simp only [targets, TargetOf, callee]
  cases (Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) (some i) c).run {})).1 with
  | none => simp
  | some k =>
    cases k with
    | formal => exact mem_binders
    | op | construct => simp
    | source => simp only [mem_through, List.mem_singleton, hr.exactly]
    | prelude n =>
      by_cases h : sc.l3.exchange n = true ∨ sc.l3.opKind n = none
      · simp only [h, ↓reduceIte, true_and, mem_through, List.mem_singleton, hr.exactly]
      · simp [h]
    | member r iface name =>
      cases he : memberApp sc r c with
      | error => simp [he]
      | ok pair =>
        obtain ⟨gi, g⟩ := pair
        simp only [he, mem_positions, Except.ok.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨j, mem, hj, ha⟩
          split at ha
          · rename_i hn
            obtain ⟨k, hk, eq⟩ := mem_binders.mp ha
            exact ⟨gi, g, ⟨rfl, rfl⟩, j, k, mem, hj, hn, hk, eq⟩
          · cases ha
        · rintro ⟨_, _, ⟨rfl, rfl⟩, j, k, mem, hj, hn, hk, eq⟩
          exact ⟨j, mem, hj, by rw [ite_eq_left hn]; exact mem_binders.mpr ⟨k, hk, eq⟩⟩

theorem mem_calls : (s, a) ∈ calls read sc ↔ Call sc s a := by
  simp only [calls, List.mem_flatMap, existsPair, mem_atSite, mem_targets hr, Call]

theorem mem_items {pt : Point} {w : TyW} :
    a ∈ items read sc pt s w ↔ ItemAt sc pt s w a := by
  simp only [items, mem_through, hr.exactly, id, ItemAt]

theorem mem_written : (s, a) ∈ written read sc ↔
    ∃ pt w, WrittenItem sc pt s w ∧ ItemAt sc pt s w a := by
  simp only [written, List.mem_flatMap, existsPair, mem_atSite, mem_items hr,
    List.mem_append, List.mem_map, Prod.mk.injEq, WrittenItem]
  constructor
  · rintro ⟨pt, w, t, h, rfl, ha⟩
    refine ⟨pt, w, ?_, ha⟩
    rcases h with h | ⟨e, he, rfl, rfl, rfl⟩
    · exact .inl h
    · exact .inr ⟨rfl, e, he, rfl, rfl⟩
  · rintro ⟨pt, w, h, ha⟩
    refine ⟨pt, w, s, ?_, rfl, ha⟩
    rcases h with h | ⟨rfl, e, he, rfl, rfl⟩
    · exact .inl h
    · exact .inr ⟨e, he, rfl, rfl, rfl⟩

theorem mem_members : (s, a) ∈ atSite sc.d.site (members read sc) ↔ MemberUse sc s a := by
  simp only [mem_atSite, members, mem_positions, mem_through, existsPair,
    List.mem_flatMap, List.mem_filterMap, mem_items hr, MemberUse]
  constructor
  · rintro ⟨hs, gi, g, hg, r, isc, hi, m, hm, w, hw, b, hb, eq⟩
    exact ⟨hs, gi, g, hg, r, isc, hi, m, hm, w, b, hw, hb, eq⟩
  · rintro ⟨hs, gi, g, hg, r, isc, hi, m, hm, w, b, hw, hb, eq⟩
    exact ⟨hs, gi, g, hg, r, isc, hi, m, hm, w, hw, b, hb, eq⟩

theorem mem_constructs {pt : Point} {c : CallW} :
    a ∈ constructs read sc pt c ↔ ∃ d xs,
      (∃ v, callee sc pt c = some (.construct d v)) ∧
      Expands sc pt c.site c.bare xs ∧ a = .nominal d xs := by
  unfold constructs
  cases callee sc pt c with
  | none => simp
  | some k => cases k <;> simp [mem_through, hr.exactly]

theorem mem_constructions : (s, a) ∈ constructions read sc ↔
    ∃ d xs, Construction sc s d xs ∧ a = .nominal d xs := by
  have sites (pt : Point) (c : CallW) : (pt, c) ∈ constructionSites sc ↔
      (∃ i, pt = some i ∧ (i, c) ∈ sc.d.writtenCalls) ∨
        (pt = none ∧ c ∈ sc.d.initializerCalls) := by
    simp [constructionSites, eq_comm, and_comm, and_assoc]
  simp only [constructions, List.mem_flatMap, existsPair, sites, mem_atSite, mem_constructs hr]
  constructor
  · rintro ⟨pt, c, hc, rfl, d, xs, hv, he, rfl⟩
    exact ⟨d, xs, ⟨pt, c, hc, rfl, hv, he⟩, rfl⟩
  · rintro ⟨d, xs, ⟨pt, c, hc, rfl, hv, he⟩, rfl⟩
    exact ⟨pt, c, hc, rfl, d, xs, hv, he, rfl⟩

theorem mem_uses : (s, a) ∈ uses read sc ↔ Use sc s a := by
  simp only [uses, List.mem_append, mem_calls hr, mem_members hr, mem_written hr,
    mem_constructions hr, Use, ArgumentUse]

end Uses

/-! ## One step from a concrete function or a nominal -/

def definition (pr : Params) (l3 : L3Params) (p : Modules.Program) (r : DeclRef) : Option NameScope :=
  (Modules.definitionOf p r).map fun x => NameScope.of pr l3 p x.1 x.2.1 x.2.2

def asFunction : Argument → Option Instance
  | .function r xs => some ⟨r, xs⟩
  | _ => none

def edges (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) : List (Site × Instance) :=
  through (definition pr l3 p i.fn) fun sc =>
    (calls read sc).flatMap fun x =>
      through (substitute i.args x.2) fun b => atSite x.1 (asFunction b).toList

def applied (xs : List Argument) (us : List (Site × Argument)) : List (Site × Argument) :=
  us.flatMap fun x => atSite x.1 (substitute xs x.2).toList

def constantsRead (sc : NameScope) : List (Site × Argument) :=
  (constantSources sc).flatMap fun x =>
    atSite x.1 ((items read x.2 none x.2.d.site x.2.d.constTy).filterMap (substitute []))

def signature (sc : NameScope) : List Argument :=
  members read sc ++
    (((sc.d.header.params ++ sc.d.header.results).map (·.ty)) ++ formalTypes sc.d).flatMap
      (items read sc none sc.d.site)

def inferred (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) : List (Site × Argument) :=
  through (definition pr l3 p i.fn) (constantsRead read) ++
    through (boundaryScope pr l3 p i.fn) fun sc =>
      atSite sc.d.site ((signature read sc).filterMap (substitute i.args))

def sources (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) : List (Site × Argument) :=
  (through (boundaryScope pr l3 p i.fn) fun sc => [(sc.d.site, .function i.fn i.args)]) ++
    (inferred read pr l3 p i ++ through (definition pr l3 p i.fn) fun sc =>
      applied i.args (uses read sc))

open GeneratedProof (parts partsList constParts Head)

def records (pr : Params) (l3 : L3Params) (p : Modules.Program) (s : Site) :
    Argument → List NominalDemand
  | .nominal id xs =>
    p.nominals.filterMap fun x =>
      if id = .program x.1 x.2.2.name then
        some ⟨NameScope.of pr l3 p x.1 x.2.1 x.2.2, xs, s⟩
      else none
  | _ => []

def demands (pr : Params) (l3 : L3Params) (p : Modules.Program) (s : Site) (a : Argument) :=
  (parts a).flatMap (records pr l3 p s)

def direct (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) :=
  (sources read pr l3 p i).flatMap fun x => demands pr l3 p x.1 x.2

def fields (d : NominalDemand) :=
  (applied d.args (uses read d.scope)).flatMap fun x =>
    demands d.scope.pr d.scope.l3 d.scope.p d.request x.2

section Membership
variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {i j : Instance}
variable {s : Site} {a : Argument} {sc : NameScope} {d : NominalDemand}

theorem mem_option {x : α} {o : Option α} : x ∈ o.toList ↔ o = some x := by
  cases o <;> simp [eq_comm]

theorem definition_iff {r : DeclRef} :
    definition pr l3 p r = some sc ↔ Defined pr l3 p r sc := by
  simp only [definition, Option.map_eq_some_iff, Defined]
  constructor
  · rintro ⟨⟨m, f, decl⟩, h, eq⟩
    exact ⟨m, f, decl, h, eq.symm⟩
  · rintro ⟨m, f, decl, h, eq⟩
    exact ⟨(m, f, decl), h, eq.symm⟩

theorem function_iff : asFunction a = some j ↔ a = .function j.fn j.args := by
  cases j
  cases a <;> simp [asFunction]

theorem mem_applied {xs : List Argument} {us : List (Site × Argument)} :
    (s, a) ∈ applied xs us ↔ ∃ b, (s, b) ∈ us ∧ substitute xs b = some a := by
  simp only [applied, List.mem_flatMap, existsPair, mem_atSite, mem_option]
  constructor
  · rintro ⟨_, b, hb, rfl, eq⟩
    exact ⟨b, hb, eq⟩
  · rintro ⟨b, hb, eq⟩
    exact ⟨s, b, hb, rfl, eq⟩

theorem constParts_only {c : CArg} (h : a ∈ constParts c) : ∃ v, a = .constant v := by
  induction c with
  | op o x y ihx ihy =>
    rw [constParts] at h
    rcases List.mem_cons.mp h with eq | h
    · exact ⟨_, eq⟩
    · exact (List.mem_append.mp h).elim ihx ihy
  | _ => simp [constParts] at h; exact ⟨_, h⟩

mutual
theorem part_subterm (a : Argument) (head : Head) (ys : List Argument)
    (h : head.term ys ∈ parts a) : Subterm a (head.term ys) := by
  cases a with
  | nominal id xs =>
    rw [parts] at h
    rcases List.mem_cons.mp h with eq | h
    · rw [eq]; exact .self _
    · obtain ⟨x, hx, sub⟩ := list_subterm xs head ys h
      exact .nominal id xs x _ hx sub
  | function r xs =>
    rw [parts] at h
    rcases List.mem_cons.mp h with eq | h
    · rw [eq]; exact .self _
    · obtain ⟨x, hx, sub⟩ := list_subterm xs head ys h
      exact .function r xs x _ hx sub
  | constant c =>
    rw [parts] at h
    obtain ⟨_, eq⟩ := constParts_only h
    cases head <;> cases eq
  | _ => simp [parts] at h; rw [h]; exact .self _

theorem list_subterm (xs : List Argument) (head : Head) (ys : List Argument)
    (h : head.term ys ∈ partsList xs) : ∃ x ∈ xs, Subterm x (head.term ys) := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    rw [partsList] at h
    rcases List.mem_append.mp h with hx | ht
    · exact ⟨x, List.mem_cons_self, part_subterm x head ys hx⟩
    · obtain ⟨y, hy, hs⟩ := list_subterm xs head ys ht
      exact ⟨y, List.mem_cons_of_mem x hy, hs⟩
end

theorem mem_records : d ∈ records pr l3 p s a ↔
    (d.scope.m, d.scope.f, d.scope.d) ∈ p.nominals ∧
    d.scope = NameScope.of pr l3 p d.scope.m d.scope.f d.scope.d ∧
    a = d.term ∧ d.request = s := by
  constructor
  · intro h
    cases a <;> simp only [records] at h <;> try exact False.elim (List.not_mem_nil h)
    obtain ⟨⟨m, f, decl⟩, hm, eq⟩ := List.mem_filterMap.mp h
    dsimp only at eq
    split at eq
    · rename_i hd
      cases Option.some.inj eq
      exact ⟨hm, rfl, by rw [hd]; rfl, rfl⟩
    · cases eq
  · rintro ⟨hm, hs, rfl, hsite⟩
    unfold NominalDemand.term
    rw [records]
    refine List.mem_filterMap.mpr ⟨_, hm, ?_⟩
    simp only [↓reduceIte, ← hs, ← hsite]

theorem mem_demands : d ∈ demands pr l3 p s a ↔ Demands pr l3 p a d ∧ d.request = s := by
  simp only [demands, List.mem_flatMap, mem_records, Demands]
  constructor
  · rintro ⟨b, hb, hm, hs, rfl, eq⟩
    exact ⟨⟨hm, hs, part_subterm a (.nominal (.program d.scope.m d.scope.d.name)) d.args hb⟩, eq⟩
  · rintro ⟨⟨hm, hs, sub⟩, eq⟩
    exact ⟨d.term, GeneratedProof.mem_parts sub, hm, hs, rfl, eq⟩

variable {read : FullReader} (hr : ReadsArguments read)
include hr

theorem mem_edges : (s, j) ∈ edges read pr l3 p i ↔ Requests pr l3 p i j s := by
  simp only [edges, mem_through, definition_iff, List.mem_flatMap, existsPair, mem_calls hr,
    mem_atSite, mem_option, function_iff]
  constructor
  · rintro ⟨sc, hd, t, b, hb, x, hx, rfl, rfl⟩
    exact ⟨sc, b, hd, hb, hx⟩
  · rintro ⟨sc, b, hd, hb, hx⟩
    exact ⟨sc, hd, s, b, hb, _, hx, rfl, rfl⟩

theorem mem_signature : a ∈ signature read sc ↔ SignatureItem sc a := by
  have hm : a ∈ members read sc ↔ MemberUse sc sc.d.site a := by
    rw [← mem_members hr, mem_atSite]
    simp
  simp only [signature, List.mem_append, List.mem_flatMap, mem_items hr, hm, SignatureItem]

theorem mem_inferred : (s, a) ∈ inferred read pr l3 p i ↔ Inferred pr l3 p i s a := by
  simp only [inferred, List.mem_append, mem_through, definition_iff, constantsRead,
    List.mem_flatMap, existsPair, mem_atSite, mem_items hr, List.mem_filterMap, mem_signature hr]
  constructor
  · rintro (⟨sc, hd, t, src, h, rfl, b, hb, hsub⟩ | ⟨sc, hb, rfl, b, hs, hsub⟩)
    · exact .constant sc _ src b a hd h hb hsub
    · exact .signature sc b a hb hs hsub
  · intro h
    cases h with
    | constant sc _ src b _ hd hc hi hsub => exact .inl ⟨sc, hd, s, src, hc, rfl, b, hi, hsub⟩
    | signature sc b x hb hs hsub => exact .inr ⟨sc, hb, rfl, b, hs, hsub⟩

theorem mem_direct : d ∈ direct read pr l3 p i ↔ DirectRequest pr l3 p i d := by
  simp only [direct, sources, List.mem_flatMap, existsPair, List.mem_append, mem_through,
    List.mem_singleton, Prod.mk.injEq, mem_inferred hr, definition_iff, mem_applied,
    mem_uses hr, mem_demands]
  constructor
  · rintro ⟨t, a, (⟨sc, hsc, rfl, rfl⟩ | hi | ⟨sc, hd, b, hu, hsub⟩), hm, eq⟩
    · exact .inl ⟨sc, hsc, hm, eq⟩
    · exact .inr (.inl ⟨a, eq.symm ▸ hi, hm⟩)
    · exact .inr (.inr ⟨sc, b, a, hd, eq.symm ▸ hu, hsub, hm⟩)
  · rintro (⟨sc, hsc, hm, eq⟩ | ⟨a, hi, hm⟩ | ⟨sc, a, b, hd, hu, hsub, hm⟩)
    · exact ⟨_, _, .inl ⟨sc, hsc, rfl, rfl⟩, hm, eq⟩
    · exact ⟨_, a, .inr (.inl hi), hm, rfl⟩
    · exact ⟨_, b, .inr (.inr ⟨sc, hd, a, hu, hsub⟩), hm, rfl⟩

theorem mem_fields (parent : NominalDemand) (hp : parent.scope = NameScope.of pr l3 p
    parent.scope.m parent.scope.f parent.scope.d) :
    d ∈ fields read parent ↔ FieldRequest pr l3 p parent d := by
  have prEq : parent.scope.pr = pr := congrArg NameScope.pr hp
  have l3Eq : parent.scope.l3 = l3 := congrArg NameScope.l3 hp
  have pEq : parent.scope.p = p := congrArg NameScope.p hp
  simp only [fields, List.mem_flatMap, existsPair, mem_applied, mem_uses hr, prEq, l3Eq,
    pEq, mem_demands]
  constructor
  · rintro ⟨s, b, ⟨a, hu, hsub⟩, hm, eq⟩
    exact ⟨s, a, b, hu, hsub, hm, eq⟩
  · rintro ⟨s, a, b, hu, hsub, hm, eq⟩
    exact ⟨s, b, ⟨a, hu, hsub⟩, hm, eq⟩

end Membership
end Discovery

def entryRequestOps (read : FullReader) : RequestOps where
  calls := Discovery.edges read
  direct := Discovery.direct read
  fields := Discovery.fields read

end L3
end Kernel
