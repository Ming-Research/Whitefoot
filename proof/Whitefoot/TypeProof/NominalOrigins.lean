module

public import Whitefoot.TypeProof.ArgumentScopes

/-! # Locating a nominal in an expanded argument list -/

@[expose] public section


namespace Kernel.L3
open Modules (DeclRef Params Program Site TyW)

inductive Subterm : Argument → Argument → Prop where
  | self (a : Argument) : Subterm a a
  | nominal (d xs x a) : x ∈ xs → Subterm x a → Subterm (.nominal d xs) a
  | function (r xs x a) : x ∈ xs → Subterm x a → Subterm (.function r xs) a
  | left (o x y a) : Subterm (.constant x) a → Subterm (.constant (.op o x y)) a
  | right (o x y a) : Subterm (.constant y) a → Subterm (.constant (.op o x y)) a

def Cites (faults : List Staged) (s : Site) (rule : String) (k : Nat) : Prop :=
  ∃ payload, (Modules.Stage.semantic, condRej rule k s payload) ∈ faults

/-- A written member depends on the binding whose declared interface
contains the name. Neither the application nor the entries need to have
expanded yet. The interface path is relative to the declaring file. -/
def DeclaredMember (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path)
    (r : DeclRef) (b : Modules.DeclView) (j : Nat) : Prop :=
  fnArgGroup sc q pt s = some (.binding r b) ∧
    ∃ src target args ir i, scopeOf sc r b = some src ∧ b.bindsTo = some (target, args) ∧
      groupTarget src none (b.sitesAt 0 0 b.site).argument target = some (.iface ir i) ∧
      i.members.findIdx? (·.name == q.comps.getLast?.getD "") = some j

section
variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
  {r : DeclRef} {b i : Modules.DeclView} {j : Nat}

theorem declaredBindingInterface_iff :
    declaredBindingInterface sc r b = some i ↔
      ∃ src target args ir, scopeOf sc r b = some src ∧ b.bindsTo = some (target, args) ∧
        groupTarget src none (b.sitesAt 0 0 b.site).argument target = some (.iface ir i) := by
  constructor
  · intro h
    unfold declaredBindingInterface at h
    obtain ⟨src, loc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨target, args⟩, app, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    split at h <;> try contradiction
    rename_i ir iface found
    cases h
    exact ⟨src, target, args, ir, loc, app, found⟩
  · rintro ⟨src, target, args, ir, loc, app, found⟩
    simp [declaredBindingInterface, loc, app, found]

theorem DeclaredMember.of_interface
    (group : fnArgGroup sc q pt s = some (.binding r b))
    (decl : declaredBindingInterface sc r b = some i)
    (index : i.members.findIdx? (·.name == q.comps.getLast?.getD "") = some j) :
    DeclaredMember sc pt s q r b j := by
  obtain ⟨src, target, args, ir, loc, app, found⟩ := declaredBindingInterface_iff.mp decl
  exact ⟨group, src, target, args, ir, i, loc, app, found, index⟩

theorem bindingInterface_declared (table : bindingInterface sc r b = some i) :
    declaredBindingInterface sc r b = some i := by
  unfold bindingInterface at table
  obtain ⟨iface, hi, table⟩ := Option.bind_eq_some_iff.mp table
  split at table <;> cases table
  exact hi

/-- The actual selected callable has the same edge and ordinal as the
pre-publication lookup used by the cycle check. -/
theorem DeclaredMember.of_target (hit : fnArgTarget sc q pt s = .ok (.member r b j)) :
    DeclaredMember sc pt s q r b j := by
  have group : fnArgGroup sc q pt s = some (.binding r b) := fnArgTarget_origin hit
  simp only [fnArgTarget, group, List.isEmpty_nil, ↓reduceIte] at hit
  cases table : bindingInterface sc r b with
  | none => simp [table] at hit
  | some iface =>
    have decl := bindingInterface_declared table
    cases idx : iface.members.findIdx? (·.name == q.comps.getLast?.getD "") with
    | none => simp [table, idx] at hit
    | some k =>
      simp only [table, idx, Except.ok.injEq] at hit
      cases hit
      exact DeclaredMember.of_interface group decl idx

end

/-- Read the dependencies before expanding any group. Include nested
uses inside entry arguments and qualifiers. A forwarded member depends on
the binding that supplies it. An imported binding has its own identity. -/
def BindingStep (pr : Params) (l3 : L3Params) (p : Program) (x y : DeclRef) : Prop :=
  ∃ m ∈ p.unitModules, ∃ f d, (f, d) ∈ moduleDecls p m ∧ d.kind = .binding ∧ x = .decl m d.name ∧
    let sc := NameScope.of pr l3 p m f d
    (∃ w s, ((s = d.site ∧ ∃ iface items, d.bindsTo = some (iface, items) ∧ w ∈ items) ∨
      (∃ e ∈ d.entries, s = e.site ∧ w ∈ e.qualifier ++ e.targs)) ∧
      ∃ q b, Modules.WTok.name q 0 ∈ w ∧ groupTarget sc none s q = some (.binding y b)) ∨
    (∃ e ∈ d.entries, e.qualifier = [] ∧ ∃ b j, DeclaredMember sc none e.site e.fn y b j) ∨
    (∃ pt s q k rest, (pt, s, q, k, 0, rest) ∈ rawTokens d ∧
      ∃ b j, DeclaredMember sc pt s q y b j)

/-- One token of one root. The parent locates a lookup even when the
record has no more precise diagnostic span. -/
structure ArgumentPosition where
  sc : NameScope
  pt : Point
  parent : Site
  root : Nat
  tok : Nat

def ArgumentPosition.site (o : ArgumentPosition) := (o.sc.d.sitesAt o.root o.tok o.parent).argument

def ArgumentPosition.atToken (o : ArgumentPosition) (tok : Nat) : ArgumentPosition := { o with tok }

/-- FN-3 owns the interface head of a binding. The nominal rule still
applies to its nested arguments. -/
def NominalToken (o : ArgumentPosition) (q : Modules.Path) (items : List TyW)
    (id : DeclId) (xs : List Argument) : Prop :=
  ∃ pre rest tail : TyW,
    o.sc.d.constRoots[o.root]? =
      some (o.pt, pre ++ (Modules.WTok.name q items.length :: rest), o.parent) ∧
    pre.length = o.tok ∧
    (o.tok ≠ 0 ∨ (o.sc.d.isTypeRoot o.root = true ∧ (o.root ≠ 0 ∨ o.sc.d.bindsTo = none))) ∧
    groupTarget o.sc o.pt o.parent q = none ∧
    takeItems (rest.length + 1) items.length rest = some (items, tail) ∧
    Expands o.sc o.pt o.site [Modules.WTok.name q items.length :: items.flatten] [.nominal id xs]

def NominalAt (sc : NameScope) (parent site : Site) (id : DeclId) (xs : List Argument) : Prop :=
  ∃ pt root tok q items,
    let o : ArgumentPosition := ⟨sc, pt, parent, root, tok⟩
    o.site = site ∧ NominalToken o q items id xs

def nominalRejection (site : Site) (id : DeclId) (ks : List Kind) (xs : List Argument) : Staged :=
  (.semantic, condRej "FN-2" 1 site
    [id.text, s!"{ks.map Kind.text}", s!"{(xs.map Argument.kind).map Kind.text}"])

/-- Even identical reports need a judgment at each selected token.
Membership alone cannot distinguish equal copies in a list. -/
structure NominalReport (errors : List Staged) (o : ArgumentPosition) (id : DeclId)
    (ks : List Kind) (xs : List Argument) : Prop where
  expected : nominalHeader o.sc id = some ks
  localFault : ∃ q items, NominalToken o q items id xs ∧
    typeApplicationFault o.sc o.pt o.site q items = some (nominalRejection o.site id ks xs)
  reported : nominalRejection o.site id ks xs ∈ errors

theorem NominalReport.cites {errors o id ks xs} (h : NominalReport errors o id ks xs) :
    Cites errors o.site "FN-2" 1 :=
  ⟨_, h.reported⟩

/-- Lift an actual single-token result through the two list traversals.
Only coarse resolution errors can be removed by the const-site filter. -/
theorem NominalReport.of_fault {o : ArgumentPosition} {q items id ks xs}
    (expected : nominalHeader o.sc id = some ks) (token : NominalToken o q items id xs)
    (fault : typeApplicationFault o.sc o.pt o.site q items = some (nominalRejection o.site id ks xs)) :
    NominalReport (argumentFaults o.sc) o id ks xs := by
  refine ⟨expected, ⟨q, items, token, fault⟩, ?_⟩
  obtain ⟨pre, rest, tail, root, offset, role, plain, splitItems, _⟩ := token
  have listed : (o.root, o.pt, pre ++ (.name q items.length :: rest), o.parent) ∈
      Modules.indexed o.sc.d.constRoots := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp root
    have bound : o.root < (Modules.indexed o.sc.d.constRoots).length := by
      simpa [Modules.indexed] using lt
    rw [← eq]
    simpa [Modules.indexed, List.getElem_zip] using List.getElem_mem bound
  have notBinding : (o.root == 0 && o.tok == 0 && o.sc.d.bindsTo.isSome) = false := by
    rcases role with nz | ⟨_, nz | empty⟩
    · simp [nz]
    · simp [nz]
    · simp [empty]
  have typeRole : (o.tok == 0 && !o.sc.d.isTypeRoot o.root) = false := by
    rcases role with nz | ⟨typed, _⟩
    · simp [nz]
    · simp [typed]
  have report : nominalRejection o.site id ks xs ∈ applicationFaults o.sc o.sc.d := by
    unfold applicationFaults
    refine List.mem_flatMap.mpr ⟨_, listed, List.mem_filterMap.mpr ⟨o.tok, List.mem_range.mpr ?_, ?_⟩⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · simp only [← offset, List.drop_left]
      simp only [offset, notBinding, typeRole, Bool.false_eq_true, ite_false, plain, splitItems]
      exact fault
  unfold argumentFaults argumentReports
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, rfl⟩)
  simp only [List.mem_append, report, or_true, true_or]

/-- A child index selects an occurrence even among equal subterms. -/
inductive ChildPath : Argument → List Nat → Argument → Prop where
  | self (a) : ChildPath a [] a
  | nominal (d) (xs : List Argument) (i : Nat) (x path y) : xs[i]? = some x → ChildPath x path y →
      ChildPath (.nominal d xs) (i :: path) y
  | function (r) (xs : List Argument) (i : Nat) (x path y) : xs[i]? = some x → ChildPath x path y →
      ChildPath (.function r xs) (i :: path) y

theorem ChildPath.subterm {a path b} (h : ChildPath a path b) : Subterm a b := by
  induction h with
  | self => exact .self _
  | nominal _ _ _ _ _ _ get _ ih => exact .nominal _ _ _ _ (List.mem_of_getElem? get) ih
  | function _ _ _ _ _ _ get _ ih => exact .function _ _ _ _ (List.mem_of_getElem? get) ih

/-- Locate an expanded ordinal in the written list. A skipped item
advances by its written length and by its (possibly zero) output width.
The last three indices are the token, item and ordinal within it. -/
inductive Picks (sc : NameScope) (pt : Point) (s : Site) :
    Nat → List TyW → Nat → Nat → TyW → Nat → Prop where
  | first (tok w ws xs j) : Expands sc pt s [w] xs → j < xs.length →
      Picks sc pt s tok (w :: ws) j tok w j
  | later (tok w ws xs j off it k) : Expands sc pt s [w] xs →
      Picks sc pt s (tok + w.length) ws j off it k →
      Picks sc pt s tok (w :: ws) (xs.length + j) off it k

/-- The spelling of an edge in a binding's application or entry.
Keep membership in the unit and in the actual writing record. -/
def BindingToken (sc : NameScope) (s : Site) (q : Modules.Path) : Prop :=
  sc.m ∈ sc.p.unitModules ∧ (sc.f, sc.d) ∈ moduleDecls sc.p sc.m ∧
  sc = NameScope.of sc.pr sc.l3 sc.p sc.m sc.f sc.d ∧
  ∃ w, ((s = sc.d.site ∧ ∃ iface items, sc.d.bindsTo = some (iface, items) ∧ w ∈ items) ∨
    (∃ e ∈ sc.d.entries, s = e.site ∧ w ∈ e.qualifier ++ e.targs)) ∧ Modules.WTok.name q 0 ∈ w

/-- Entries are the last application roots, each with a function head
and its own child token stream. -/
def entryRoot (d : Modules.DeclView) (i : Nat) :=
  d.constHeader.length + (d.applicationRoots.length - d.entries.length) + i

/-- Only tokens below the head of the binding application or an entry
contribute edges. A raw binding record can have other type roots. -/
def ArgumentPosition.inBindingList (o : ArgumentPosition) : Prop :=
  0 < o.tok ∧ ((o.root = 0 ∧ o.sc.d.bindsTo.isSome = true) ∨
    ∃ i e, o.sc.d.entries[i]? = some e ∧ o.root = entryRoot o.sc.d i)

structure BindingHop (o : ArgumentPosition) (q : Modules.Path) (r : DeclRef)
    (b : Modules.DeclView) (src : NameScope) : Prop where
  target : groupTarget o.sc o.pt o.parent q = some (.binding r b)
  scope : scopeOf o.sc r b = some src
  edge : o.sc.d.kind = .binding → o.inBindingList → o.pt = none ∧ BindingToken o.sc o.parent q

theorem BindingHop.step {o q r b src} (h : BindingHop o q r b src) (kind : o.sc.d.kind = .binding)
    (role : o.inBindingList) :
    BindingStep o.sc.pr o.sc.l3 o.sc.p (.decl o.sc.m o.sc.d.name) r := by
  obtain ⟨pt, hm, hd, same, w, place, tok⟩ := h.edge kind role
  have target := h.target
  rw [pt, same] at target
  exact ⟨_, hm, _, _, hd, kind, rfl, Or.inl ⟨w, o.parent, place, q, b, tok, target⟩⟩

/-- A member reference selects one entry, even when several entries
publish the same function. A written dependency alone does not identify
the value or its source. -/
structure MemberHop (o : ArgumentPosition) (q : Modules.Path) (r : DeclRef)
    (b : Modules.DeclView) (i : Nat) (src : NameScope) (e : Modules.BindEntry) : Prop where
  target : fnArgTarget o.sc q o.pt o.parent = .ok (.member r b i)
  scope : scopeOf o.sc r b = some src
  entry : b.entries[i]? = some e
  selected : ∃ args a,
    Expands o.sc o.pt o.parent [[.name { q with comps := q.comps.dropLast } 0]] args ∧
    bindingMemberArg b i args = some a ∧ a.kind = .fn ∧
    Expands src none e.site [entryItem e] [a]
  step : o.sc.d.kind = .binding →
    (o.inBindingList ∨ (o.tok = 0 ∧ ∃ j e', o.sc.d.entries[j]? = some e' ∧
      o.root = entryRoot o.sc.d j)) →
    BindingStep o.sc.pr o.sc.l3 o.sc.p (.decl o.sc.m o.sc.d.name) r

theorem MemberHop.intact {o q r b i src e} (h : MemberHop o q r b i src e) : EntryIntact e := by
  obtain ⟨_, _, _, _, _, read⟩ := h.selected
  exact read.entryIntact

/-- Follow one output position through its supplying lists. Each
transition keeps both the parent for the written token and the site at
which the list was expanded. Binding arguments precede all entries. -/
inductive SuppliesNominal (out : ArgumentPosition) :
    ArgumentPosition → Site → List TyW → Nat → List Nat → Prop where
  | written (o : ArgumentPosition) (s ws j tok q k rest) :
      Picks o.sc o.pt s o.tok ws j tok (.name q k :: rest) 0 →
      groupTarget o.sc o.pt o.parent q = none →
      out = o.atToken tok → SuppliesNominal out o s ws j []
  | child (o : ArgumentPosition) (s ws j tok head) (rest : TyW) (items : List TyW) (i path) :
      Picks o.sc o.pt s o.tok ws j tok (head :: rest) 0 →
      takeItems (rest.length + 1) items.length rest = some (items, []) →
      ((∃ q, head = .name q items.length ∧ groupTarget o.sc o.pt o.parent q = none) ∨
       ∃ q k a, items.length = a + k ∧ head = .fnArg q k a) →
      SuppliesNominal out (o.atToken (tok + 1)) s items i path →
      SuppliesNominal out o s ws j (i :: path)
  | binding (o : ArgumentPosition) (s ws j tok q k r) (b : Modules.DeclView) (src target args dst xs path) :
      Picks o.sc o.pt s o.tok ws j tok [.name q 0] k →
      BindingHop (o.atToken tok) q r b src → b.bindsTo = some (target, args) →
      BindingTarget src target dst →
      Expands src none (b.sitesAt 0 0 b.site).argument args xs → k < xs.length →
      SuppliesNominal out ⟨src, none, b.site, 0, 1⟩ (b.sitesAt 0 0 b.site).argument args k path →
      SuppliesNominal out o s ws j path
  | entry (o : ArgumentPosition) (s ws j tok q i r) (b : Modules.DeclView) (src target args dst) (xs : List Argument) (e : Modules.BindEntry) (path) :
      Picks o.sc o.pt s o.tok ws j tok [.name q 0] (xs.length + i) →
      BindingHop (o.atToken tok) q r b src → b.bindsTo = some (target, args) →
      BindingTarget src target dst →
      Expands src none (b.sitesAt 0 0 b.site).argument args xs → b.entries[i]? = some e →
      SuppliesNominal out ⟨src, none, e.site, entryRoot b i, 0⟩ e.site [entryItem e] 0 path →
      SuppliesNominal out o s ws j path
  | member (o : ArgumentPosition) (s ws j tok q r b i src e path) :
      Picks o.sc o.pt s o.tok ws j tok [.fnArg q 0] 0 →
      MemberHop (o.atToken tok) q r b i src e →
      SuppliesNominal out ⟨src, none, e.site, entryRoot b i, 0⟩ e.site [entryItem e] 0 path →
      SuppliesNominal out o s ws j path

end Kernel.L3
