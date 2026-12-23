import Whitefoot.TypeProof.ConstReceivers
import Whitefoot.TypeProof.ArgumentHeaders

namespace Kernel.L3.ConstReceivers

open Modules (Params ModId FileId DeclView Program DeclRef Target Site TyW WTok)
open ArgumentExpansion (Slice)
open ArgumentExpansion.Prefix (children)
open ApplicationReports (InRecord)

/-! ## The parameter at a position -/

theorem const_kind {xs : List Argument} {j : Nat} {c : CArg} (hit : xs[j]? = some (.constant c)) :
    (xs.map Argument.kind)[j]? = some .const := by
  rw [List.getElem?_map, hit]
  rfl

theorem const_param {ps : List XParam} {j : Nat} (hit : (ps.map kindOf)[j]? = some .const) :
    ∃ n ty, ps[j]? = some (.c n ty) := by
  rw [List.getElem?_map] at hit
  obtain ⟨x, get, kind⟩ := Option.map_eq_some_iff.mp hit
  cases x with
  | ty => cases kind
  | c n ty => exact ⟨n, ty, get⟩
  | fn => cases kind

/-- An omitted trailing capacity shortens the written list, so it moves no
written argument. -/
theorem const_prefix {as ks : List Kind} {j : Nat} (hit : as[j]? = some .const)
    (fits : as = ks ∨ as ++ [.const] = ks) : ks[j]? = some .const := by
  rcases fits with rfl | rfl
  · exact hit
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    exact hit

theorem receives_decl {sc : NameScope} {dom : Modules.Domain} {q : Modules.Path} {r : DeclRef} {a : DeclView}
    {dst : NameScope} {j : Nat} {n : String} {ty : Ty}
    (res : Modules.resolvePath sc.pr sc.p sc.m sc.f dom q = some (.decl r a)) (scope : scopeOf sc r a = some dst)
    (get : (expandParams dst a.header.generics)[j]? = some (.c n ty)) : ReceivesConst sc dom q j ty := by
  unfold ReceivesConst
  rw [res]
  exact ⟨dst, n, scope, get⟩

/-! ## The header of a nominal -/

/-- A prelude or host nominal's const parameters are its capacities, and the
host declares none. -/
theorem fixed_const {sc : NameScope} {id : DeclId} (fixed : ∀ n x, id ≠ .program n x) {ks : List Kind} {j : Nat}
    (known : nominalHeader sc id = some ks) (hit : ks[j]? = some .const) :
    ∃ n d, id = .prelude n ∧ (DeclId.prelude n, d) ∈ Prelude.decls ∧ d.tparams.length ≤ j ∧
      j < d.tparams.length + d.cparams := by
  obtain ⟨d, get, rfl⟩ : ∃ d, (Inventory.of []).find? id = some d ∧
      List.replicate d.tparams.length Kind.ty ++ List.replicate d.cparams Kind.const = ks := by
    cases id with
    | program n x => exact (fixed n x rfl).elim
    | prelude | host =>
      simp only [nominalHeader, constructionHeader, Option.map_map] at known
      obtain ⟨d, get, eq⟩ := Option.map_eq_some_iff.mp known
      exact ⟨d, get, eq⟩
  have place : d.tparams.length ≤ j ∧ j < d.tparams.length + d.cparams := by
    simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate] at hit
    split at hit
    · cases hit
    · split at hit
      · exact ⟨by omega, by omega⟩
      · cases hit
  have mem : (id, d) ∈ (Inventory.of []).decls := by
    unfold Inventory.find? at get
    obtain ⟨⟨i, e⟩, found, eq⟩ := Option.map_eq_some_iff.mp get
    have same : i = id := by simpa using List.find?_some found
    have here := List.mem_of_find?_eq_some found
    subst same
    cases eq
    exact here
  have mem' : (id, d) ∈ Prelude.decls ++ Host.decls := by
    simpa [Inventory.of] using mem
  rcases List.mem_append.mp mem' with prel | host
  · have all : Prelude.decls.all (fun x => match x.1 with | .prelude _ => true | _ => false) = true := by
      decide +kernel
    have one := List.all_eq_true.mp all _ prel
    cases id with
    | prelude n => exact ⟨n, d, rfl, prel, place⟩
    | program | host => cases one
  · have all : Host.decls.all (fun x => x.2.cparams == 0) = true := by decide +kernel
    have one : d.cparams = 0 := by simpa using List.all_eq_true.mp all _ host
    omega

theorem prelude_receives {sc : NameScope} {q : Modules.Path} {n : String} {dm : Modules.Domain} {d : Decl} {j : Nat}
    (res : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q = some (.prelude n dm))
    (mem : (DeclId.prelude n, d) ∈ Prelude.decls) (low : d.tparams.length ≤ j)
    (high : j < d.tparams.length + d.cparams) : ReceivesConst sc .typeName q j Ty.u64 := by
  unfold ReceivesConst
  rw [res]
  dsimp only
  rw [ite_eq_left (by rfl)]
  exact ⟨d, mem, low, high, rfl⟩

theorem inventoryScope_some {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {n : String}
    {accept : Modules.DeclKind → Bool} {src : NameScope} (h : inventoryScope pr l3 p m n accept = some src) :
    ∃ g b, (g, b) ∈ Modules.inventory p m ∧ b.name = n ∧ accept b.kind = true ∧
      src = NameScope.of pr l3 p m g b := by
  unfold inventoryScope at h
  obtain ⟨⟨g, b⟩, get, eq⟩ := Option.bind_eq_some_iff.mp h
  have both := List.find?_some get
  change (b.name == n && accept b.kind) = true at both
  have both := Bool.and_eq_true_iff.mp both
  exact ⟨g, b, List.mem_of_find?_eq_some get, eq_of_beq both.1, both.2, (Option.some.inj eq).symm⟩

theorem present {p : Program} (src : SourceFormat p) (n : ModId) {a : DeclView} (reg : p.isRegistered n = true)
    (mem : a ∈ (p.view n.interfaceFile).decls) : n.interfaceFile ∈ p.recordsOf n := by
  have file := src.interfaces n
  have nonempty : (p.view n.interfaceFile).decls.isEmpty = false := by
    cases e : (p.view n.interfaceFile).decls with
    | nil => rw [e] at mem; cases mem
    | cons => rfl
  simpa [SourceRecord.interfaceRecorded, reg, nonempty] using file

section Declaration

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}
  {u : Modules.BoundUnit} {q : Modules.Path} {pt : Point} {s : Site} {j : Nat}

/-- A struct or enum of a module declares the header its identity has: the
inventory of its module declares its name once. -/
theorem Listed.program_receives (S : Listed pr l3 p m f d) (args : ArgumentsPass pr l3 p)
    (unit : Selection.InUnit u (NameScope.of pr l3 p m f d)) {r : DeclRef} {a : DeclView}
    (home : Selection.Home u r) (res : Modules.resolvePath pr p m f .typeName q = some (.decl r a))
    (kind : a.kind = .struct ∨ a.kind = .enum) {ks : List Kind}
    (known : nominalHeader (NameScope.of pr l3 p m f d) (DeclId.ofRef p.stdRoot r) = some ks)
    (hit : ks[j]? = some .const) : ∃ ty, ReceivesConst (NameScope.of pr l3 p m f d) .typeName q j ty := by
  have found : PartTypes.resolved (NameScope.of pr l3 p m f d) q = some (.decl r a) := by
    rw [resolved_path]
    exact res
  obtain ⟨dst, scope, ref⟩ := Resolution.resolved_scope
    (fun n _ reg _ _ mem => present S.source n reg mem) (RootFields.record_of S.listed).1 found
  have own := unit.scope home scope
  have same : dst = NameScope.of pr l3 p dst.m dst.f a := by
    obtain ⟨⟨n, g⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
    rfl
  have hd : dst.d = a := congrArg NameScope.d same
  have prog : dst.p = p := congrArg NameScope.p same
  have bound : Modules.boundUnit p = .ok u := unit.formed
  have hm : dst.m ∈ p.unitModules := by
    simpa only [Modules.Program.unitModules, bound] using own.home
  have listed : (dst.f, dst.d) ∈ moduleDecls dst.p dst.m :=
    List.mem_flatMap.mpr ⟨_, own.file, List.mem_map.mpr ⟨_, own.decl, rfl⟩⟩
  rw [prog, hd] at listed
  have mem : (dst.f, a) ∈ Modules.inventory p dst.m :=
    Resolution.inventory_mem listed (by rcases kind with k | k <;> rw [k] <;> decide)
  have back := DeclId.toRef_ofRef p.stdRoot r
  cases which : DeclId.ofRef p.stdRoot r with
  | prelude x =>
    rw [which, ref] at back
    cases back
  | host x =>
    rw [which] at known
    obtain ⟨_, _, bad, _⟩ := fixed_const (by intro _ _ h; cases h) known hit
    cases bad
  | program n x =>
    rw [which, ref] at back
    change DeclRef.decl n x = .decl dst.m a.name at back
    injection back with hn hx
    subst hn hx
    rw [which] at known
    obtain ⟨hdr, inner, eqk⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨src, at', rfl⟩ := Option.map_eq_some_iff.mp inner
    change header src = ks at eqk
    subst eqk
    obtain ⟨g, b, mem', name, nominal, rfl⟩ := inventoryScope_some at'
    have domain : b.kind.domain = a.kind.domain := by
      have all (k : Modules.DeclKind) : (k == .struct || k == .enum) = true → k.domain = .typeName := by
        cases k <;> decide
      rw [all b.kind nominal]
      rcases kind with k | k <;> rw [k] <;> rfl
    have eq := inventoryConditionsGiveOnce pr l3 p dst.m (args _ hm).1 _ mem' _ mem name domain
    cases eq
    rw [header_eq] at hit
    obtain ⟨n, ty, get⟩ := const_param hit
    refine ⟨ty, receives_decl (n := n) (dst := dst) res scope ?_⟩
    rw [same]
    exact get

/-! ## The head of a written type application -/

theorem typeName_kinds {sc : NameScope} (encoding : ArgumentEncoding) {ws : List TyW} {found : Found}
    {xs : List Argument} {c : CArg} (get : lookup sc (typeNameUse q pt s) = .ok found)
    (ok : typeApplicationFault sc pt s q ws = none) (read : Expands sc pt s ws xs)
    (hit : xs[j]? = some (.constant c)) :
    ∃ id ts cs fs, namedTy found [] sc = .named id ts cs fs ∧
      ((nominalHeader sc id).getD ((nominalParams sc q pt).map kindOf))[j]? = some .const := by
  obtain ⟨_, law⟩ := encoding
  obtain ⟨args, actual, kinds⟩ := law.expandedKinds read
  have actual := Scope.argumentKinds_of (congrArg Prod.fst actual)
  have here : (args.map XArg.kindOf)[j]? = some .const := by
    rw [kinds]
    exact const_kind hit
  cases named : namedTy found [] sc with
  | named id ts cs fs =>
    refine ⟨id, ts, cs, fs, rfl, ?_⟩
    simp only [typeApplicationFault, get, actual, named, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · rename_i same
      refine const_prefix here ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at same
      exact same.imp_right And.left
    · cases ok
  | _ =>
    exfalso
    simp only [typeApplicationFault, get, actual, named, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · rename_i same
      simp only [Bool.and_false, Bool.or_false, beq_iff_eq] at same
      rw [same] at here
      cases j <;> simp at here
    · cases ok

theorem nominal_kind (k : Modules.DeclKind) (c : DeclClass) (hc : c ∈ kindClasses k)
    (ad : c ∈ [DeclClass.genericType, .nominalType]) : k = .struct ∨ k = .enum := by
  revert hc ad
  cases k <;> cases c <;> decide

theorem Listed.typeName_receives (S : Listed pr l3 p m f d) (args : ArgumentsPass pr l3 p)
    (unit : Selection.InUnit u (NameScope.of pr l3 p m f d)) (path : q ∈ d.paths) {ws : List TyW}
    {found : Found} {xs : List Argument} {c : CArg}
    (get : lookup (NameScope.of pr l3 p m f d) (typeNameUse q pt s) = .ok found)
    (ok : typeApplicationFault (NameScope.of pr l3 p m f d) pt s q ws = none)
    (read : Expands (NameScope.of pr l3 p m f d) pt s ws xs) (hit : xs[j]? = some (.constant c)) :
    ∃ ty, ReceivesConst (NameScope.of pr l3 p m f d) .typeName q j ty := by
  obtain ⟨id, ts, cs, fs, named, kind⟩ := typeName_kinds argumentEncoding get ok read hit
  have known := typeName_header (RootFields.record_of S.listed).1 S.source.interfacesRecorded get named
  obtain ⟨ks, known⟩ := Option.isSome_iff_exists.mp known
  rw [known, Option.getD_some] at kind
  cases found with
  | «local» l => simp [namedTy] at named
  | target t cls =>
    obtain ⟨res, inTarget, admitted⟩ := PartTypes.target_source (u := typeNameUse q pt s) rfl get
    rw [resolved_path] at res
    cases t with
    | decl r a =>
      have eq : id = DeclId.ofRef p.stdRoot r := PartTypes.namedTy_target named
      subst eq
      exact S.program_receives args unit (unit.declaration (use := typeNameUse q pt s) (.inr path) get) res
        (nominal_kind _ cls inTarget admitted) known kind
    | prelude n dm =>
      have eq : id = .prelude n := PartTypes.namedTy_target named
      subst eq
      obtain ⟨n', decl, same, mem, low, high⟩ := fixed_const (by intro _ _ h; cases h) known kind
      cases same
      exact ⟨_, prelude_receives res mem low high⟩
    | module => simp [namedTy] at named
    | variant => simp [namedTy] at named

end Declaration

/-! ## The interface a binding names -/

theorem binding_receives {sc : NameScope} (locals : sc.locals = localsOf sc.d) {q : Modules.Path}
    {items : List TyW} {dst : NameScope} {xs : List Argument} {j : Nat} {c : CArg}
    (target : BindingResult sc q items dst xs) (kinds : xs.map Argument.kind = header dst)
    (hit : xs[j]? = some (.constant c)) : ∃ ty, ReceivesConst sc .typeName q j ty := by
  obtain ⟨⟨r, i, group, scope⟩, _⟩ := target
  have res := (PartTypes.target_source (u := bindUse q _) rfl (Resolution.binding_interface locals group)).1
  rw [resolved_path] at res
  have decl : dst.d = i := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
    rfl
  have here := const_kind hit
  rw [kinds, header_eq, decl] at here
  obtain ⟨n, ty, get⟩ := const_param here
  exact ⟨ty, receives_decl res scope get⟩

/-! ## The function a callable names -/

section Callable

variable {sc : NameScope} {u : Modules.BoundUnit} {q : Modules.Path} {pt : Point} {s : Site} {j : Nat}
  {ks : List Kind}

theorem callable_path {t : Target} {cls : DeclClass} (get : lookup sc (fnArgUse q pt s) = .ok (.target t cls)) :
    Modules.resolvePath sc.pr sc.p sc.m sc.f .callable q = some t := by
  obtain ⟨⟨md, dom, res⟩, cl, adm⟩ := lexical_source (u := fnArgUse q pt s) rfl get
  rcases dom with rfl | rfl
  · exact res
  · have no := value_class (l3 := sc.l3) res cls cl
    have yes : [DeclClass.function, .fnParam].contains cls = true := List.contains_iff_mem.mpr adm
    rw [yes] at no
    cases no

theorem prelude_function_receives {n : String} {dm : Modules.Domain} {cls : DeclClass}
    (get : lookup sc (fnArgUse q pt s) = .ok (.target (.prelude n dm) cls))
    (known : functionHeader sc (.prel n) = some ks) (hit : ks[j]? = some .const) :
    ∃ ty, ReceivesConst sc .callable q j ty := by
  obtain ⟨sig, spec, rfl⟩ := Option.map_eq_some_iff.mp known
  obtain ⟨name, ty, at'⟩ := const_param hit
  refine ⟨ty, ?_⟩
  unfold ReceivesConst
  rw [callable_path get]
  dsimp only
  rw [ite_eq_right (by decide)]
  exact ⟨sig, name, spec, at'⟩

theorem source_receives (unit : Selection.InUnit u sc) (path : q ∈ sc.d.paths) {r : DeclRef} {a : DeclView}
    {cls : DeclClass} (get : lookup sc (fnArgUse q pt s) = .ok (.target (.decl r a) cls))
    (known : functionHeader sc r = some ks) (hit : ks[j]? = some .const) :
    ∃ ty, ReceivesConst sc .callable q j ty := by
  obtain ⟨n, g, _, source, hdr⟩ := ApplicationReports.sourceHeader unit path get
  rw [Option.some.inj (known.symm.trans hdr), header_eq] at hit
  obtain ⟨name, ty, at'⟩ := const_param hit
  exact ⟨ty, receives_decl (callable_path get) (by simp only [scopeOf, source, Option.map_some]) at'⟩

theorem target_receives (unit : Selection.InUnit u sc) (path : q ∈ sc.d.paths) {qualifier : List TyW}
    {target : FnArgTarget} {r : DeclRef} (found : fnArgTarget sc q pt s qualifier = .ok target)
    (ref : target.ordinaryRef = some r) (known : functionHeader sc r = some ks) (hit : ks[j]? = some .const) :
    ∃ ty, ReceivesConst sc .callable q j ty := by
  have get := ApplicationReports.ordinary found ref
  unfold ordinaryFnArgTarget at get
  split at get
  next id a cls look =>
    cases get
    change some id = some r at ref
    cases ref
    exact source_receives unit path look known hit
  next name dm cls look =>
    cases get
    change some (DeclRef.prel name) = some r at ref
    cases ref
    exact prelude_function_receives look known hit
  · split at get <;> cases get
    cases ref
  · cases get
  · cases get

theorem callee_receives {cx : TCtx} {c : Modules.CallW} {m : ModId} {f : FileId} {d : DeclView}
    (call : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.source m f d))
    (hit : (header (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d))[j]? = some .const) :
    ∃ ty, ReceivesConst cx.sc .callable c.callee j ty := by
  obtain ⟨r, cls, get, file⟩ := Selection.callee_source call
  rw [header_eq] at hit
  obtain ⟨n, ty, at'⟩ := const_param hit
  exact ⟨ty, receives_decl (callable_path get) (by simp only [scopeOf, file, Option.map_some]) at'⟩

end Callable

/-! ## The place of a head -/

section Places

variable {d : DeclView} {pt : Point} {s : Site} {w : TyW} {ws : List TyW}

/-- The list of a head with arguments is read where it is written, head
included. -/
def PlacedIn (d : DeclView) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∀ pre tok (items : List TyW) rest, children tok = items.length → w = pre ++ tok :: rest →
    ∀ extra tail : TyW,
      takeItems ((rest ++ extra).length + 1) items.length (rest ++ extra) = some (items, tail) →
      Slice d pt s (tok :: items.flatten) ∧ ∀ v ∈ items, SourceRecord.arguments 1 v = true

theorem replayed {tail suffix : TyW} {items : List TyW}
    (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true) (len : ws.length = items.length)
    (cut : takeItems ((ws.flatten ++ suffix).length + 1) items.length
      (ws.flatten ++ suffix) = some (items, tail)) : ws = items := by
  have back := ArgumentExpansion.Prefix.replay (fuel := (ws.flatten ++ suffix).length + 1) each
    (by rw [List.length_append]; omega) suffix
  rw [len, cut] at back
  exact (congrArg Prod.fst (Option.some.inj back)).symm

theorem placed_slice (src : Slice d pt s w) (complete : SourceRecord.arguments 1 w = true) :
    PlacedIn d pt s w := by
  rintro before tok items after count rfl extra tail cut
  obtain ⟨m, ok⟩ := ArgumentExpansion.Prefix.token_tail complete
  rw [count] at ok
  obtain ⟨parts, later, take, size, _, _, each⟩ :=
    ArgumentExpansion.Prefix.split (m := m) (n := items.length) ok (Nat.lt_succ_self after.length)
  have part := Selection.partition_items take
  rw [← part, List.append_assoc] at cut
  have eq := replayed each size cut
  subst eq
  rw [← part] at src
  exact ⟨src.sub (before := before) (after := later), each⟩

theorem placed_list (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true) (src : ∀ w ∈ ws, Slice d pt s w) :
    PlacedIn d pt s ws.flatten := by
  induction ws with
  | nil => intro before tok items after _ eq; simp at eq
  | cons w ws ih =>
    intro before tok items after count eq extra tail cut
    rw [List.flatten_cons] at eq
    rcases ArgumentExpansion.token_in_append eq with ⟨inside, first, rfl⟩ | ⟨start, _, last⟩
    · rw [List.append_assoc] at cut
      exact placed_slice (src w List.mem_cons_self) (each w List.mem_cons_self) before tok items inside
        count first _ _ cut
    · exact ih (List.forall_mem_cons.mp each).2 (List.forall_mem_cons.mp src).2 start tok items after
        count last _ _ cut

/-- Where the list at a head comes from: a slice of a written row, whose
head at the start of its root is that of a header type, or one of the lists
a record stores apart from its head. -/
inductive HeadPlace (d : DeclView) : Nat → Point → Site → WTok → List TyW → Prop
  | slice (head : Nat) (pt : Point) (s : Site) (tok : WTok) (items : List TyW) :
      Slice d pt s (tok :: items.flatten) → (∀ v ∈ items, SourceRecord.arguments 1 v = true) →
      (head ≠ 0 ∨ pt = none ∧ ∃ i rest, d.constRoots[i]? = some (none, tok :: rest, s) ∧
        d.isTypeRoot i = true ∧ ¬(i = 0 ∧ d.bindsTo.isSome = true) ∧
        ((none, tok :: rest, s) ∈ d.constHeader ∨ (s, tok :: rest) ∈ headerTypeRoots d)) →
      HeadPlace d head pt s tok items
  | binding (q : Modules.Path) (items : List TyW) : d.bindsTo = some (q, items) →
      HeadPlace d 0 none d.site (.name q items.length) items
  | initializer (c : Modules.CallW) : c ∈ d.initializerCalls →
      HeadPlace d 0 none c.site (.name c.callee c.bare.length) c.bare
  | construction (i : Nat) (c : Modules.CallW) : (i, c) ∈ d.writtenCalls →
      HeadPlace d 0 (some i) c.site (.name c.callee c.bare.length) c.bare
  | call (i : Nat) (c : Modules.CallW) : (i, c) ∈ d.writtenCalls →
      HeadPlace d 0 (some i) c.site (.fnArg c.callee c.targs.length) c.targs
  | entry (e : Modules.BindEntry) : e ∈ d.entries →
      HeadPlace d 0 none e.site (.fnArg e.fn e.targs.length e.qualifier.length) (e.qualifier ++ e.targs)

theorem stored_place {tok : WTok} (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true)
    (src : ∀ w ∈ ws, Slice d pt s w) (top : HeadPlace d 0 pt s tok ws) (own : children tok = ws.length)
    {pre : TyW} {t : WTok} {items : List TyW} {rest tail : TyW} (count : children t = items.length)
    (eq : tok :: ws.flatten = pre ++ t :: rest)
    (cut : takeItems (rest.length + 1) items.length rest = some (items, tail)) :
    HeadPlace d pre.length pt s t items := by
  cases pre with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have same := replayed (suffix := []) (tail := tail) each (own.symm.trans count) (by simpa using cut)
    subst same
    exact top
  | cons x pre =>
    obtain ⟨here, full⟩ := placed_list each src pre t items rest count (List.cons.inj eq).2 [] tail
      (by simpa using cut)
    exact .slice _ _ _ _ _ here full (.inl (by simp))

theorem type_place (src : Slice d none s w) (full : SourceRecord.arguments 1 w = true)
    (root : ∃ i, d.constRoots[i]? = some (none, w, s) ∧ d.isTypeRoot i = true ∧ (i ≠ 0 ∨ d.bindsTo = none))
    (listed : (none, w, s) ∈ d.constHeader ∨ (s, w) ∈ headerTypeRoots d)
    {pre : TyW} {t : WTok} {items : List TyW} {rest tail : TyW} (count : children t = items.length)
    (eq : w = pre ++ t :: rest) (cut : takeItems (rest.length + 1) items.length rest = some (items, tail)) :
    HeadPlace d pre.length none s t items := by
  obtain ⟨here, each⟩ := placed_slice src full pre t items rest count eq [] tail (by simpa using cut)
  refine .slice _ _ _ _ _ here each ?_
  cases pre with
  | nil =>
    obtain ⟨i, get, typeRoot, other⟩ := root
    rw [List.nil_append] at eq
    subst eq
    refine .inr ⟨rfl, i, rest, get, typeRoot, ?_, listed⟩
    rintro ⟨rfl, b⟩
    rcases other with h | h
    · exact h rfl
    · simp [h] at b
  | cons => exact .inl (by simp)

/-- Every const application with arguments has one of those places. -/
theorem head_place (shaped : SourceRecord.shape d = true) {root : Nat}
    (get : d.constRoots[root]? = some (pt, w, s)) {pre : TyW} {t : WTok} {items : List TyW} {rest tail : TyW}
    (count : children t = items.length) (some' : items ≠ []) (eq : w = pre ++ t :: rest)
    (cut : takeItems (rest.length + 1) items.length rest = some (items, tail)) :
    HeadPlace d pre.length pt s t items := by
  have mem := List.mem_of_getElem? get
  simp only [DeclView.constRoots, List.mem_append] at mem
  rcases mem with ((header | app) | generic) | suffix
  · have listed := header
    rw [ArgumentExpansion.header_eq, List.mem_append] at header
    rcases header with binding | ordinary
    · obtain ⟨⟨q, xs⟩, hx, e⟩ := List.mem_map.mp binding
      have bind : d.bindsTo = some (q, xs) := by simpa using hx
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have role : ArgumentExpansion.Actuals d none d.site xs := .binding (.inl ⟨rfl, q, bind⟩)
      exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.binding q xs bind) rfl count eq cut
    · have point : pt = none := headerTypes_point ordinary
      subst point
      obtain ⟨written, rowShape⟩ := ArgumentExpansion.header_row shaped ordinary
      have pos := ArgumentExpansion.header_at ordinary
      have src := Slice.of_type written pos
      change ArgumentExpansion.TypeRowShape w at rowShape
      rcases rowShape with full | ⟨ts, rfl, full⟩
      · exact type_place src full pos (.inl listed) count eq cut
      · cases pre with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj eq
          obtain ⟨its, take, each⟩ : ∃ its, takeItems (ts.length + 1) 1 ts = some (its, []) ∧
              ∀ v ∈ its, SourceRecord.arguments 1 v = true := by
            obtain ⟨its, after, take, _, _, done, each⟩ :=
              ArgumentExpansion.Prefix.split (m := 0) (n := 1) (by simpa using full) (Nat.lt_succ_self ts.length)
            have empty : after = [] := by simpa [SourceRecord.arguments] using done
            rw [empty] at take
            exact ⟨its, take, each⟩
          rw [← count] at cut
          change takeItems (ts.length + 1) 1 ts = _ at cut
          have pair := Option.some.inj (take.symm.trans cut)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
          have flat := Selection.partition_items take
          rw [List.append_nil] at flat
          obtain ⟨i, at', typeRoot, other⟩ := pos
          refine .slice _ _ _ _ _ (by rw [flat]; exact src) each (.inr ⟨rfl, i, ts, at', typeRoot, ?_, .inl listed⟩)
          rintro ⟨rfl, b⟩
          rcases other with h | h
          · exact h rfl
          · simp [h] at b
        | cons x pre =>
          obtain ⟨here, each⟩ := placed_slice src.contiguous full pre t items rest count (List.cons.inj eq).2
            [] tail (by simpa using cut)
          exact .slice _ _ _ _ _ here each (.inl (by simp))
  · simp only [DeclView.applicationRoots, List.mem_append] at app
    rcases app with (((init | call) | destr) | entry)
    · obtain ⟨c, hc, e⟩ := List.mem_map.mp init
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have role := ArgumentExpansion.Actuals.initializer c hc
      exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.initializer c hc) rfl count eq cut
    · obtain ⟨⟨i, c⟩, hc, inside⟩ := List.mem_flatMap.mp call
      try dsimp only at inside
      rcases List.mem_append.mp inside with explicit | construction
      · split at explicit <;> try contradiction
        have e := List.mem_singleton.mp explicit
        simp only [appRoot, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have role : ArgumentExpansion.Actuals d (some i) c.site c.targs := .call i c hc (.inr rfl)
        exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.call i c hc)
          (children_fn _ _) count eq cut
      · split at construction <;> try contradiction
        have e := List.mem_singleton.mp construction
        simp only [appRoot, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have role : ArgumentExpansion.Actuals d (some i) c.site c.bare := .call i c hc (.inl rfl)
        exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.construction i c hc) rfl
          count eq cut
    · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp destr
      have fmt := shaped
      simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
      obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := fmt
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).2
      try dsimp only at hr
      split at hr <;> try contradiction
      rename_i q args _ _ _ _ kind
      have e := List.mem_singleton.mp hr
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [kind, Bool.and_eq_true, List.isEmpty_iff] at ok
      obtain rfl := ok.2
      cases pre with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        exact (some' (List.length_eq_zero_iff.mp count.symm)).elim
      | cons => have absurd := (List.cons.inj eq).2; simp at absurd
    · obtain ⟨e, he, same⟩ := List.mem_map.mp entry
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      have fmt := shaped
      simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
      obtain ⟨_, _, _, _, _, _, _, entries, _⟩ := fmt
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2
      exact stored_place (List.all_eq_true.mp ok) (fun _ h => ArgumentExpansion.entry_slice he h)
        (.entry e he) (by simp [children]) count eq cut
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp generic
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have pos := ArgumentExpansion.generic_at (d := d)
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
    exact type_place (Slice.of_type written pos) full pos
      (.inr (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))) count eq cut
  · exfalso
    obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp suffix
    obtain ⟨atom, ha, e⟩ := List.mem_filterMap.mp hr
    have fmt := shaped
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
    obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := fmt
    have ok := List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).1 atom ha
    cases atom <;> try contradiction
    dsimp only at e
    split at e <;> cases e
    change SourceRecord.literal _ _ = true at ok
    unfold SourceRecord.literal at ok
    have leaf : ∀ x : WTok, children x = 0 → [x] = pre ++ t :: rest → False := by
      intro x zero e
      cases pre with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj e
        exact some' (List.length_eq_zero_iff.mp (count.symm.trans zero))
      | cons => have absurd := (List.cons.inj e).2; simp at absurd
    split at ok
    · simp at eq
    · exact leaf _ rfl eq
    · exact leaf _ rfl eq
    · contradiction

end Places

end Kernel.L3.ConstReceivers
