module

public import Whitefoot.TypeProof.ArgumentParamScopes
public import Whitefoot.TypeProof.ArgumentRows
public import Whitefoot.TypeProof.ArgumentLists
public import Whitefoot.TypeProof.ArgumentCallables
public import Whitefoot.TypeProof.ApplicationHeaders
public import Whitefoot.TypeProof.ConstSources
public import Whitefoot.TypeProof.WrittenUses

/-! # Kinds of the function arguments a declaration writes

A function node of an expansion comes from a raw function token of the
record, whose FN-3 check (condition 6) compares its complete argument
list with the callee's header, or from a binding entry, whose FN-2 check
does the same at the entry. A shaped record splits the token's items as
the expansion does. A bare name, which a member's prefix reads, has no
children. A member renamed into its receiver keeps the kinds of its
interface's functions, since the forwarded binders hold no function. -/

@[expose] public section


namespace Kernel.L3

open ApplicationReports
open ArgumentExpansion (Slice Actuals)
open Modules (Site TyW WTok)

/-- Every function node of the list takes arguments of its header's kinds. -/
def FnOk (sc : NameScope) (xs : List Argument) : Prop :=
  ∀ x ∈ xs, ∀ r ys ks, Subterm x (.function r ys) → functionHeader sc r = some ks →
    ys.map Argument.kind = ks

/-- Where an expanded item is read from: a complete slice of the
record's raw rows, a binding entry's item, or a bare name in the record's
paths. -/
def ItemSource (sc : NameScope) (pt : Point) (w : TyW) : Prop :=
  (∃ s, Slice sc.d pt s w ∧ SourceRecord.arguments 1 w = true) ∨
  (pt = none ∧ ∃ e ∈ sc.d.entries, w = entryItem e) ∨
  ∃ q, w = [.name q 0] ∧ q ∈ sc.d.paths

theorem reports_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p) :
    ApplicationReports sc := by
  obtain ⟨hm, hd⟩ := v.moduleDecl
  have h := applicationReportChecks sc.pr sc.l3 sc.p sc.m hm (pass sc.m hm).1 sc.f sc.d hd
  rw [v.original]
  exact h

theorem record_shape {sc : NameScope} (v : InRecord sc) (records : CompleteRecords sc.p) :
    SourceRecord.shape sc.d = true := by
  obtain ⟨_, unit⟩ := v.selected
  exact records _ _ unit.decl

/-- `functionHeader` reads only the program and its parameters. -/
theorem fnOk_same {sc sc' : NameScope} (hpr : sc'.pr = sc.pr) (hl3 : sc'.l3 = sc.l3)
    (hp : sc'.p = sc.p) {xs : List Argument} (h : FnOk sc' xs) : FnOk sc xs := by
  intro x hx r ys ks sub hk
  apply h x hx r ys ks sub
  cases r <;> simp only [functionHeader, hpr, hl3, hp] at hk ⊢ <;> exact hk

/-! ## Nodes with no function -/

theorem const_shape {a b : Argument} (h : Subterm a b) :
    ∀ c, a = .constant c → ∃ c', b = .constant c' := by
  induction h with
  | self a => intro c eq; exact ⟨c, eq⟩
  | nominal => intro c eq; cases eq
  | function => intro c eq; cases eq
  | left o x y a _ ih => intro c _; exact ih x rfl
  | right o x y a _ ih => intro c _; exact ih y rfl

theorem atom_free {a : Argument} {t : Ty} (part : typePart a = some t)
    (plain : ∀ d ts cs fs, t ≠ .named d ts cs fs) (r : Modules.DeclRef) (ys : List Argument) :
    ¬ Subterm a (.function r ys) := by
  intro sub
  cases a with
  | nominal d xs =>
    simp only [typePart, Option.some.injEq] at part
    exact plain _ _ _ _ part.symm
  | function => simp [typePart] at part
  | constant c =>
    obtain ⟨_, e⟩ := const_shape sub c rfl
    cases e
  | _ => cases sub

theorem forwards_free {sc : NameScope} {gi : Nat} {g : Modules.Generic} :
    ∀ x ∈ forwards sc gi g, ∀ r ys, ¬ Subterm x (.function r ys) := by
  intro x hx r ys sub
  unfold forwards at hx
  rcases List.mem_append.mp hx with hb | hf
  · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hb
    split at sub <;> cases sub
  · obtain ⟨⟨j, n⟩, _, e⟩ := List.mem_filterMap.mp hf
    try dsimp only at e
    split at e <;> cases e
    cases sub

/-! ## Sources of the items read below a source -/

theorem name_children {sc : NameScope} {pt : Point} {q : Modules.Path} {n : Nat} {rest : TyW}
    {items : List TyW} (src : ItemSource sc pt (.name q n :: rest))
    (take : takeItems (rest.length + 1) n rest = some (items, [])) :
    ∀ w ∈ items, ItemSource sc pt w := by
  rcases src with ⟨s', slice, full⟩ | ⟨_, e, _, eq⟩ | ⟨q', eq, _⟩
  · simp only [SourceRecord.arguments, Bool.and_eq_true, Nat.zero_add] at full
    obtain ⟨parts, split, len, each⟩ := ArgumentExpansion.Prefix.children_of full.2
    subst split len
    rw [ArgumentExpansion.Prefix.whole each] at take
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at take
    subst take
    intro w hw
    exact .inl ⟨s', slice.child hw, each w hw⟩
  · unfold entryItem entryStream at eq
    split at eq <;> simp at eq
  · simp only [List.cons.injEq, WTok.name.injEq] at eq
    obtain ⟨⟨_, rfl⟩, rfl⟩ := eq
    simp [takeItems] at take
    subst take
    intro w hw
    cases hw

theorem name_path {sc : NameScope} {pt : Point} {q : Modules.Path}
    (src : ItemSource sc pt [.name q 0]) : q ∈ sc.d.paths := by
  rcases src with ⟨s', slice, _⟩ | ⟨_, e, _, eq⟩ | ⟨q', eq, path⟩
  · obtain ⟨pre, tail, row⟩ := slice.raw
    exact Selection.written_raw row (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
  · unfold entryItem entryStream at eq
    split at eq <;> simp at eq
  · simp only [List.cons.injEq, WTok.name.injEq, and_true] at eq
    subst eq
    exact path

theorem fn_paths {sc : NameScope} {pt : Point} {q : Modules.Path} {n a : Nat} {rest : TyW}
    (src : ItemSource sc pt (.fnArg q n a :: rest)) : ∀ p ∈ q.callablePaths, p ∈ sc.d.paths := by
  intro p hp
  rcases src with ⟨s', slice, _⟩ | ⟨_, e, he, eq⟩ | ⟨q', eq, _⟩
  · obtain ⟨pre, tail, row⟩ := slice.raw
    exact Selection.written_raw row (.fnArg q n a) (by simp) p hp
  · exact Selection.written_entry he (.fnArg q n a) (by rw [← eq]; simp) p hp
  · simp at eq

theorem member_path {sc : NameScope} {q : Modules.Path} {pt : Point} {s : Site}
    {r : Modules.DeclRef} {b : Modules.DeclView} {j : Nat}
    (h : fnArgTarget sc q pt s = .ok (.member r b j)) :
    { q with comps := q.comps.dropLast } ∈ q.callablePaths := by
  have g : fnArgGroup sc q pt s = some (.binding r b) := fnArgTarget_origin h
  unfold fnArgGroup at g
  obtain ⟨q', hq, _⟩ := Option.bind_eq_some_iff.mp g
  have long : ¬ q.comps.length < 2 := by
    intro short
    simp [Modules.Path.memberQualifier?, short] at hq
  simp [Modules.Path.callablePaths, long]

/-- The items of a function token at a source, with the raw token or the
entry that FN-3 or FN-2 judges. -/
theorem fn_items {sc : NameScope} {pt : Point} {q : Modules.Path} {n : Nat} {rest : TyW}
    {items : List TyW} (v : InRecord sc) (records : CompleteRecords sc.p)
    (src : ItemSource sc pt (.fnArg q n :: rest))
    (take : takeItems (rest.length + 1) n rest = some (items, [])) :
    (∀ w ∈ items, ItemSource sc pt w) ∧
    ((∃ site qs, RawFunction sc pt site qs q [] items) ∨
      (pt = none ∧ ∃ e ∈ sc.d.entries, e.fn = q ∧ e.qualifier = [] ∧ e.targs = items)) := by
  rcases src with ⟨s', slice, full⟩ | ⟨hpt, e, he, eq⟩ | ⟨q', eq, _⟩
  · simp only [SourceRecord.arguments, Bool.and_eq_true, Nat.zero_add] at full
    obtain ⟨qual, ws, split, qlen, len, each⟩ :=
      ArgumentExpansion.Prefix.function_of (a := 0) (k := n) (by simpa using full.2)
    have none : qual = [] := List.eq_nil_of_length_eq_zero qlen
    subst none split len
    have whole := ArgumentExpansion.Prefix.whole (items := ws)
      (fun w hw => each w (List.mem_append_right _ hw))
    simp only [List.nil_append] at take
    rw [whole] at take
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at take
    subst take
    refine ⟨fun w hw => .inl ⟨s', slice.child (by simpa using hw), each w (by simpa using hw)⟩,
      .inl ?_⟩
    exact ArgumentExpansion.Slice.function (qualifier := []) slice each
  · subst hpt
    have shape := record_shape v records
    rw [ArgumentExpansion.Prefix.entry_item shape he] at eq
    simp only [entryStream, List.cons.injEq, WTok.fnArg.injEq] at eq
    obtain ⟨⟨rfl, rfl, hqual⟩, rfl⟩ := eq
    have empty : e.qualifier = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [empty, List.nil_append] at take
    have role : Actuals sc.d none e.site e.targs := Actuals.binding (.inr ⟨e, he, rfl, rfl⟩)
    have each := role.complete shape
    rw [ArgumentExpansion.Prefix.whole each] at take
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at take
    subst take
    exact ⟨fun w hw => .inl ⟨_, role.slice hw, each w hw⟩, .inr ⟨rfl, e, he, rfl, empty, rfl⟩⟩
  · simp at eq

/-! ## The callee's header when it takes no arguments -/

theorem closed_header {sc : NameScope} (v : InRecord sc) {q : Modules.Path} {pt : Point}
    {s : Site} {target : FnArgTarget} {r : Modules.DeclRef} {ks : List Kind}
    (path : q ∈ sc.d.paths) (found : fnArgTarget sc q pt s = .ok target)
    (ref : target.ordinaryRef = some r) (takes : target.takesArguments sc = false)
    (hk : functionHeader sc r = some ks) : ks = [] := by
  obtain ⟨_, unit⟩ := v.selected
  cases target with
  | source r0 d =>
    simp only [FnArgTarget.ordinaryRef, Option.some.injEq] at ref
    subst ref
    have empty : d.header.generics = [] := by
      simpa [FnArgTarget.takesArguments] using takes
    have params := ApplicationReports.callableHeaders unit q path pt s [] (.source r0 d) r0 ks
      found rfl hk
    have get := ApplicationReports.ordinary found (r := r0) rfl
    unfold ordinaryFnArgTarget at get
    split at get
    next id d' cls lookupOk =>
      cases get
      have zero : ∀ csc, expandParams csc d.header.generics = [] := by
        intro csc
        rw [empty]
        rfl
      simp only [ApplicationReports.callableParams, functionParams, lookupOk, zero] at params
      rw [← params]
      cases scopeOf sc r0 d <;> rfl
    all_goals (repeat' split at get) <;> cases get
  | prelude n =>
    simp only [FnArgTarget.ordinaryRef, Option.some.injEq] at ref
    subst ref
    simp only [FnArgTarget.takesArguments, Bool.or_eq_false_iff] at takes
    obtain ⟨-, gens⟩ := takes
    simp only [functionHeader] at hk
    cases hs : sc.l3.prelSig n with
    | none => simp [hs] at hk
    | some sig =>
      have g : sig.generics = [] := by simpa [hs] using gens
      simp only [hs, Option.map_some, Option.some.injEq, g] at hk
      rw [← hk]
      rfl
  | formal => simp [FnArgTarget.ordinaryRef] at ref
  | member => simp [FnArgTarget.ordinaryRef] at ref

/-! ## The induction over an expansion -/

theorem top_kinds {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {n : Nat}
    {rest : TyW} {items : List TyW} {target : FnArgTarget} {r : Modules.DeclRef}
    {args : List Argument} {ks : List Kind} (v : InRecord sc)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (src : ItemSource sc pt (.fnArg q n :: rest)) (found : fnArgTarget sc q pt s = .ok target)
    (ref : target.ordinaryRef = some r) (valid : (target.takesArguments sc || n == 0) = true)
    (take : takeItems (rest.length + 1) n rest = some (items, []))
    (inner : Expands sc pt s items args) (hk : functionHeader sc r = some ks) :
    args.map Argument.kind = ks := by
  have clean := clean_of v pass
  have reports := reports_of v pass
  cases takes : target.takesArguments sc with
  | false =>
    have zero : n = 0 := by simpa [takes] using valid
    subst zero
    simp [takeItems] at take
    obtain ⟨rfl, rfl⟩ := take
    cases inner
    rw [closed_header v (fn_paths src q (by simp [Modules.Path.callablePaths])) found ref takes hk]
    rfl
  | true =>
    apply Classical.byContradiction
    intro wrong
    obtain ⟨_, raw | ⟨rfl, e, he, rfl, empty, rfl⟩⟩ := fn_items v records src take
    · obtain ⟨site, qs, raw⟩ := raw
      have check := reports.raw pt site qs q [] items raw
      have found' : fnArgTarget sc q pt site [] = .ok target := found
      simp only [found'] at check
      obtain ⟨payload, bad⟩ := check.2 takes ⟨r, args, ks, ref, expansion_at inner site, hk, wrong⟩
      rw [clean] at bad
      simp at bad
    · have clause := reports.entries.1 e he
      have found' : fnArgTarget sc e.fn none e.site e.qualifier = .ok target := by
        rw [empty]
        exact found
      simp only [found'] at clause
      have bad := clause.2 takes r args ks ref (expansion_at inner e.site) hk wrong
      rw [clean] at bad
      exact not_cites bad

theorem expansion_functions {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs : List Argument} (h : Expands sc pt s ws xs) :
    InRecord sc → ArgumentsPass sc.pr sc.l3 sc.p → CompleteRecords sc.p →
      (∀ w ∈ ws, ItemSource sc pt w) → FnOk sc xs := by
  induction h with
  | nil => intro _ _ _ _ x hx; cases hx
  | append sc pt s x xs ys zs _ _ ih iy =>
    intro v pass records src a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih v pass records
        (fun w hw => src w (List.mem_cons.mpr (.inl (List.mem_singleton.mp hw)))) a h
    · exact iy v pass records (fun w hw => src w (List.mem_cons_of_mem _ hw)) a h
  | const sc pt s c a _ =>
    intro _ _ _ _ x hx r ys ks sub
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨_, e⟩ := const_shape sub _ rfl
    cases e
  | atom sc pt s w t a _ _ plain part =>
    intro _ _ _ _ x hx r ys ks sub
    obtain rfl := List.mem_singleton.mp hx
    exact (atom_free part plain r ys sub).elim
  | nominal sc pt s q n rest items d ts cs fs args _ take _ _ ih =>
    intro v pass records src x hx r ys ks sub
    obtain rfl := List.mem_singleton.mp hx
    cases sub with
    | nominal _ _ z _ hz inner =>
      exact ih v pass records (name_children (src _ List.mem_cons_self) take) z hz r ys ks inner
  | formal =>
    intro _ _ _ _ x hx r ys ks sub
    obtain rfl := List.mem_singleton.mp hx
    cases sub
  | function sc pt s q n rest items target r args found ref valid take inner ih =>
    intro v pass records src x hx r' ys ks sub hk
    obtain rfl := List.mem_singleton.mp hx
    have here := src _ List.mem_cons_self
    cases sub with
    | self => exact top_kinds v pass records here found ref valid take inner hk
    | function _ _ z _ hz deeper =>
      exact ih v pass records (fn_items v records here take).1 z hz r' ys ks deeper hk
  | boundMember sc pt s q r b j src args selected found _ _ hp _ ih =>
    intro v pass records srcs x hx r' ys ks sub hk
    obtain rfl := List.mem_singleton.mp hx
    have path := fn_paths (srcs _ List.mem_cons_self) _ (member_path found)
    have get : args[args.length - b.entries.length + j]? = some x := hp
    exact ih v pass records (fun w hw => .inr (.inr ⟨_, List.mem_singleton.mp hw, path⟩))
      x (List.mem_of_getElem? get) r' ys ks sub hk
  | binding sc pt s q r b bsc target items dst args entries group scope binds _ _ _ _ _ ia ie =>
    intro v pass records srcs x hx r' ys ks sub hk
    have path := name_path (srcs _ List.mem_cons_self)
    obtain ⟨vb, _, _⟩ := v.binding path group scope
    obtain ⟨m, f, rfl⟩ := scope_locals scope
    have shape := record_shape vb records
    have role : Actuals b none b.site items := Actuals.binding (.inl ⟨rfl, target, binds⟩)
    rcases List.mem_append.mp hx with h | h
    · exact fnOk_same rfl rfl rfl (ia vb pass records fun w hw =>
        .inl ⟨_, role.slice hw, role.complete shape w hw⟩) x h r' ys ks sub hk
    · exact fnOk_same rfl rfl rfl (ie vb pass records fun w hw => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        exact .inr (.inl ⟨rfl, e, he, rfl⟩)) x h r' ys ks sub hk
  | group =>
    intro _ _ _ _ x hx r' ys _ sub
    exact (forwards_free x hx r' ys sub).elim

/-! ## Written items -/

theorem referent_sources {sc : NameScope} {pt : Point} {s s' : Site} {w : TyW}
    (slice : Slice sc.d pt s' w) (full : SourceRecord.arguments 1 w = true) :
    ∀ v ∈ referentItems sc pt s w, ItemSource sc pt v := by
  intro v hv
  have here : ItemSource sc pt w := .inl ⟨s', slice, full⟩
  cases w with
  | nil => simp [SourceRecord.arguments] at full
  | cons tok rest =>
    cases tok with
    | run => simp [SourceRecord.arguments] at full
    | name q k =>
      rw [referentItems] at hv
      split at hv
      · split at hv
        · rename_i items take
          exact name_children here take v hv
        · obtain rfl := List.mem_singleton.mp hv
          exact here
      · obtain rfl := List.mem_singleton.mp hv
        exact here
    | _ =>
      obtain rfl := List.mem_singleton.mp hv
      exact here

theorem row_sources {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    (shape : SourceRecord.shape sc.d = true) (mem : (pt, w, s) ∈ expansionItems sc.d) :
    ∀ v ∈ referentItems sc pt s w, ItemSource sc pt v := by
  cases ArgumentExpansion.written_row shape mem with
  | header h =>
    have slice := ArgumentExpansion.Slice.of_type mem (ArgumentExpansion.header_at h)
    have form : ArgumentExpansion.TypeRowShape w := (ArgumentExpansion.header_row shape h).2
    rcases form with full | ⟨ts, rfl, full⟩
    · exact referent_sources slice full
    · intro v hv
      obtain rfl : v = ts := List.mem_singleton.mp hv
      exact .inl ⟨_, slice.contiguous, full⟩
  | generic g hg =>
    have pos := ArgumentExpansion.generic_at (d := sc.d) (row := (none, g.ty, sc.d.site))
      (List.mem_map.mpr ⟨g, hg, rfl⟩)
    obtain ⟨hm, kind⟩ := List.mem_filter.mp hg
    have hd := shape
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at hd
    have full := ArgumentExpansion.argument_of_type
      (Resolution.generic_const_ok (SourceRecord.generic_ok hd.1 hm) (eq_of_beq kind))
    exact referent_sources (ArgumentExpansion.Slice.of_type mem pos) full
  | actual role hw =>
    exact referent_sources (role.slice hw) (role.complete shape _ hw)
  | qualifier e he hw =>
    have hd := shape
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at hd
    obtain ⟨_, _, _, _, _, _, _, entries, _⟩ := hd
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2
    have inside := List.mem_append_left e.targs hw
    exact referent_sources (ArgumentExpansion.entry_slice he inside)
      (List.all_eq_true.mp ok _ inside)
  | @keyword pt kw s src known =>
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact .inl ⟨_, src, by simp [SourceRecord.arguments, known]⟩
  | @identity pt q s src =>
    obtain ⟨pre, tail, raw⟩ := src.raw
    have path : q ∈ sc.d.paths :=
      Selection.written_raw raw (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
    intro v hv
    rw [referentItems] at hv
    split at hv
    · split at hv
      · rename_i items take
        simp [takeItems] at take
        subst take
        cases hv
      · obtain rfl := List.mem_singleton.mp hv
        exact .inr (.inr ⟨q, rfl, path⟩)
    · obtain rfl := List.mem_singleton.mp hv
      exact .inr (.inr ⟨q, rfl, path⟩)

theorem written_sources {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    (shape : SourceRecord.shape sc.d = true) (written : WrittenItem sc pt s w) :
    ∀ v ∈ referentItems sc pt s w, ItemSource sc pt v := by
  rcases written with mem | ⟨rfl, e, he, rfl, rfl⟩
  · exact row_sources shape mem
  · intro v hv
    have same : referentItems sc none e.site (entryItem e) = [entryItem e] := by
      rw [ArgumentExpansion.Prefix.entry_item shape he]
      rfl
    rw [same] at hv
    obtain rfl := List.mem_singleton.mp hv
    exact .inr (.inl ⟨rfl, e, he, rfl⟩)

/-! ## Members renamed into the receiver -/

theorem substList_kinds {xs : List Argument} :
    ∀ {zs zs' : List Argument}, substituteList xs zs = some zs' →
      zs'.map Argument.kind = zs.map Argument.kind
  | [], zs', h => by cases h; rfl
  | w :: ws, zs', h => by
    cases hw : substitute xs w with
    | none => simp [substituteList, hw] at h
    | some b =>
      cases hws : substituteList xs ws with
      | none => simp [substituteList, hw, hws] at h
      | some rest =>
        simp [substituteList, hw, hws] at h
        subst h
        simp only [List.map_cons, (argumentSubstitution xs w b hw).1, substList_kinds hws]

mutual
theorem subst_function {xs : List Argument}
    (free : ∀ x ∈ xs, ∀ r ys, ¬ Subterm x (.function r ys)) :
    ∀ (b a : Argument), substitute xs b = some a → ∀ r ys, Subterm a (.function r ys) →
      ∃ ys', Subterm b (.function r ys') ∧ ys'.map Argument.kind = ys.map Argument.kind
  | .typeParam j, a, h, r, ys, sub => by
    have get : (xs.filter fun x => x.kind == .ty)[j]? = some a := h
    exact (free a (List.mem_filter.mp (List.mem_of_getElem? get)).1 r ys sub).elim
  | .fnParam j, a, h, r, ys, sub => by
    have get : (xs.filter fun x => x.kind == .fn)[j]? = some a := h
    exact (free a (List.mem_filter.mp (List.mem_of_getElem? get)).1 r ys sub).elim
  | .constant c, a, h, r, ys, sub => by
    cases h
    obtain ⟨_, e⟩ := const_shape sub _ rfl
    cases e
  | .nominal d zs, a, h, r, ys, sub => by
    obtain ⟨zs', hz, rfl⟩ := Option.map_eq_some_iff.mp h
    cases sub with
    | nominal _ _ y _ hy inner =>
      obtain ⟨ys', w, hw, sw, kinds⟩ := substList_function free zs zs' hz y hy r ys inner
      exact ⟨ys', .nominal _ _ _ _ hw sw, kinds⟩
  | .function f zs, a, h, r, ys, sub => by
    obtain ⟨zs', hz, rfl⟩ := Option.map_eq_some_iff.mp h
    cases sub with
    | self => exact ⟨zs, .self _, (substList_kinds hz).symm⟩
    | function _ _ y _ hy inner =>
      obtain ⟨ys', w, hw, sw, kinds⟩ := substList_function free zs zs' hz y hy r ys inner
      exact ⟨ys', .function _ _ _ _ hw sw, kinds⟩
  | .int .., a, h, r, ys, sub => by cases h; cases sub
  | .float _, a, h, r, ys, sub => by cases h; cases sub
  | .unit, a, h, r, ys, sub => by cases h; cases sub

theorem substList_function {xs : List Argument}
    (free : ∀ x ∈ xs, ∀ r ys, ¬ Subterm x (.function r ys)) :
    ∀ (zs zs' : List Argument), substituteList xs zs = some zs' → ∀ y ∈ zs', ∀ r ys,
      Subterm y (.function r ys) →
        ∃ ys', ∃ w ∈ zs, Subterm w (.function r ys') ∧ ys'.map Argument.kind = ys.map Argument.kind
  | [], zs', h, y, hy, _, _, _ => by
    cases h
    cases hy
  | w :: ws, zs', h, y, hy, r, ys, sub => by
    cases hw : substitute xs w with
    | none => simp [substituteList, hw] at h
    | some b =>
      cases hws : substituteList xs ws with
      | none => simp [substituteList, hw, hws] at h
      | some rest =>
        simp [substituteList, hw, hws] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy
        · obtain ⟨ys', sw, kinds⟩ := subst_function free w y hw r ys sub
          exact ⟨ys', w, List.mem_cons_self, sw, kinds⟩
        · obtain ⟨ys', u, hu, su, kinds⟩ := substList_function free ws rest hws y hy r ys sub
          exact ⟨ys', u, List.mem_cons_of_mem _ hu, su, kinds⟩
end

/-! ## The statements -/

theorem useFunctions_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p) :
    UseFunctions sc := by
  intro records s a used r ys ks sub hk
  have shape := record_shape v records
  rcases used with member | ⟨pt, w, written, xs, ex, hx⟩ | ⟨id, xs, hc, rfl⟩
  · obtain ⟨_, gi, g, hg, r', isc, group, mem, hmem, w, b, hw, item, hs⟩ := member
    have gen : g ∈ sc.d.header.generics := List.mem_of_getElem? hg
    obtain ⟨vi, _⟩ := v.member gen group
    obtain ⟨xs, ex, hb⟩ := item
    obtain ⟨m, f, d, rfl⟩ := group_of group
    have shapeI := record_shape vi records
    have row : (none, w, mem.site) ∈ expansionItems d := by
      simp only [expansionItems, nonInitializerItems, List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_flatMap.mpr
        ⟨mem, hmem, List.mem_map.mpr ⟨w, hw, rfl⟩⟩))))
    have ok := fnOk_same rfl rfl rfl
      (expansion_functions ex vi pass records (written_sources shapeI (.inl row)))
    obtain ⟨ys', sb, kinds⟩ := subst_function forwards_free b a hs r ys sub
    rw [← kinds]
    exact ok b hb r ys' ks sb hk
  · exact expansion_functions ex v pass records (written_sources shape written) a hx r ys ks sub hk
  · obtain ⟨pt, c, which, site, _, ex⟩ := hc
    subst site
    have role : Actuals sc.d pt c.site c.bare := by
      rcases which with ⟨i, rfl, hc⟩ | ⟨rfl, hc⟩
      · exact Actuals.call i c hc (.inl rfl)
      · exact Actuals.initializer c hc
    cases sub with
    | nominal _ _ z _ hz inner =>
      exact expansion_functions ex v pass records
        (fun w hw => .inl ⟨_, role.slice hw, role.complete shape w hw⟩) z hz r ys ks inner hk

theorem callFunctions_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p) :
    CallFunctions sc := by
  intro records s f ys call y hy r xs ks sub hk
  have shape := record_shape v records
  obtain ⟨i, c, hc, _, target⟩ := call
  have role : Actuals sc.d (some i) c.site c.targs := Actuals.call i c hc (.inr rfl)
  have sources : ∀ w ∈ c.targs, ItemSource sc (some i) w :=
    fun w hw => .inl ⟨_, role.slice hw, role.complete shape w hw⟩
  simp only [TargetOf] at target
  split at target
  · obtain ⟨_, _, h⟩ := target
    cases h
  · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := target
    cases h
  · obtain ⟨args, ex, h⟩ := target
    cases h
    exact expansion_functions ex v pass records sources y hy r xs ks sub hk
  · obtain ⟨_, args, ex, h⟩ := target
    cases h
    exact expansion_functions ex v pass records sources y hy r xs ks sub hk
  · exact target.elim

/-! ## A binding's own application -/

theorem split_items {sc : NameScope} {pt : Point} {s : Site} {it : TyW} {items : List TyW}
    {xs : List Argument} (e : Expands sc pt s (it :: items) xs) :
    ∃ ys zs, Expands sc pt s [it] ys ∧ Expands sc pt s items zs ∧ xs = ys ++ zs := by
  cases items with
  | nil => exact ⟨xs, [], e, .nil _ _ _, (List.append_nil _).symm⟩
  | cons x rest =>
    cases e with
    | append =>
      rename_i first more
      exact ⟨_, _, first, more, rfl⟩

theorem items_split {sc : NameScope} {pt : Point} {s : Site} :
    ∀ {ws : List TyW} {xs : List Argument}, Expands sc pt s ws xs →
      ∀ x ∈ xs, ∃ w ∈ ws, ∃ ys, Expands sc pt s [w] ys ∧ x ∈ ys
  | [], xs, h => by
    cases h
    intro x hx
    cases hx
  | it :: items, xs, h => by
    obtain ⟨ys, zs, first, more, rfl⟩ := split_items h
    intro x hx
    rcases List.mem_append.mp hx with hy | hz
    · exact ⟨it, List.mem_cons_self, ys, first, hy⟩
    · obtain ⟨w, hw, rest⟩ := items_split more x hz
      exact ⟨w, List.mem_cons_of_mem _ hw, rest⟩

/-- A complete item that expands is its own referent: a contiguous run
cannot be complete, and a paged run cannot expand as a whole. -/
theorem referent_self {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {ys : List Argument}
    (ex : Expands sc pt s [w] ys) (full : SourceRecord.arguments 1 w = true) :
    referentItems sc pt s w = [w] := by
  cases w with
  | nil => simp [SourceRecord.arguments] at full
  | cons tok rest =>
    cases tok with
    | run => simp [SourceRecord.arguments] at full
    | name q k =>
      have absent {dom cls}
          (hit : lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls)) :
          False := by
        obtain ⟨t, ok, other⟩ := ex.name_type (PartTypes.ordinary_target hit)
        obtain ⟨f, args, eq, rfl⟩ := shapeTy_name ok
        rw [hit] at eq
        cases eq
        exact other true _ rfl
      rw [referentItems]
      split
      · exact (absent (by assumption)).elim
      · rfl
    | _ => rfl

theorem bindingItems_of {sc : NameScope} (v : InRecord sc) (nominals : UseNominals sc)
    (functions : UseFunctions sc) : BindingItemsOk sc := by
  intro interfaces records q items binds dst xs read x hx
  have shape := record_shape v records
  have role : Actuals sc.d none sc.d.site items := Actuals.binding (.inl ⟨rfl, q, binds⟩)
  obtain ⟨w, hw, ys, ex, hy⟩ := items_split read.2 x hx
  have here := expansion_at ex sc.d.site
  have item : ItemAt sc none sc.d.site w x :=
    ⟨ys, by rw [referent_self here (role.complete shape w hw)]; exact here, hy⟩
  have written : WrittenItem sc none sc.d.site w := .inl (role.written hw)
  exact argOk_of nominals functions interfaces records (.inr (.inl ⟨none, w, written, item⟩))

end Kernel.L3
