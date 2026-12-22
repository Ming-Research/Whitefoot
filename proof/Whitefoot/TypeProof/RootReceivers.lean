import Whitefoot.TypeProof.ApplicationItems
import Whitefoot.TypeProof.ConstPositions
import Whitefoot.TypeProof.RootArguments

/-! # The receiving type of a reachable const parameter

The use that supplied a const slot may have supplied the function itself
to an intervening call. Retain the application in its writer's scope
through expansion and substitution, including nested functions and
binding entries. This lets us use the receiver check at that occurrence.
-/

namespace Kernel.L3.RootValues.Receivers

open Modules (TyW WTok Site DeclRef CallW DeclView)

variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {r : DeclRef}
  {ws : List TyW} {xs ys : List Argument} {e : SuccessfulEntry}

/-! ## Recovering a complete call prefix from the written items -/

private theorem takeZero {fuel : Nat} {ts : TyW} : takeItems fuel 0 ts = some ([], ts) := by
  cases fuel <;> rfl

private theorem takePrefix {ts : TyW} {n m fuel : Nat}
    (ok : SourceRecord.arguments (m + n) ts = true) (bound : ts.length ≤ fuel) :
    ∃ items tail, takeItems fuel n ts = some (items, tail) ∧
      SourceRecord.arguments m tail = true := by
  induction fuel generalizing ts n m with
  | zero =>
    have empty : ts = [] := by simpa using bound
    subst ts
    cases n with
    | zero => exact ⟨[], [], rfl, ok⟩
    | succ =>
      rw [← Nat.add_assoc] at ok
      simp [SourceRecord.arguments] at ok
  | succ fuel ih =>
    cases n with
    | zero => exact ⟨[], ts, rfl, ok⟩
    | succ n =>
      rw [← Nat.add_assoc] at ok
      cases ts with
      | nil => simp [SourceRecord.arguments] at ok
      | cons tok ts =>
        have le := Nat.le_of_succ_le_succ bound
        -- A token with `k` argument items takes them first, then the `n` items after it.
        have next {k : Nat} (more : SourceRecord.arguments (m + n + k) ts = true)
            (step : ∀ {args rest others tail}, takeItems fuel k ts = some (args, rest) →
              takeItems fuel n rest = some (others, tail) →
              takeItems (fuel + 1) (n + 1) (tok :: ts) = some ((tok :: args.flatten) :: others, tail)) :
            ∃ items tail, takeItems (fuel + 1) (n + 1) (tok :: ts) = some (items, tail) ∧
              SourceRecord.arguments m tail = true := by
          obtain ⟨args, rest, first, valid⟩ := ih more le
          have sub : rest.length ≤ ts.length := by
            rw [← Selection.partition_items first, List.length_append]
            omega
          obtain ⟨others, tail, second, good⟩ := ih valid (Nat.le_trans sub le)
          exact ⟨_, tail, step first second, good⟩
        cases tok with
        | prim kw =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at ok
          refine next (k := 0) ok.2 fun first second => ?_
          rw [takeZero] at first
          cases first
          simp only [takeItems, takeZero, second]
        | name q k =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at ok
          exact next ok.2 fun first second => by simp only [takeItems, first, second]
        | fnArg q k a =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at ok
          exact next ok.2 fun first second => by simp only [takeItems, first, second]
        | const c =>
          simp only [SourceRecord.arguments, Bool.and_eq_true] at ok
          refine next (k := 0) ok.2 fun first second => ?_
          rw [takeZero] at first
          cases first
          simp only [takeItems, takeZero, second]
        | run => simp [SourceRecord.arguments] at ok

private theorem takeAll (ok : SourceRecord.items ws = true) :
    takeItems (ws.flatten.length + 1) ws.length ws.flatten = some (ws, []) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold SourceRecord.items at ok
    have one := List.all_eq_true.mp ok w List.mem_cons_self
    have rest : SourceRecord.items ws = true := List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp ok x (List.mem_cons_of_mem _ hx)
    obtain ⟨args, tail, take, empty⟩ :=
      takePrefix (n := 1) (m := 0) one (Nat.le_refl w.length)
    have nil : tail = [] := by simpa [SourceRecord.arguments] using empty
    subst tail
    have single : args = [w] := by
      have count := taken_count take
      have flat := Selection.partition_items take
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp count
      simpa using flat
    subst args
    have first := BindingProjection.take_more take ws.flatten
      (more := (w ++ ws.flatten).length + 1) (by simp <;> omega)
    have last := BindingProjection.take_more (ih rest) []
      (more := (w ++ ws.flatten).length) (by simp)
    simp only [List.nil_append] at first
    simp only [List.append_nil] at last
    cases w with
    | nil => cases take
    | cons t ts =>
      simp only [List.cons_append, List.length_cons, takeItems] at first last
      split at first <;> try contradiction
      rename_i subs rem get
      cases first
      simp only [List.flatten_cons, List.length_cons, List.cons_append, takeItems, get, last]

/-- A nested argument can start anywhere in a root. A bound member
also expands a synthetic bare name which has no function head. -/
private def Slices (d : DeclView) (pt : Point) (ws : List TyW) : Prop :=
  ∀ w ∈ ws, (∃ q, w = [.name q 0]) ∨
    ∃ pre post site, (pt, pre ++ w ++ post, site) ∈ d.constRoots

private theorem slices {d : DeclView} {pre post : TyW}
    (mem : (pt, pre ++ ws.flatten ++ post, s) ∈ d.constRoots) : Slices d pt ws := by
  intro w hw
  obtain ⟨before, after, eq⟩ := List.append_of_mem hw
  refine .inr ⟨pre ++ before.flatten, after.flatten ++ post, s, ?_⟩
  simpa only [eq, List.flatten_append, List.flatten_cons, List.append_assoc] using mem

private theorem nested {d : DeclView} {tok : WTok} {ts : TyW} {fuel n : Nat}
    (whereAt : Slices d pt [tok :: ts])
    (get : takeItems fuel n ts = some (ws, [])) : Slices d pt ws := by
  have flat := Selection.partition_items get
  rw [List.append_nil] at flat
  rcases whereAt _ List.mem_cons_self with ⟨q, eq⟩ | ⟨pre, post, site, mem⟩
  · cases eq
    cases ws with
    | nil => exact fun _ h => nomatch h
    | cons => cases n <;> cases fuel <;> cases get
  · apply slices (pre := pre ++ [tok]) (post := post) (s := site)
    simpa only [List.append_assoc, List.singleton_append, flat] using mem

/-! ## A slot at the original writer -/

structure Writer (e : SuccessfulEntry) (sc : NameScope) : Prop where
  selected : ∃ u, Selection.InUnit u sc
  source : sc = NameScope.of e.pr e.l3 e.p sc.m sc.f sc.d

private theorem Writer.record (h : Writer e sc) :
    sc.m ∈ e.p.unitModules ∧ (sc.f, sc.d) ∈ moduleDecls e.p sc.m := by
  obtain ⟨u, v⟩ := h.selected
  have p : sc.p = e.p := congrArg NameScope.p h.source
  rw [← p]
  exact ⟨by simp only [Modules.Program.unitModules, v.formed]; exact v.home,
    List.mem_flatMap.mpr ⟨sc.f, v.file, List.mem_map.mpr ⟨sc.d, v.decl, rfl⟩⟩⟩

private theorem Writer.shape (h : Writer e sc) : SourceRecord.shape sc.d = true := by
  obtain ⟨_, _, pass⟩ := e.modules
  obtain ⟨_, v⟩ := h.selected
  have p : sc.p = e.p := congrArg NameScope.p h.source
  exact pass.source.shape sc.f sc.d (by rw [← p]; exact v.decl)

/-- Each supplied const has an integer receiver at the same position of
the header its writer reads, the one lookup selects. A function with no
const positions needs no slot. -/
def Supplied (e : SuccessfulEntry) (r : DeclRef) (ks : List Kind) : Prop :=
  ∀ m n, r = .decl m n → ∀ j : Nat, ks[j]? = some .const →
    ∃ sc q pt s d cls dst name ty, Writer e sc ∧
      lookup sc (fnArgUse q pt s) = .ok (.target (.decl r d) cls) ∧ scopeOf sc r d = some dst ∧
      (expandParams dst d.header.generics)[j]? = some (XParam.c name ty) ∧ ty.intRange?.isSome = true

private theorem supplied (applications : ConstApplications e.pr e.l3 e.p) {root head : Nat}
    (src : Writer e sc) (app : ConstApplication sc root head pt s .callable q ws)
    (target : fnTarget sc q pt s = some r) (ex : Expands sc pt s ws xs) :
    Supplied e r (xs.map Argument.kind) := by
  intro m0 n0 named j k
  rw [List.getElem?_map] at k
  obtain ⟨x, hx, kind⟩ := Option.map_eq_some_iff.mp k
  cases x <;> cases kind
  rename_i c
  obtain ⟨sel, u, pass⟩ := e.modules
  obtain ⟨hm, hd⟩ := src.record
  have cover := constArgumentSources e.pr e.l3 e.p sc.m hm _ _ hd
  dsimp only at cover
  rw [(moduleReportSources _ _ sel _ u pass sc.m hm).2.staged, ← src.source] at cover
  have fmt := pass.source.shape
  have same : sc.p = e.p := congrArg NameScope.p src.source
  have locals : sc.locals = localsOf sc.d := congrArg NameScope.locals src.source
  have inputs := app.inputs (by rw [same]; exact fmt) locals src.shape cover.1 ex
  have atApp := cover.2.2.2.2.2 _ _ _ _ _ _ _ app
  obtain ⟨a, ha, hr, hh, pos, elaborated⟩ := (atApp.2.2 inputs xs ex).2.1 j c hx
  have given := applications sc.m hm sc.f sc.d hd
  rw [← src.source] at given
  obtain ⟨agrees, _, _, receives⟩ :=
    given a c elaborated (.inl ha) pt s .callable q ws (by rw [hr, hh]; exact app)
  obtain ⟨ty, rc⟩ := receives ha
  have recv := (atApp.2.1 agrees a ha hr hh ty).mpr rc
  have integer := (e.inputs.receivers hm hd).1
  rw [← src.source] at integer
  unfold integerReceivers at integer
  have test := List.all_eq_true.mp integer a ha
  rw [recv] at test
  have int : ty.intRange?.isSome = true := test
  obtain ⟨found, cls, resolved, looked⟩ := agrees
  have callable : ¬((Modules.Domain.callable == Modules.Domain.typeName) = true) := by decide
  simp only [ite_eq_right callable] at looked
  unfold ReceivesConst at rc
  rw [resolved, pos] at rc
  cases found with
  | decl r' d =>
    have selected : fnTarget sc q pt s = some r' := by simp [fnTarget, looked]
    rw [selected] at target
    cases target
    obtain ⟨dst, name, scope, entry⟩ := rc
    exact ⟨sc, q, pt, s, d, cls, dst, name, ty, src, looked, scope, entry, int⟩
  | prelude n _ =>
    have selected : fnTarget sc q pt s = some (.prel n) := by simp [fnTarget, looked]
    rw [selected] at target
    cases target
    cases named
  | module _ => simp at rc
  | variant _ _ _ => simp at rc

/-! ## Functions nested in an expanded list -/

private def Traced (e : SuccessfulEntry) (x : Argument) : Prop :=
  ∀ r ys, Subterm x (.function r ys) → Supplied e r (ys.map Argument.kind)

private def AllTraced (e : SuccessfulEntry) (xs : List Argument) : Prop :=
  ∀ x ∈ xs, Traced e x

private theorem AllTraced.single {x : Argument} (h : Traced e x) : AllTraced e [x] := by
  intro y mem
  rw [List.mem_singleton.mp mem]
  exact h

private theorem AllTraced.append (h : AllTraced e xs) (k : AllTraced e ys) : AllTraced e (xs ++ ys) :=
  fun x mem => (List.mem_append.mp mem).elim (h x) (k x)

private theorem tracedFunction (head : Supplied e r (xs.map Argument.kind))
    (args : AllTraced e xs) : Traced e (.function r xs) := by
  intro f ys part
  cases part with
  | self => exact head
  | function _ _ x _ hx sub => exact args x hx f ys sub

private theorem forwarded (e : SuccessfulEntry) (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    AllTraced e (forwards sc gi g) := by
  intro x hx f ys part
  rcases List.mem_append.mp hx with bind | member
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp bind
    split at eq <;> cases eq <;> first | exact (constant_no_function part).elim | cases part
  · obtain ⟨⟨_, _⟩, _, eq⟩ := List.mem_filterMap.mp member
    dsimp only at eq
    split at eq <;> cases eq
    cases part

private theorem expansion (applications : ConstApplications e.pr e.l3 e.p) (ex : Expands sc pt s ws xs) :
    Writer e sc → Selection.Written sc.d ws.flatten → Slices sc.d pt ws → AllTraced e xs := by
  induction ex with
  | nil => exact fun _ _ _ _ h => nomatch h
  | append sc pt s w ws xs ys _ _ first rest =>
    intro src paths pos
    rw [List.flatten_cons] at paths
    have one : Selection.Written sc.d w := fun t ht => paths t (List.mem_append_left _ ht)
    refine AllTraced.append (first src one.single ?_)
      (rest src (fun t ht => paths t (List.mem_append_right _ ht))
        (fun x hx => pos _ (List.mem_cons_of_mem _ hx)))
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact pos _ List.mem_cons_self
  | const =>
    intro _ _ _
    exact AllTraced.single fun _ _ sub => (constant_no_function sub).elim
  | atom _ _ _ _ _ a _ _ ne part =>
    intro _ _ _
    apply AllTraced.single
    cases a <;> simp [typePart] at part
    all_goals first | exact (ne _ _ _ part.symm).elim | exact fun _ _ h => nomatch h
  | nominal sc pt s q n rest items d ts cs fas fs args _ ht _ _ ih =>
    intro src hw pos
    have written : Selection.Written sc.d (.name q n :: rest) := by simpa using hw
    have seen := ih src (written.nested ht) (nested pos ht)
    apply AllTraced.single
    intro f ys part
    cases part with
    | nominal _ _ x _ hx sub => exact seen x hx f ys sub
  | formal => exact fun _ _ _ => AllTraced.single fun _ _ h => nomatch h
  | function sc pt s q n rest items target r args ht hr _ take ex ih =>
    intro src hw pos
    have written : Selection.Written sc.d (.fnArg q n :: rest) := by simpa using hw
    apply AllTraced.single
    refine tracedFunction ?_ (ih src (written.nested take) (nested pos take))
    rcases pos _ List.mem_cons_self with ⟨_, bad⟩ | ⟨pre, post, site, mem⟩
    · cases bad
    obtain ⟨root, atRoot⟩ := List.mem_iff_getElem?.mp mem
    have app : ConstApplication sc root pre.length pt site .callable q items := by
      refine ⟨_, pre, rest ++ post, post, atRoot, rfl, ?_, .inl ⟨rfl, ?_⟩⟩
      · rw [taken_count take]
        exact BindingProjection.take_more take post (by simp <;> omega)
      · simp only [List.append_assoc, List.cons_append, taken_count take]
    have get := fnArgTarget_ordinary_ref ht hr
    unfold fnTarget at get
    rw [lookupByRoleOnly sc (fnArgUse q pt s) (fnArgUse q pt site) rfl rfl rfl rfl] at get
    exact supplied applications src app get (expansion_at ex site)
  | boundMember sc pt s q r b j dst args selected ht _ _ hp _ ih =>
    intro src hw _
    let path : Modules.Path := { q with comps := q.comps.dropLast }
    have short := (fnArgTarget_member_prefix ht).1
    have hq := hw (.fnArg q 0) (by simp) path (by simp [WTok.paths, Modules.Path.callablePaths, path, short])
    have written : Selection.Written sc.d [[.name path 0]].flatten := by
      intro tok mem name h
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at mem
      subst tok
      simp [WTok.paths, WTok.path?] at h
      simpa only [h] using hq
    have pos : Slices sc.d pt [[.name path 0]] := by
      intro w hw
      exact .inl ⟨path, List.mem_singleton.mp hw⟩
    exact AllTraced.single (ih src written pos selected (List.mem_of_getElem? hp))
  | binding sc pt s q r b dst target items iface args entries hg hb ht _ _ _ _ hes ia ie =>
    intro src paths _
    obtain ⟨u, v⟩ := src.selected
    have hq := paths (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
    have vb := v.scope (v.binding hq hg) hb
    have atBinding : Writer e dst := by
      refine ⟨⟨u, vb⟩, ?_⟩
      obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      have pr : sc.pr = e.pr := congrArg NameScope.pr src.source
      have l3 : sc.l3 = e.l3 := congrArg NameScope.l3 src.source
      have p : sc.p = e.p := congrArg NameScope.p src.source
      rw [pr, l3, p]
      rfl
    have hd : dst.d = b := by
      obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    refine AllTraced.append (ia atBinding (hd.symm ▸ Selection.written_binding ht) ?_)
      (ie atBinding (hd.symm ▸ Selection.written_entries b) ?_)
    · rw [hd]
      apply slices (pre := [.name target items.length]) (post := []) (s := b.site)
      rw [List.append_nil, Modules.DeclView.constRoots]
      iterate 3 apply List.mem_append_left
      rw [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix]
      iterate 4 apply List.mem_append_left
      rw [ht]
      exact List.mem_cons_self
    · rw [hd]
      intro w hw
      obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp hw
      -- The entries expanded, so no entry is the unreadable empty item.
      have intact : EntryIntact entry := by
        apply Classical.byContradiction
        intro broken
        have empty : entryItem entry = [] := by simp [entryItem, broken]
        rw [empty] at hw
        exact hes.noEmptyItem hw
      refine .inr ⟨[], [], entry.site, ?_⟩
      rw [entryItem, ite_eq_left intact, List.append_nil, List.nil_append, Modules.DeclView.constRoots]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨entry, mem, rfl⟩
  | group => exact fun _ _ _ => forwarded _ _ _ _

/-! ## From the caller to a reachable instance -/

private theorem directTarget {i : Nat} {c : CallW} {m f d}
    (get : (Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
      (some i) c).run {})).1 = some (.source m f d)) :
    fnTarget sc c.callee (some i) c.site = some (.decl m d.name) := by
  obtain ⟨use, path, point, lex, admits, ref, cls, lookupOk, src⟩ := Selection.calleeLookup get
  have found : lookup sc use = .ok (.target (.decl ref d) cls) := lookupOk
  have eq := lookupByRoleOnly sc use (fnArgUse c.callee (some i) c.site) path lex admits point
  unfold fnTarget
  rw [← eq, found]
  dsimp only
  cases ref with
  | prel => cases src
  | decl n name =>
    obtain ⟨_, chosen, pair⟩ := Option.map_eq_some_iff.mp src
    cases pair
    have hit := List.find?_some chosen
    obtain ⟨b, _, ok⟩ := List.any_eq_true.mp hit
    obtain ⟨same, equal⟩ := Bool.and_eq_true_iff.mp ok
    have eqd : b = d := of_decide_eq_true equal
    rw [← eqd, eq_of_beq same]

private theorem useCall (applications : ConstApplications e.pr e.l3 e.p) {i : Nat} {c : CallW}
    (src : Writer e sc)
    (hc : (i, c) ∈ sc.d.writtenCalls)
    (get : (∀ m n, r = .decl m n → fnTarget sc c.callee (some i) c.site = some r))
    (ex : Expands sc (some i) c.site c.targs xs) : Traced e (.function r xs) := by
  by_cases empty : c.targs = []
  · rw [empty] at ex
    cases ex
    exact tracedFunction (fun _ _ _ j k => by simp at k) (fun _ h => nomatch h)
  have args : SourceRecord.items c.targs = true := by
    have shape := src.shape
    unfold SourceRecord.shape at shape
    have calls := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp calls _ hc)).2
  have mem : appRoot (some i) c.site (fun n => WTok.fnArg c.callee n) c.targs ∈ sc.d.constRoots := by
    simp only [Modules.DeclView.constRoots, Modules.DeclView.applicationRoots, List.mem_append]
    refine .inl (.inl (.inr (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), hc, ?_⟩))))))
    apply List.mem_append_left
    simp [empty]
  obtain ⟨root, atRoot⟩ := List.mem_iff_getElem?.mp mem
  have app : ConstApplication sc root 0 (some i) c.site .callable c.callee c.targs :=
    ⟨_, [], c.targs.flatten, [], atRoot, rfl, takeAll args, .inl ⟨rfl, rfl⟩⟩
  refine tracedFunction (fun m n h => supplied applications src app (get m n h) ex m n h)
    (expansion applications ex src (Selection.written_call hc).2 ?_)
  apply slices (pre := [.fnArg c.callee c.targs.length]) (post := []) (s := c.site)
  rw [List.append_nil]
  exact mem

private theorem call (applications : ConstApplications e.pr e.l3 e.p) {a : Argument}
    (src : Writer e sc) (use : Call sc s a) : Traced e a := by
  obtain ⟨i, c, hc, _, ht⟩ := use
  simp only [TargetOf] at ht
  split at ht
  · obtain ⟨_, _, rfl⟩ := ht
    exact fun _ _ h => nomatch h
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ht
    exact fun _ _ h => nomatch h
  · rename_i m f d get
    obtain ⟨_, ex, rfl⟩ := ht
    exact useCall applications src hc (fun _ _ _ => directTarget get) ex
  · obtain ⟨_, _, ex, rfl⟩ := ht
    exact useCall applications src hc (fun _ _ h => nomatch h) ex
  · contradiction

private theorem kinds (law : ArgumentSubstitution) {zs : List Argument}
    (sub : substituteList xs ys = some zs) : zs.map Argument.kind = ys.map Argument.kind := by
  induction ys generalizing zs with
  | nil =>
    rw [substituteList] at sub
    cases sub
    rfl
  | cons y ys ih =>
    obtain ⟨b, bs, head, tail, rfl⟩ := subst_cons sub
    rw [List.map_cons, List.map_cons, (law _ _ _ head).1, ih tail]

private theorem step (law : ArgumentSubstitution) (checks : RootChecks e)
    (applications : ConstApplications e.pr e.l3 e.p) {i j : Instance}
    (reach : e.reaches i) (seen : Traced e (.function i.fn i.args))
    (edge : Calls e.pr e.l3 e.p i j) : Traced e (.function j.fn j.args) := by
  obtain ⟨_, sc, a, body, written, sub⟩ := edge
  have src : Writer e sc := by
    obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := (RootArguments.definition_facts e checks i sc reach body).1
    obtain ⟨_, _, pass⟩ := e.modules
    obtain ⟨u, bound⟩ := typedUnitOk pass.raw.bound
    simp only [Modules.Program.unitModules, bound] at hm
    obtain ⟨g, hg, row⟩ := List.mem_flatMap.mp hd
    obtain ⟨_, hd, eq⟩ := List.mem_map.mp row
    cases eq
    exact ⟨⟨u, bound, hm, hg, hd⟩, rfl⟩
  intro f ys part
  rcases function_origin sub part with ⟨xs, hs, hs'⟩ | ⟨x, hx, old⟩
  · rw [kinds law hs']
    exact call applications src written _ _ hs
  · exact seen _ _ (.function _ _ x _ hx old)

/-- At the entry there are no const arguments. At every other instance
use the original supply of its function, regardless of forwarding. -/
theorem reachable (law : ArgumentSubstitution) (checks : RootChecks e)
    (applications : ConstApplications e.pr e.l3 e.p) {i : Instance}
    (reach : e.reaches i) : Supplied e i.fn (i.args.map Argument.kind) := by
  have walk : ∀ i j, Walk (Calls e.pr e.l3 e.p) i j → e.reaches i →
      Traced e (.function i.fn i.args) → Traced e (.function j.fn j.args) := by
    intro i j path
    induction path with
    | refl => exact fun _ h => h
    | next i j _ edge _ ih =>
      intro seen h
      exact ih (GeneratedProof.joinWalk seen (.next i j j edge (.refl j)))
        (step law checks applications seen h edge)
  have initial : Traced e (.function e.r []) :=
    tracedFunction (fun _ _ _ j k => by simp at k) (fun _ h => nomatch h)
  exact walk _ _ reach (.refl _) initial _ _ (.self _)

end Kernel.L3.RootValues.Receivers
