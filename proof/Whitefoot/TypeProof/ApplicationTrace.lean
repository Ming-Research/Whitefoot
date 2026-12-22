import Whitefoot.TypeProof.ApplicationOrigins
import Whitefoot.TypeProof.ApplicationPositions

/-! # Following an expanded argument back to a nominal token

Induct on the finite expansion. The result for a binding also supports
selection of one member by ordinal, since a qualified member has no
written children at the point of use.
-/

namespace Kernel.L3.ApplicationReports

open Modules (Site TyW WTok BindEntry DeclView DeclRef)

variable {sc src : NameScope} {pt : Point} {site : Site} {w : TyW} {ws : List TyW}
  {xs : List Argument} {a : Argument} {id : DeclId} {path : List Nat}

/-- Two scopes of one program under the same parameters. -/
abbrev SameProgram (a b : NameScope) : Prop :=
  a.pr = b.pr ∧ a.l3 = b.l3 ∧ a.p = b.p

theorem SameProgram.trans {a b c : NameScope} (h : SameProgram a b) (k : SameProgram b c) :
    SameProgram a c :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem SameProgram.scope {x y : NameScope} {r : Modules.DeclRef} {b : DeclView}
    (h : scopeOf x r b = some y) : SameProgram y x := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl⟩

theorem SameProgram.group {x y : NameScope} {r : Modules.DeclRef} {g : Modules.Generic}
    (h : groupScope x g = some (r, y)) : SameProgram y x := by
  unfold groupScope at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨dst, scope, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact SameProgram.scope scope

/-- The supplying token also lies in a declaration of the unit, of the
same program as the position the trace started from. -/
def Origin (o : ArgumentPosition) (s : Site) (items : List TyW) (j : Nat)
    (path : List Nat) (id : DeclId) (args : List Argument) : Prop :=
  ∃ out q children, SuppliesNominal out o s items j path ∧
    NominalToken out q children id args ∧ nominalHeader out.sc = nominalHeader o.sc ∧
    InRecord out.sc ∧ SameProgram out.sc o.sc

-- The surrounding list and the starting token are supplied by the
-- caller. This lets the same proof work after any number of siblings.
private def FromItem (sc : NameScope) (pt : Point) (w : TyW) (k : Nat) (a : Argument) : Prop :=
  ∀ {s start ws j tok}, Picks sc pt s start ws j tok w k →
    ∀ {parent root}, Located ⟨sc, pt, parent, root, start⟩ ws.flatten →
    ∀ {path id args}, ChildPath a path (.nominal id args) →
      Origin ⟨sc, pt, parent, root, start⟩ s ws j path id args

private def FromMember (sc : NameScope) (pt : Point) (w : TyW) (xs : List Argument) : Prop :=
  ∀ {q r b src i a}, w = [WTok.name q 0] →
    groupTarget sc pt default q = some (.binding r b) → scopeOf sc r b = some src →
    bindingMemberArg b i xs = some a →
      ∃ e, b.entries[i]? = some e ∧ Expands src none e.site [entryItem e] [a] ∧
        FromItem src none (entryItem e) 0 a

private structure ItemSources (sc : NameScope) (pt : Point) (w : TyW) (xs : List Argument) : Prop where
  item : ∀ {i a}, xs[i]? = some a → FromItem sc pt w i a
  member : FromMember sc pt w xs

private inductive Sources (sc : NameScope) (pt : Point) : List TyW → List Argument → Prop where
  | nil : Sources sc pt [] []
  | cons {w ws ys zs} : Expands sc pt default [w] ys → ItemSources sc pt w ys → Sources sc pt ws zs →
      Sources sc pt (w :: ws) (ys ++ zs)

private theorem single (read : Expands sc pt site [w] xs) (h : ItemSources sc pt w xs) :
    Sources sc pt [w] xs := by
  simpa only [List.append_nil] using Sources.cons (expansion_at read default) h .nil

private theorem Sources.one (h : Sources sc pt [w] xs) : ItemSources sc pt w xs := by
  cases h with
  | cons _ head tail =>
    cases tail
    simpa only [List.append_nil] using head

private theorem Sources.pick (h : Sources sc pt ws xs) {i : Nat} (hit : xs[i]? = some a)
    (s : Site) (start : Nat) :
    ∃ tok w k, Picks sc pt s start ws i tok w k ∧ FromItem sc pt w k a := by
  induction h generalizing start i with
  | nil => simp at hit
  | @cons w ws ys zs read head _ ih =>
    by_cases lt : i < ys.length
    · rw [List.getElem?_append_left lt] at hit
      exact ⟨_, _, _, .first _ _ _ _ _ (expansion_at read s) lt, head.item hit⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      obtain ⟨tok, it, k, later, trace⟩ := ih hit (start + w.length)
      refine ⟨tok, it, k, ?_, trace⟩
      have p := Picks.later _ _ _ _ _ _ _ _ (expansion_at read s) later
      rwa [show ys.length + (i - ys.length) = i by omega] at p

private theorem Sources.trace {o : ArgumentPosition} {i : Nat} {args : List Argument}
    (h : Sources o.sc o.pt ws xs) (placed : Located o ws.flatten)
    (hit : xs[i]? = some a) (sub : ChildPath a path (.nominal id args)) (s : Site) :
    Origin o s ws i path id args := by
  obtain ⟨_, _, _, p, trace⟩ := h.pick hit s o.tok
  exact trace p (parent := o.parent) (root := o.root) placed sub

-- A required entry contributes exactly one argument. Move to the
-- corresponding entry of the source list, keeping its own site.
private theorem Sources.entry {es : List BindEntry} {i : Nat}
    (h : Sources sc none (es.map entryItem) xs) (hit : xs[i]? = some a) :
    ∃ e, es[i]? = some e ∧ Expands sc none e.site [entryItem e] [a] ∧
      FromItem sc none (entryItem e) 0 a := by
  induction es generalizing xs i with
  | nil => cases h; simp at hit
  | cons e es ih =>
    rw [List.map_cons] at h
    cases h with
    | @cons _ _ ys zs read head tail =>
      have width : ys.length = 1 := (entryCorrespondence (es := [e]) read).1
      obtain ⟨value, rfl⟩ := List.length_eq_one_iff.mp width
      cases i with
      | zero =>
        change some value = some a at hit
        cases hit
        exact ⟨e, rfl, expansion_at read e.site, head.item rfl⟩
      | succ i => exact ih tail hit

private theorem childOrigin {tok j i : Nat} {s : Site}
    {head : WTok} {rest : TyW} {items : List TyW} {args : List Argument}
    (o : ArgumentPosition)
    (pick : Picks o.sc o.pt s o.tok ws j tok (head :: rest) 0)
    (placed : Located o ws.flatten)
    (take : takeItems (rest.length + 1) items.length rest = some (items, []))
    (role : (∃ q, head = .name q items.length ∧ groupTarget o.sc o.pt o.parent q = none) ∨
      ∃ q k a, items.length = a + k ∧ head = .fnArg q k a)
    (children : Sources o.sc o.pt items xs)
    (hit : xs[i]? = some a) (sub : ChildPath a path (.nominal id args)) :
    Origin o s ws j (i :: path) id args := by
  have inner := (placed.pick pick).children take
  obtain ⟨out, q, cs, supply, token, same, record, kin⟩ :=
    children.trace (o := o.atToken (tok + 1)) inner hit sub s
  exact ⟨out, q, cs, .child _ _ _ _ _ _ _ _ _ _ pick take role supply, token, same, record, kin⟩

private theorem finalToken {o : ArgumentPosition} {q n rest items}
    (placed : Located o (WTok.name q n :: rest))
    (plain : groupTarget o.sc o.pt o.parent q = none)
    (take : takeItems (List.length rest + 1) n rest = some (items, []))
    (read : Expands o.sc o.pt site [WTok.name q n :: rest] [.nominal id xs]) :
    NominalToken o q items id xs := by
  obtain ⟨pre, tail, len, get⟩ := placed.slice
  have eq := Selection.partition_items take
  rw [List.append_nil] at eq
  have count := taken_count take
  refine ⟨pre, rest ++ tail, tail, ?_, len, placed.nominalRole, plain, ?_, ?_⟩
  · simpa only [count, List.append_assoc, List.cons_append] using get
  · rw [count, ← eq]
    exact (retake take).2 tail _ (by simp only [List.length_append]; omega)
  · rw [eq, count]
    exact expansion_at read o.site

private theorem nonBinding (plain : ∀ q, w = [WTok.name q 0] →
    ∀ r b, groupTarget sc pt site q ≠ some (.binding r b)) : FromMember sc pt w xs := by
  intro q r b _ _ _ eq target
  exact False.elim (plain q eq r b ((group_site ..).trans target))

private theorem singleton (read : Expands sc pt site [w] [a]) (trace : FromItem sc pt w 0 a)
    (plain : ∀ q, w = [WTok.name q 0] → ∀ r b, groupTarget sc pt site q ≠ some (.binding r b)) :
    Sources sc pt [w] [a] := by
  refine single read ⟨?_, nonBinding plain⟩
  rintro (_ | i) x hit
  · cases hit
    exact trace
  · simp at hit

private theorem entryTrace {b : DeclView} {i : Nat} {e : BindEntry} {args : List Argument}
    (record : InRecord src) (hd : src.d = b) (hit : b.entries[i]? = some e)
    (read : Expands src none e.site [entryItem e] [a]) (trace : FromItem src none (entryItem e) 0 a)
    (sub : ChildPath a path (.nominal id args)) :
    Origin ⟨src, none, e.site, entryRoot b i, 0⟩ e.site [entryItem e] 0 path id args := by
  have atEntry := entryLocated record hd hit read.entryIntact
  have placed : Located ⟨src, none, e.site, entryRoot b i, 0⟩ [entryItem e].flatten := by
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using atEntry
  exact trace (.first _ _ _ _ _ read (by simp)) placed sub

private theorem bindingSources {q r b target items dst args entries}
    (group : groupTarget sc pt site q = some (.binding r b))
    (scope : scopeOf sc r b = some src) (head : b.bindsTo = some (target, items))
    (iface : BindingTarget src target dst)
    (params : Expands src none (b.sitesAt 0 0 b.site).argument items args)
    (suffix : Expands src none b.site (b.entries.map entryItem) entries)
    (paramSources : Sources src none items args)
    (entrySources : Sources src none (b.entries.map entryItem) entries) :
    ItemSources sc pt [.name q 0] (args ++ entries) := by
  constructor
  · intro k a hit s start ws j tok pick parent root placed path id xs sub
    have chosen := placed.pick pick
    have hq := chosen.written (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
    obtain ⟨v, hd, shared⟩ := placed.record.binding hq group scope
    have hop := chosen.bindingHop group scope
    by_cases lt : k < args.length
    · rw [List.getElem?_append_left lt] at hit
      obtain ⟨out, name, children, supply, token, same, record, kin⟩ :=
        paramSources.trace (bindingItemsLocated v hd head) hit sub (b.sitesAt 0 0 b.site).argument
      exact ⟨out, name, children, .binding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        pick hop head iface params lt supply, token, same.trans shared, record,
        SameProgram.trans kin (SameProgram.scope scope)⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      obtain ⟨e, he, read, trace⟩ := entrySources.entry hit
      obtain ⟨out, name, children, supply, token, same, record, kin⟩ :=
        entryTrace v hd he read trace sub
      refine ⟨out, name, children, .entry _ _ _ _ _ _ (k - args.length) _ _ _ _ _ _ _ e _
        ?_ hop head iface params he supply, token, same.trans shared, record,
        SameProgram.trans kin (SameProgram.scope scope)⟩
      rwa [show args.length + (k - args.length) = k by omega]
  · intro name ref decl dst' i a eq selected source mem
    cases eq
    rw [group_site] at group
    cases group.symm.trans selected
    cases scope.symm.trans source
    have width := (entryCorrespondence suffix).1
    rw [bindingMemberArg, List.length_append, width, Nat.add_sub_cancel,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at mem
    exact entrySources.entry mem

private theorem memberSource {q r b i args}
    (target : fnArgTarget sc q pt site = .ok (.member r b i))
    (scope : scopeOf sc r b = some src)
    (read : Expands sc pt site [[.name { q with comps := q.comps.dropLast } 0]] args)
    (mem : bindingMemberArg b i args = some a) (kind : a.kind = .fn)
    (sources : Sources sc pt [[.name { q with comps := q.comps.dropLast } 0]] args) :
    FromItem sc pt [.fnArg q 0] 0 a := by
  intro s start ws j tok pick parent root placed path id xs sub
  have chosen := placed.pick pick
  obtain ⟨long, group⟩ := fnArgTarget_member_prefix target
  let name : Modules.Path := { q with comps := q.comps.dropLast }
  have hq := chosen.written (.fnArg q 0) (by simp) name (by
    simp [WTok.paths, Modules.Path.callablePaths, name, long])
  obtain ⟨v, hd, shared⟩ := placed.record.binding hq group scope
  rw [group_site] at group
  obtain ⟨e, he, ex, trace⟩ := sources.one.member rfl group scope mem
  have hop : MemberHop ⟨sc, pt, parent, root, tok⟩ q r b i src e :=
    ⟨target, scope, he, ⟨args, a, expansion_at read parent, mem, kind, ex⟩,
      chosen.memberStep target⟩
  obtain ⟨out, name, children, supply, token, same, record, kin⟩ := entryTrace v hd he ex trace sub
  exact ⟨out, name, children, .member _ _ _ _ _ _ _ _ _ _ _ _ pick hop supply,
    token, same.trans shared, record, SameProgram.trans kin (SameProgram.scope scope)⟩

private theorem sources (read : Expands sc pt site ws xs) : Sources sc pt ws xs := by
  induction read with
  | nil => exact .nil
  | append _ _ _ _ _ _ _ first _ one rest =>
    exact .cons (expansion_at first default) one.one rest
  | const _ _ _ _ _ elaborated =>
    refine singleton (.const _ _ _ _ _ elaborated) ?_ (by intro _ eq; cases eq)
    intro _ _ _ _ _ _ _ _ _ _ _ _ path
    cases path
  | atom sc pt site w t a plain elaborated ne part =>
    refine singleton (.atom _ _ _ _ _ _ plain elaborated ne part) ?_ ?_
    · intro _ _ _ _ _ _ _ _ _ _ _ _ path
      cases a <;> simp only [typePart] at part <;> try contradiction
      all_goals first | (cases part; exact (ne _ _ _ rfl).elim) | cases path
    · intro q eq r b
      rw [plain q 0 [] eq]
      intro h; cases h
  | formal _ _ _ _ _ _ _ _ take target =>
    refine singleton (.formal _ _ _ _ _ _ _ _ take target) ?_ (by intro _ eq; cases eq)
    intro _ _ _ _ _ _ _ _ _ _ _ _ path
    cases path
  | nominal sc pt site q n rest items d ts cs fas fs args plain take elaborated inner children =>
    have read := Expands.nominal sc pt site q n rest items d ts cs fas fs args plain take elaborated inner
    refine singleton read ?_ ?_
    · intro s start ws j tok pick parent root placed path id xs sub
      let o : ArgumentPosition := ⟨sc, pt, parent, root, start⟩
      have ordinary : groupTarget sc pt parent q = none :=
        (group_site ..).trans ((group_site ..).symm.trans plain)
      cases sub with
      | self =>
        exact ⟨o.atToken tok, q, items, .written _ _ _ _ _ _ _ _ pick ordinary rfl,
          finalToken (placed.pick pick) ordinary take read, rfl, placed.record, rfl, rfl, rfl⟩
      | nominal _ _ _ _ _ _ hit child =>
        refine childOrigin o pick placed ?_ (.inl ⟨q, ?_, ordinary⟩) children hit child
        · rwa [taken_count take]
        · rw [taken_count take]
    · intro name eq r b
      cases eq
      rw [plain]
      intro h; cases h
  | function sc pt site q n rest items target r args found ref valid take inner children =>
    refine singleton (.function _ _ _ _ _ _ _ _ _ _ found ref valid take inner) ?_
      (by intro _ eq; cases eq)
    intro s start ws j tok pick parent root placed path id xs sub
    cases sub with
    | function _ _ _ _ _ _ hit child =>
      refine childOrigin ⟨sc, pt, parent, root, start⟩ pick placed ?_
        (.inr ⟨q, n, 0, ?_, rfl⟩) children hit child
      · rwa [taken_count take]
      · rw [taken_count take, Nat.zero_add]
  | boundMember _ _ _ _ _ _ _ _ _ _ target scope read mem kind children =>
    exact singleton (.boundMember _ _ _ _ _ _ _ _ _ _ target scope read mem kind)
      (memberSource target scope read mem kind children) (by intro _ eq; cases eq)
  | binding _ _ _ _ _ _ _ _ _ _ _ _ group scope head iface params kinds members entries ia ie =>
    exact single (.binding _ _ _ _ _ _ _ _ _ _ _ _ group scope head iface params kinds members entries)
      (bindingSources group scope head iface params entries ia ie)
  | group sc pt site q n rest items r d gi g group take found =>
    refine single (.group _ _ _ _ _ _ _ _ _ _ _ group take found) ⟨?_, ?_⟩
    · intro k a hit _ _ _ _ _ _ _ _ _ _ id xs path
      have mem := List.mem_of_getElem? hit
      cases path with
      | self => exact (noForwardHead sc gi g (.nominal id) xs mem).elim
      | nominal d ys => exact (noForwardHead sc gi g (.nominal d) ys mem).elim
      | function r ys => exact (noForwardHead sc gi g (.function r) ys mem).elim
    · apply nonBinding (site := site)
      intro name eq ref b
      cases eq
      rw [group]
      intro h; cases h

/-- The index is in the expanded list. The token and every child index
are recovered from the expansion in the record that supplied them. -/
theorem origin {o : ArgumentPosition} {i : Nat} {args : List Argument}
    (read : Expands o.sc o.pt site ws xs) (placed : Located o ws.flatten)
    (hit : xs[i]? = some a) (sub : ChildPath a path (.nominal id args)) :
    Origin o site ws i path id args :=
  (sources read).trace placed hit sub site

private theorem reported (encoding : ArgumentEncoding) {o : ArgumentPosition} {i ks}
    (trace : Origin o site ws i path id xs) (expected : nominalHeader o.sc id = some ks)
    (wrong : fitsNominal o.sc id xs = false) :
    ∃ out, SuppliesNominal out o site ws i path ∧
      (InRecord out.sc ∧ SameProgram out.sc o.sc) ∧
      NominalReport (argumentFaults out.sc) out id ks xs := by
  obtain ⟨out, q, items, supply, token, same, record, kin⟩ := trace
  refine ⟨out, supply, ⟨record, kin⟩, localReport encoding token (by rw [same, expected]) ?_⟩
  simpa only [fitsNominal, same] using wrong

-- Removing the Run wrapper leaves its children as a suffix of the
-- written type, so the body starts at the first child's token.
private theorem referent {o : ArgumentPosition} (placed : Located o w) :
    Located (bodyStart o w) (referentItems o.sc o.pt o.parent w).flatten := by
  have suffix : ∃ pre : TyW, w = pre ++ (referentItems o.sc o.pt o.parent w).flatten := by
    unfold referentItems
    split
    · exact ⟨[.run], by simp⟩
    · split
      · split
        · rename_i items take
          have cut := Selection.partition_items take
          rw [List.append_nil] at cut
          rw [← cut]
          exact ⟨[_], rfl⟩
        · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
    · exact ⟨[], by simp⟩
  obtain ⟨pre, eq⟩ := suffix
  have diff : w.length - (referentItems o.sc o.pt o.parent w).flatten.length = pre.length := by
    have len := congrArg List.length eq
    rw [List.length_append] at len
    omega
  simp only [bodyStart, diff]
  exact placed.focus (pre := pre) (tail := []) (by rw [List.append_nil]; exact eq)

private theorem application {root : Nat} {head : Nat → WTok} (v : InRecord sc)
    (written : Selection.Written sc.d ws.flatten)
    (get : sc.d.constRoots[root]? = some (appRoot pt site head ws)) :
    Located ⟨sc, pt, site, root, 1⟩ ws.flatten :=
  ⟨v, written, ⟨[head ws.length], [], rfl, by rw [List.append_nil]; exact get⟩,
    .inl (.inl (by change 1 ≠ 0; decide))⟩

/-- `Selection.report` whose supplier is a declaration of the unit, of
the same program as the use. -/
def _root_.Kernel.L3.Selection.recorded (sc : NameScope) (sel : Selection) (id : DeclId) (ks : List Kind)
    (xs : List Argument) : Prop :=
  ∃ out before,
    ChildPath sel.original sel.path (.nominal id before) ∧
    (match sel.via with
     | none => before = xs
     | some (_, _, _, actuals) => substitute actuals (.nominal id before) = some (.nominal id xs)) ∧
    SuppliesNominal out sel.start sel.start.parent sel.items sel.index sel.path ∧
    NominalReport (argumentFaults out.sc) out id ks before ∧
    InRecord out.sc ∧ SameProgram out.sc sc

theorem _root_.Kernel.L3.Selection.recorded.report {sc : NameScope} {sel : Selection} {id ks xs}
    (h : sel.recorded sc id ks xs) : sel.report id ks xs := by
  obtain ⟨out, before, child, via, supply, report, _⟩ := h
  exact ⟨out, before, child, via, supply, report⟩

/-- Trace the chosen occurrence, including the signature before
renaming. The payload and ordered kinds are checked at the supplier. -/
theorem originsRecorded (encoding : ArgumentEncoding) (law : ArgumentSubstitution)
    (v : InRecord sc) {sel ks} (use : SelectedUse sc site a id xs sel)
    (expected : nominalHeader sc id = some ks) (wrong : fitsNominal sc id xs = false) :
    sel.recorded sc id ks xs := by
  cases use with
  | written o w ys j path eq parent item slice role read hit sub =>
    subst sc
    subst site
    have written : Selection.Written o.sc.d w := by
      rcases item with raw | ⟨_, e, he, _, rfl⟩
      · exact Selection.written_expansion raw
      · exact Selection.written_entry he
    have placed : Located o w := by
      refine ⟨v, written, slice, ?_⟩
      rcases role with nz | header | ⟨i, e, get, pos, _⟩
      · exact .inl (.inl nz)
      · exact .inl (.inr header)
      · exact .inr ⟨i, e, get, pos⟩
    have trace := origin (o := bodyStart o w) read (referent placed) hit sub
    obtain ⟨out, supply, ⟨record, kin⟩, report⟩ := reported encoding trace expected wrong
    exact ⟨out, xs, sub, rfl, supply, report, record, kin⟩
  | member gi g r src mi pi mem w ys j b path _ gen group member param read hit eq sub =>
    obtain ⟨record, shared⟩ := v.member (List.mem_of_getElem? gen) group
    obtain ⟨before, child, renamed, kinds⟩ := beforeForward law eq sub
    have placed := referent (memberLocated record member param)
    have trace := origin (o := bodyStart ⟨src, none, mem.site, memberRoot src.d mi pi, 0⟩ w)
      read placed hit child
    have bad : fitsNominal src id before = false := by
      simpa only [fitsNominal, shared, kinds] using wrong
    have header : nominalHeader src id = some ks := by rw [shared, expected]
    obtain ⟨out, supply, ⟨record', kin⟩, report⟩ := reported encoding trace header bad
    exact ⟨out, before, child, renamed, supply, report, record',
      SameProgram.trans kin (SameProgram.group group)⟩
  | call i c r ys root j b path mem _ _ _ get read hit sub =>
    have placed := application v (Selection.written_call mem).2 get
    have trace := origin (o := ⟨sc, some i, site, root, 1⟩) read placed hit sub
    obtain ⟨out, supply, ⟨record, kin⟩, report⟩ := reported encoding trace expected wrong
    exact ⟨out, xs, sub, rfl, supply, report, record, kin⟩
  | construct pt c d ys variant root j b path mem _ _ _ get read hit sub =>
    have written : Selection.Written sc.d c.bare.flatten := by
      rcases mem with ⟨i, _, call⟩ | ⟨_, init⟩
      · exact (Selection.written_call call).1
      · exact Selection.written_ctor init
    have placed := application v written get
    have trace := origin (o := ⟨sc, pt, site, root, 1⟩) read placed hit sub
    obtain ⟨out, supply, ⟨record, kin⟩, report⟩ := reported encoding trace expected wrong
    exact ⟨out, xs, sub, rfl, supply, report, record, kin⟩

theorem origins (encoding : ArgumentEncoding) (law : ArgumentSubstitution)
    (v : InRecord sc) {sel ks} (use : SelectedUse sc site a id xs sel)
    (expected : nominalHeader sc id = some ks) (wrong : fitsNominal sc id xs = false) :
    sel.report id ks xs :=
  (originsRecorded encoding law v use expected wrong).report

end Kernel.L3.ApplicationReports
