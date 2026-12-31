module

public import Whitefoot.Chapter6Statements
public import Whitefoot.TypeProof.Finite

/-! # Finiteness of written uses (L3, part 13b)

An expansion, where it exists, is determined by the written items and
their scope. Only the derivations need induction, even for a binding
whose entries name other bindings. The resulting list can have any
length, including zero.
-/

@[expose] public section


namespace Kernel
namespace L3

open Modules (Site TyW ConstW)

/-! ## Inverting expansion -/

-- A const produces a constant item. A function token can only be
-- consumed inside an argument list. Neither elaborates as a type.
theorem shapeTy_const_ne_ok (sc : NameScope) (pt : Point) (s : Site) (c : ConstW) (t : Ty) :
    shapeTy sc pt s [.const c] ≠ .ok t := by
  simp only [shapeTy, shapeArgs, shapeItems]
  cases elabConst sc pt s c <;> intro h <;> cases h

theorem shapeTy_fnArg_ne_ok (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path)
    (n a : Nat) (rest : TyW) (t : Ty) : shapeTy sc pt s (.fnArg q n a :: rest) ≠ .ok t := by
  simp only [shapeTy, shapeArgs, shapeItems, List.length_cons]
  cases takeItems (rest.length + 1 + 1) (a + n) rest with
  | none => intro h; cases h
  | some pair => cases pair; intro h; cases h

private theorem splitExpansion {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    {ws : List TyW} {xs : List Argument} (h : Expands sc pt s (w :: ws) xs) :
    ∃ ys zs, Expands sc pt s [w] ys ∧ Expands sc pt s ws zs ∧ xs = ys ++ zs := by
  have whole := h
  cases h with
  | append =>
    rename_i left right
    exact ⟨_, _, left, right, rfl⟩
  | _ => exact ⟨_, [], whole, .nil _ _ _, (List.append_nil _).symm⟩

-- Inversion data for a singleton, retaining only what determines the
-- result. An append with an empty tail can wrap any of these rules.
private inductive Head (sc : NameScope) (pt : Point) (s : Site) : TyW → List Argument → Prop where
  | const (c a) : elabConst sc pt s c = .ok a → Head sc pt s [.const c] [.constant a]
  | atom (w t a) :
      (∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none) →
      shapeTy sc pt s w = .ok t → (∀ d ts cs fs, t ≠ .named d ts cs fs) → typePart a = some t →
      Head sc pt s w [a]
  | nominal (q n) (rest : TyW) (items d ts cs fs args) :
      groupTarget sc pt s q = none →
      takeItems (rest.length + 1) n rest = some (items, []) →
      shapeTy sc pt s (.name q n :: rest) = .ok (.named d ts cs fs) →
      Expands sc pt s items args → Head sc pt s (.name q n :: rest) [.nominal d args]
  | formal (q : Modules.Path) (a : Nat) (rest : TyW) (qualifier) (j : Nat) :
      takeItems (rest.length + 1) a rest = some (qualifier, []) →
      fnArgTarget sc q pt s qualifier = .ok (.formal j) →
      Head sc pt s (.fnArg q 0 a :: rest) [.fnParam j]
  | function (q : Modules.Path) (n) (rest : TyW) (items target r args) :
      fnArgTarget sc q pt s = .ok target →
      target.ordinaryRef = some r →
      takeItems (rest.length + 1) n rest = some (items, []) →
      Expands sc pt s items args → Head sc pt s (.fnArg q n :: rest) [.function r args]
  | boundMember (q r b j args selected) :
      fnArgTarget sc q pt s = .ok (.member r b j) →
      Expands sc pt s [[.name { q with comps := q.comps.dropLast } 0]] args →
      bindingMemberArg b j args = some selected →
      selected.kind = .fn → Head sc pt s [.fnArg q 0] [selected]
  | binding (q r b bsc target items args entries) :
      groupTarget sc pt s q = some (.binding r b) →
      scopeOf sc r b = some bsc → b.bindsTo = some (target, items) →
      Expands bsc none (b.sitesAt 0 0 b.site).argument items args →
      Expands bsc none b.site (b.entries.map entryItem) entries →
      Head sc pt s [.name q 0] (args ++ entries)
  | group (q n) (rest : TyW) (items r d gi g) :
      groupTarget sc pt s q = some (.iface r d) →
      takeItems (rest.length + 1) n rest = some (items, []) →
      introductionOf sc r items = some (gi, g) →
      Head sc pt s (.name q n :: rest) (forwards sc gi g)

private theorem headExpansion {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    {xs : List Argument} (h : Expands sc pt s [w] xs) : Head sc pt s w xs := by
  generalize he : [w] = ws at h
  induction h with
  | nil => cases he
  | append _ _ _ _ _ _ _ _ tail ih _ =>
    cases he
    cases tail
    rw [List.append_nil]
    exact ih rfl
  | const _ _ _ _ _ hc => cases he; exact .const _ _ hc
  | atom _ _ _ _ _ _ hn ht ha hp => cases he; exact .atom _ _ _ hn ht ha hp
  | nominal _ _ _ _ _ _ _ _ _ _ _ _ hn hw ht hx =>
    cases he
    exact .nominal _ _ _ _ _ _ _ _ _ hn hw ht hx
  | formal _ _ _ _ _ _ _ _ hq hj => cases he; exact .formal _ _ _ _ _ hq hj
  | function _ _ _ _ _ _ _ _ _ _ hn hr _ hw hx =>
    cases he
    exact .function _ _ _ _ _ _ _ hn hr hw hx
  | boundMember _ _ _ _ _ _ _ _ _ _ ht _ hx hp fn =>
    cases he
    exact .boundMember _ _ _ _ _ _ ht hx hp fn
  | binding _ _ _ _ _ _ _ _ _ _ _ _ hr hb hw _ hx _ _ he' =>
    cases he
    exact .binding _ _ _ _ _ _ _ _ hr hb hw hx he'
  | group _ _ _ _ _ _ _ _ _ _ _ hr hw hi =>
    cases he
    exact .group _ _ _ _ _ _ _ _ hr hw hi

theorem atom_readback {a : Argument} {t : Ty} (ht : ∀ d ts cs fs, t ≠ .named d ts cs fs)
    (ha : typePart a = some t) : atomOf t = some a := by
  cases a <;> simp [typePart] at ha
  all_goals subst t
  all_goals first | rfl | exact (ht _ _ _ _ rfl).elim

/-- A name outside an argument group gives one argument: an atom, or a
nominal over the name's written items. -/
theorem Expands.name_inv {sc : NameScope} {pt : Point} {s : Site}
    {q : Modules.Path} {k : Nat} {rest : TyW} {xs : List Argument}
    (ex : Expands sc pt s [.name q k :: rest] xs) (plain : groupTarget sc pt s q = none) :
    (∃ t a, shapeTy sc pt s (.name q k :: rest) = .ok t ∧
      (∀ d ts cs fs, t ≠ .named d ts cs fs) ∧ typePart a = some t ∧ xs = [a]) ∨
    ∃ items d ts cs fs args, takeItems (rest.length + 1) k rest = some (items, []) ∧
      shapeTy sc pt s (.name q k :: rest) = .ok (.named d ts cs fs) ∧
      Expands sc pt s items args ∧ xs = [.nominal d args] := by
  cases headExpansion ex with
  | atom _ t a _ read atom part => exact .inl ⟨t, a, read, atom, part, rfl⟩
  | nominal _ _ _ items d ts cs fs args _ take read inner =>
    exact .inr ⟨items, d, ts, cs, fs, args, take, read, inner, rfl⟩
  | binding _ _ _ _ _ _ _ _ group _ _ _ _ => rw [plain] at group; contradiction
  | group _ _ _ _ _ _ _ _ group _ _ => rw [plain] at group; contradiction

/-- An item that gives one type argument is an atom or a nominal. -/
theorem Expands.typed_inv {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {a : Argument} {t : Ty}
    (ex : Expands sc pt s [w] [a]) (part : typePart a = some t)
    (plain : ∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none) :
    (shapeTy sc pt s w = .ok t ∧ ∀ d ts cs fs, t ≠ .named d ts cs fs) ∨
    ∃ q n rest items d us ds gs args, w = Modules.WTok.name q n :: rest ∧
      takeItems (rest.length + 1) n rest = some (items, []) ∧
      shapeTy sc pt s w = .ok (.named d us ds gs) ∧ Expands sc pt s items args ∧
      a = .nominal d args := by
  generalize eq : [a] = xs at ex
  cases headExpansion ex with
  | const => cases eq; cases part
  | atom _ u b _ read atom part' =>
    cases eq
    cases part.symm.trans part'
    exact .inl ⟨read, atom⟩
  | nominal q n rest items d us ds gs args _ take read inner =>
    cases eq
    exact .inr ⟨q, n, rest, items, d, us, ds, gs, args, rfl, take, read, inner, rfl⟩
  | formal => cases eq; cases part
  | function => cases eq; cases part
  | boundMember _ _ _ _ _ _ _ _ _ fn =>
    cases eq
    cases a <;> first | (cases fn; done) | cases part
  | binding _ _ _ _ _ _ _ _ group _ _ _ _ => rw [plain _ _ _ rfl] at group; contradiction
  | group _ _ _ _ _ _ _ _ group _ _ => rw [plain _ _ _ rfl] at group; contradiction

/-- A complete argument that starts with a name either selects a
group or has an elaborated type other than a reference wrapper. -/
theorem Expands.name_type {sc : NameScope} {pt : Point} {s : Site}
    {q : Modules.Path} {k : Nat} {rest : TyW} {xs : List Argument}
    (ex : Expands sc pt s [.name q k :: rest] xs) (plain : groupTarget sc pt s q = none) :
    ∃ t, shapeTy sc pt s (.name q k :: rest) = .ok t ∧ ∀ b u, t ≠ .run b u := by
  cases headExpansion ex with
  | atom _ t a _ read atom part =>
    refine ⟨t, read, ?_⟩
    have value := atom_readback atom part
    rintro b u rfl
    cases value
  | nominal _ _ _ _ _ _ _ _ _ _ _ read _ => exact ⟨_, read, by simp⟩
  | binding _ _ _ _ _ _ _ _ group _ _ _ _ => rw [plain] at group; contradiction
  | group _ _ _ _ _ _ _ _ group _ _ => rw [plain] at group; contradiction

/-- Each written list has at most one expansion, even before inventory
and binding-cycle checks. -/
theorem expands_functional {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs ys : List Argument} (h : Expands sc pt s ws xs) (other : Expands sc pt s ws ys) :
    xs = ys := by
  induction h generalizing ys with
  | nil => cases other; rfl
  | append _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨_, _, left, right, rfl⟩ := splitExpansion other
    rw [ih₁ left, ih₂ right]
  | const _ _ _ _ _ hc =>
    cases headExpansion other with
    | const _ _ hc' =>
      cases hc.symm.trans hc'; rfl
    | atom _ _ _ _ ht _ _ =>
      exact (shapeTy_const_ne_ok _ _ _ _ _ ht).elim
  | atom _ _ _ _ _ _ hn ht ha hp =>
    cases headExpansion other with
    | const => exact (shapeTy_const_ne_ok _ _ _ _ _ ht).elim
    | atom _ _ _ _ ht' _ hp' =>
      cases ht.symm.trans ht'
      rw [Option.some.inj ((atom_readback ha hp).symm.trans (atom_readback ha hp'))]
    | nominal _ _ _ _ _ _ _ _ _ _ _ ht' _ =>
      exact (ha _ _ _ _ (Except.ok.inj (ht.symm.trans ht'))).elim
    | formal | function | boundMember => exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ht).elim
    | binding _ _ _ _ _ _ _ _ hg _ _ _ _ =>
      cases (hn _ _ _ rfl).symm.trans hg
    | group _ _ _ _ _ _ _ _ hg _ _ =>
      cases (hn _ _ _ rfl).symm.trans hg
  | nominal _ _ _ _ _ _ _ _ _ _ _ _ hn hw ht _ ih =>
    cases headExpansion other with
    | atom _ _ _ _ ht' ha _ =>
      exact (ha _ _ _ _ (Except.ok.inj (ht'.symm.trans ht))).elim
    | nominal _ _ _ _ _ _ _ _ _ _ hw' ht' hx =>
      cases hw.symm.trans hw'
      cases ht.symm.trans ht'
      rw [ih hx]
    | binding _ _ _ _ _ _ _ _ hg _ _ _ _ =>
      cases hn.symm.trans hg
    | group _ _ _ _ _ _ _ _ hg _ _ =>
      cases hn.symm.trans hg
  | formal _ _ _ _ _ _ _ _ hq hj =>
    cases headExpansion other with
    | atom _ _ _ _ ht _ _ =>
      exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ht).elim
    | formal _ _ _ _ _ hq' hj' =>
      cases hq.symm.trans hq'
      cases hj.symm.trans hj'; rfl
    | function _ _ _ _ _ _ _ ht hr _ _ =>
      simp [takeItems] at hq
      obtain ⟨rfl, _⟩ := hq
      cases hj.symm.trans ht
      cases hr
    | boundMember _ _ _ _ _ _ ht _ _ _ =>
      simp [takeItems] at hq
      obtain ⟨rfl, _⟩ := hq
      cases hj.symm.trans ht
  | function _ _ _ _ _ _ _ _ _ _ ht hr _ hw _ ih =>
    cases headExpansion other with
    | atom _ _ _ _ ht _ _ =>
      exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ht).elim
    | formal _ _ _ _ _ hq hj =>
      simp [takeItems] at hq
      obtain ⟨rfl, _⟩ := hq
      cases ht.symm.trans hj
      cases hr
    | function _ _ _ _ _ _ _ ht' hr' hw' hx =>
      cases ht.symm.trans ht'
      cases hr.symm.trans hr'
      cases hw.symm.trans hw'
      rw [ih hx]
    | boundMember _ _ _ _ _ _ ht' _ _ _ =>
      cases ht.symm.trans ht'
      cases hr
  | boundMember _ _ _ _ _ _ _ _ _ _ ht _ _ hp _ ih =>
    cases headExpansion other with
    | atom _ _ _ _ ht _ _ =>
      exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ht).elim
    | formal _ _ _ _ _ hq hj =>
      simp [takeItems] at hq
      obtain ⟨rfl, _⟩ := hq
      cases ht.symm.trans hj
    | function _ _ _ _ _ _ _ ht' hr _ _ =>
      cases ht.symm.trans ht'
      cases hr
    | boundMember _ _ _ _ _ _ ht' hx hp' _ =>
      cases ht.symm.trans ht'
      rw [ih hx] at hp
      cases hp.symm.trans hp'
      rfl
  | binding _ _ _ _ _ _ _ _ _ _ _ _ hg hb hw _ _ _ _ _ ih₁ ih₂ =>
    cases headExpansion other with
    | atom _ _ _ hn _ _ _ =>
      cases (hn _ _ _ rfl).symm.trans hg
    | nominal _ _ _ _ _ _ _ _ _ hn _ _ _ =>
      cases hn.symm.trans hg
    | binding _ _ _ _ _ _ _ _ hg' hb' hw' hx he =>
      cases hg.symm.trans hg'
      cases hb.symm.trans hb'
      cases hw.symm.trans hw'
      rw [ih₁ hx, ih₂ he]
    | group _ _ _ _ _ _ _ _ hg' _ _ =>
      cases hg.symm.trans hg'
  | group _ _ _ _ _ _ _ _ _ _ _ hg hw hi =>
    cases headExpansion other with
    | atom _ _ _ hn _ _ _ =>
      cases (hn _ _ _ rfl).symm.trans hg
    | nominal _ _ _ _ _ _ _ _ _ hn _ _ _ =>
      cases hn.symm.trans hg
    | binding _ _ _ _ _ _ _ _ hg' _ _ _ _ =>
      cases hg.symm.trans hg'
    | group _ _ _ _ _ _ _ _ hg' hw' hi' =>
      cases hg.symm.trans hg'
      cases hw.symm.trans hw'
      cases hi.symm.trans hi'
      rfl

/-! ## Covers for one result, a list of sources and a fixed site -/

private theorem coverUnique {α : Type} {P : α → Prop}
    (unique : ∀ x y, P x → P y → x = y) : Cover P := by
  by_cases h : ∃ x, P x
  · obtain ⟨x, hx⟩ := h
    exact ⟨[x], fun y hy => List.mem_singleton.mpr (unique y x hy hx)⟩
  · exact ⟨[], fun y hy => (h ⟨y, hy⟩).elim⟩

private theorem collect {α β : Type} {P : α → Prop} (indices : List β) (Q : β → α → Prop)
    (each : ∀ i, Cover (Q i)) (locate : ∀ x, P x → ∃ i ∈ indices, Q i x) : Cover P := by
  have base : Cover (fun i => i ∈ indices) := ⟨indices, fun _ hi => hi⟩
  exact (base.flatMap (R := Q) (fun i _ => each i)).mono locate

theorem Cover.atSite {P : Argument → Prop} (h : Cover P) (site : Site) :
    Cover (fun x : Site × Argument => x.1 = site ∧ P x.2) := by
  refine (h.map (site, ·)).mono ?_
  rintro ⟨s, a⟩ ⟨hs, ha⟩
  exact ⟨a, ha, Prod.ext hs.symm rfl⟩

/-! ## Sources of uses -/

private theorem itemsCovered (sc : NameScope) (pt : Point) (s : Site) (w : TyW) :
    Cover (ItemAt sc pt s w) := by
  by_cases h : ∃ xs, Expands sc pt s (referentItems sc pt s w) xs
  · obtain ⟨xs, hx⟩ := h
    refine ⟨xs, ?_⟩
    rintro a ⟨ys, hy, ha⟩
    rwa [expands_functional hx hy]
  · exact ⟨[], fun _ ⟨_, hy, _⟩ => (h ⟨_, hy⟩).elim⟩

-- A formal name can occur at several positions in an unchecked header.
-- The position is bounded even without uniqueness of names.
private theorem targetsCovered (sc : NameScope) (i : Nat) (c : Modules.CallW) :
    Cover (TargetOf sc i c) := by
  let positions := (List.range (fnBinders sc).length).map Argument.fnParam
  have mem {k : Nat} {name : String} (hk : (fnBinders sc)[k]? = some name) :
      Argument.fnParam k ∈ positions :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1, rfl⟩
  change Cover (fun a => TargetOf sc i c a)
  simp only [TargetOf]
  cases (Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) (some i) c).run {})).1 with
  | none => exact ⟨[], fun _ h => h.elim⟩
  | some callee =>
    cases callee with
    | formal =>
      refine ⟨positions, ?_⟩
      rintro _ ⟨_, hk, rfl⟩
      exact mem hk
    | member =>
      refine ⟨positions, ?_⟩
      rintro _ ⟨_, _, _, _, _, _, _, _, hk, rfl⟩
      exact mem hk
    | source =>
      apply coverUnique
      rintro _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
      rw [expands_functional hx hy]
    | prelude =>
      apply coverUnique
      rintro _ _ ⟨_, _, hx, rfl⟩ ⟨_, _, hy, rfl⟩
      rw [expands_functional hx hy]
    | op | construct => exact ⟨[], fun _ h => h.elim⟩

private theorem callsCovered (sc : NameScope) :
    Cover (fun x : Site × Argument => Call sc x.1 x.2) := by
  refine collect sc.d.writtenCalls (fun ic x => x.1 = ic.2.site ∧ TargetOf sc ic.1 ic.2 x.2)
    (fun ic => (targetsCovered sc ic.1 ic.2).atSite _) ?_
  rintro x ⟨i, c, hc, hs, ht⟩
  exact ⟨(i, c), hc, hs, ht⟩

private theorem writtenCovered (sc : NameScope) :
    Cover (fun x : Site × Argument => ∃ pt w, WrittenItem sc pt x.1 w ∧ ItemAt sc pt x.1 w x.2) := by
  let entries := sc.d.entries.map fun e => ((none : Point), entryItem e, e.site)
  refine collect (expansionItems sc.d ++ entries) (fun t x => x.1 = t.2.2 ∧ ItemAt sc t.1 t.2.2 t.2.1 x.2)
    (fun t => (itemsCovered sc t.1 t.2.2 t.2.1).atSite _) ?_
  rintro x ⟨pt, w, hw, ha⟩
  refine ⟨(pt, w, x.1), List.mem_append.mpr ?_, rfl, ha⟩
  rcases hw with hw | ⟨rfl, e, he, hs, rfl⟩
  · exact .inl hw
  · exact .inr (List.mem_map.mpr ⟨e, he, by rw [hs]⟩)

private theorem constantsCovered (sc : NameScope) : Cover (ConstantItem sc) := by
  refine collect (constantSources sc) (fun p => ItemAt p.2 none p.2.d.site p.2.d.constTy)
    (fun _ => itemsCovered _ _ _ _) ?_
  rintro a ⟨s, source, hm, ha⟩
  exact ⟨(s, source), hm, ha⟩

private theorem membersCovered (sc : NameScope) :
    Cover (fun x : Site × Argument => MemberUse sc x.1 x.2) := by
  let gs := sc.d.header.generics
  let groups := (List.range gs.length).filterMap fun i => do
    let g ← gs[i]?
    let (_, isc) ← groupScope sc g
    return (forwards sc i g, isc)
  let items (p : List Argument × NameScope) (a : Argument) := ∃ mem ∈ p.2.d.members,
    ∃ w b, w ∈ signatureTypes mem.sig ∧ ItemAt p.2 none mem.site w b ∧
      substitute p.1 b = some a
  have each : ∀ p, Cover (items p) := by
    rintro ⟨args, isc⟩
    refine collect isc.d.members (fun mem a => ∃ w b, w ∈ signatureTypes mem.sig ∧
      ItemAt isc none mem.site w b ∧ substitute args b = some a) ?_ (fun _ h => h)
    intro mem
    refine collect (signatureTypes mem.sig) (fun w a =>
      ∃ b, ItemAt isc none mem.site w b ∧ substitute args b = some a) ?_ ?_
    · intro w
      obtain ⟨bs, hb⟩ := itemsCovered isc none mem.site w
      refine ⟨bs.filterMap (substitute args), ?_⟩
      rintro a ⟨b, hm, hs⟩
      exact List.mem_filterMap.mpr ⟨b, hb b hm, hs⟩
    · rintro a ⟨w, b, hw, hb, hs⟩
      exact ⟨w, hw, b, hb, hs⟩
  refine collect groups (fun p x => x.1 = sc.d.site ∧ items p x.2)
    (fun p => (each p).atSite _) ?_
  rintro x ⟨site, i, g, hg, r, isc, hs, rest⟩
  refine ⟨(forwards sc i g, isc), List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, site, rest⟩
  · exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1
  · simp [gs, hg, hs]

private theorem constructionsCovered (sc : NameScope) :
    Cover (fun x : Site × Argument => ∃ id xs, Construction sc x.1 id xs ∧ x.2 = .nominal id xs) := by
  let calls := sc.d.writtenCalls.map (fun ic => (some ic.1, ic.2)) ++
    sc.d.initializerCalls.map (fun c => ((none : Point), c))
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  refine collect calls (fun p x => ∃ id v xs,
    (Id.run ((resolveCallee cx p.1 p.2).run {})).1 = some (.construct id v) ∧
    Expands sc p.1 p.2.site p.2.bare xs ∧ x = (p.2.site, .nominal id xs)) ?_ ?_
  · intro p
    apply coverUnique
    rintro _ _ ⟨_, _, _, hx, ex, rfl⟩ ⟨_, _, _, hy, ey, rfl⟩
    cases hx.symm.trans hy
    rw [expands_functional ex ey]
  · rintro ⟨s, a⟩ ⟨id, xs, ⟨pt, c, hc, hs, ⟨v, hv⟩, he⟩, ha⟩
    change s = c.site at hs
    change a = .nominal id xs at ha
    subst s a
    refine ⟨(pt, c), List.mem_append.mpr ?_, id, v, xs, hv, he, rfl⟩
    rcases hc with ⟨i, rfl, hi⟩ | ⟨rfl, hi⟩
    · exact .inl (List.mem_map.mpr ⟨(i, c), hi, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨c, hi, rfl⟩)

theorem signatureArgument {sc : NameScope} {a : Argument} (h : SignatureItem sc a) :
    ArgumentUse sc sc.d.site a := by
  rcases h with hm | ⟨w, hw, ha⟩
  · exact .inl hm
  refine .inr (.inl ⟨none, w, .inl ?_, ha⟩)
  simp only [expansionItems, nonInitializerItems, List.mem_append]
  -- The first two lists are the written types and the formal types.
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply Or.inl
  rcases List.mem_append.mp hw with hp | hf
  · obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hp
    left
    simp only [Modules.DeclView.writtenTypes, List.mem_append]
    repeat apply Or.inl
    exact List.mem_map.mpr ⟨p, hmem, rfl⟩
  · exact .inr (List.mem_map.mpr ⟨w, hf, rfl⟩)

theorem signatureUse {sc : NameScope} {a : Argument} (h : SignatureItem sc a) :
    Use sc sc.d.site a := .inr (signatureArgument h)

end L3

theorem writtenUsesFinite : WrittenUsesFinite := by
  intro pr l3 p _
  constructor
  · refine ⟨p.unitModules.flatMap (fun m => (moduleDecls p m).map (fun fd =>
      (Modules.DeclRef.decl m fd.2.name, NameScope.of pr l3 p m fd.1 fd.2))), ?_⟩
    rintro _ _ ⟨m, hm, f, d, hd, _, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨(f, d), hd, rfl⟩⟩
  · intro _ sc _
    have uses := (L3.callsCovered sc).union ((L3.membersCovered sc).union
      ((L3.writtenCovered sc).union (L3.constructionsCovered sc)))
    exact ⟨uses.finiteSet, (L3.constantsCovered sc).finiteSet,
      fun _ h => ⟨sc.d.site, L3.signatureUse h⟩⟩

end Kernel
