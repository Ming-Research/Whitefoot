import Whitefoot.TypeProof.InitializerValues
import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.SourceTokens
import Whitefoot.TypeProof.Sources

/-! # Name resolution from source module verdicts (L3, piece 11, part 4c)

A qualified miss belongs to the module checks. Recover those checks at
the written paths before interpreting the declaration's own reports. -/

namespace Kernel.L3.Resolution
open Modules (Params ModId FileId DeclView DeclRef Site Domain CallW TyW WTok CVTok)
open SourceRecord

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m n : ModId} {f : FileId}
  {d : DeclView} {q : Modules.Path} {s : Site} {pt : Point} {sc : NameScope}

/-! ## Qualified paths -/

theorem path_eq {u : Modules.UseKind} {dom : Domain}
    (h : (u == .path dom q) = true) : u = .path dom q := by
  cases u with
  | path md a =>
    change (md == dom && a == q) = true at h
    obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp h
    have : md = dom := by cases md <;> cases dom <;> first | rfl | contradiction
    subst md
    rcases a with ⟨r, xs⟩
    rcases q with ⟨t, ys⟩
    change (r == t && xs == ys) = true at ha
    obtain ⟨hr, hs⟩ := Bool.and_eq_true_iff.mp ha
    have : r = t := by
      cases r <;> cases t <;> first | rfl | contradiction | exact congrArg _ (eq_of_beq hr)
    rw [this, eq_of_beq hs]
  | _ => contradiction

private theorem accessible {dom : Domain} {site : Site}
    (root : q.root ≠ .here) (std : q.root = .std → m.pkg ≠ p.stdRoot)
    (h : Modules.mod5Path p m f dom q site = none) :
    Modules.mod5Path p m f dom q default = none ∧
    ∃ target, Modules.resolvePath pr p m f dom q = some target := by
  have a : (q.root == .here) = false := by cases he : q.root <;> first | rfl | exact (root he).elim
  have b : (q.root == .std && m.pkg == p.stdRoot) = false := by
    cases he : q.root <;> first | rfl | simp [std he]
  simp only [Modules.mod5Path, Modules.resolvePath, a, b, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at h ⊢
  split at h <;> try contradiction
  rename_i dest eq
  rw [eq]
  split at h <;> try contradiction
  rename_i yes
  have may : p.mayName m dest = true := by simpa using yes
  split at h <;> try contradiction
  rename_i decl found
  simp only [may, found, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  refine ⟨?_, _, rfl⟩
  split at h <;> first | contradiction | simp_all

def Proper (q : Modules.Path) : Prop := q.single? = none → q.root ≠ .here

theorem proper (h : pathShape q = true) : Proper q := by
  intro miss eq
  simp [pathShape, eq, miss] at h

private theorem callable_proper {n : Nat} (h : callablePath q n = true) : Proper (q.memberQualifier?.getD q) := by
  cases e : q.memberQualifier? with
  | none =>
    simp only [callablePath, e, Bool.and_eq_true] at h
    exact proper h.1
  | some group =>
    simp only [callablePath, e, Option.getD_some, Bool.and_eq_true, typePath] at h ⊢
    exact proper h.1.1

theorem noMiss {u : NameUse} {dom : Domain}
    (checks : ModuleReports pr l3 p m) (hf : f ∈ p.recordsOf m)
    (valid : Proper u.path) (cov : covered f (p.view f) dom u.path = true)
    (one : u.domain.qualifiedDomains u.admits = [dom]) :
    lookup (NameScope.of pr l3 p m f d) u ≠ .error .qualified := by
  let sc := NameScope.of pr l3 p m f d
  cases hs : u.path.single? with
  | some name =>
    simp only [lookup, hs]
    repeat' split
    all_goals simp
  | none =>
    simp only [covered, hs, Option.isSome_none, Bool.false_or, List.any_eq_true] at cov
    obtain ⟨use, hu, test⟩ := cov
    have ⟨ok, std⟩ := checks.paths f hf use hu dom u.path (path_eq (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨clean, t, found⟩ := accessible (pr := pr) (valid hs) std ok
    have b : (u.path.root == .std && m.pkg == p.stdRoot) = false := by
      cases he : u.path.root <;> first | rfl | simp [std he]
    have miss : qualifiedMiss sc u ≠ .qualified := by
      simp [qualifiedMiss, sc, NameScope.of, one, b, clean, found]
    change lookup sc u ≠ _
    simp only [lookup, hs]
    split <;> simp [miss]

private theorem callable_noMiss (checks : ModuleReports pr l3 p m) (hf : f ∈ p.recordsOf m)
    (valid : Proper (q.memberQualifier?.getD q))
    (cov : roleCovered f (p.view f) (fnArgNameUse q none default) = true) :
    lookup (NameScope.of pr l3 p m f d) (fnArgNameUse q pt s) ≠ .error .qualified := by
  cases e : q.memberQualifier? with
  | none =>
    simp only [fnArgNameUse, e, Option.getD_none] at cov valid ⊢
    exact noMiss (dom := .callable) checks hf valid
      (List.all_eq_true.mp cov .callable List.mem_cons_self) rfl
  | some group =>
    simp only [fnArgNameUse, e, Option.getD_some] at cov valid ⊢
    exact noMiss (dom := .typeName) checks hf valid
      (List.all_eq_true.mp cov .typeName List.mem_cons_self) rfl

/-! ## Paths in the recorded token streams -/

private def SoundToken : WTok → Prop
  | .name a _ => Proper a
  | .fnArg a .. => Proper (a.memberQualifier?.getD a)
  | _ => True

private def Sound (w : TyW) : Prop := ∀ t ∈ w, SoundToken t

private theorem source_sound {w : TyW} (h : ∀ t ∈ w, SourceToken t) : Sound w := by
  intro t mem
  have ok := h t mem
  cases t with
  | name a k =>
    have path : typePath a = true := ok
    exact proper (Bool.and_eq_true_iff.mp path).1
  | fnArg a k n => exact callable_proper ok
  | prim | const | run => exact True.intro

private theorem args_sound {w : TyW} {k : Nat} (h : arguments k w = true) : Sound w :=
  source_sound (arguments_tokens h)

private theorem type_sound {w : TyW} (h : typeTokens w = true) : Sound w :=
  source_sound (typeTokens_tokens h)

private theorem signature_sound {ps rs : List Modules.Param} (h : signature ps rs = true)
    {a : Modules.Param} (mem : a ∈ ps ++ rs) : Sound a.ty :=
  source_sound (signature_tokens h mem)

theorem formal_ok {g : Modules.Generic} {sig : Modules.FnSigW}
    (h : genericParam g = true) (e : g.fnSig = some sig) :
    signature sig.params sig.results = true := by
  unfold genericParam at h
  rw [e] at h
  split at h <;> simp_all

theorem generic_const_ok {g : Modules.Generic}
    (h : genericParam g = true) (e : g.kind = "const") : typeTokens g.ty = true := by
  unfold genericParam at h
  rw [e] at h
  split at h <;> simp_all

private theorem items_sound {xs : List TyW} (h : items xs = true) : Sound xs.flatten := by
  intro t ht
  obtain ⟨w, hw, inside⟩ := List.mem_flatten.mp ht
  exact args_sound (List.all_eq_true.mp h _ hw) t inside

private theorem value_shape {vs : List CVTok} {n : Nat} {args : List TyW}
    {v : Option String} {fields : List String}
    (h : values n vs = true) (mem : CVTok.construct q args v fields ∈ vs) :
    typePath q = true ∧ items args = true := by
  induction vs generalizing n with
  | nil => contradiction
  | cons t ts ih =>
    cases n with
    | zero => simp [values] at h
    | succ n =>
      rcases List.mem_cons.mp mem with rfl | later
      · simp only [values, Bool.and_eq_true] at h
        exact ⟨h.1.1.1.1, h.1.2⟩
      · cases t <;> simp only [values, Bool.and_eq_true] at h
        all_goals first | exact ih h later | exact ih h.2 later | split at h <;> first | contradiction | exact ih h later

theorem call_token {c : CallW} (hc : c ∈ d.initializerCalls) :
    ∃ fields, CVTok.construct c.callee c.bare c.member fields ∈ d.cvalue := by
  obtain ⟨⟨_, a, xs, v⟩, mem, rfl⟩ := List.mem_map.mp hc
  obtain ⟨t, ht, eq⟩ := List.mem_filterMap.mp (List.of_mem_zip mem).2
  cases t <;> simp at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  exact ⟨_, ht⟩

theorem call_shape {c : CallW} (hd : shape d = true) (hc : c ∈ d.initializerCalls) :
    typePath c.callee = true ∧ items c.bare = true := by
  obtain ⟨fields, mem⟩ := call_token hc
  simp only [shape, Bool.and_eq_true, and_assoc] at hd
  have init := hd.2.2.2.2.1
  split at init
  · exact value_shape (Bool.and_eq_true_iff.mp init).2 mem
  · rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp init).2] at mem
    contradiction

private theorem literal_sound {text : String} {w : TyW} (h : literal text w = true) : Sound w := by
  unfold literal at h
  split at h
  · simp [Sound]
  · simp [Sound, SoundToken]
  · rename_i a
    simp only [Sound, List.mem_singleton, forall_eq, SoundToken]
    intro he
    simp [he] at h
  · contradiction

private theorem raw_sound {w : TyW} (hd : shape d = true) (hw : (pt, w, s) ∈ rawItems d) :
    Sound w := by
  have ds := hd
  simp only [shape, Bool.and_eq_true, and_assoc] at hd
  obtain ⟨gens, sig, members, fields, con, _, bind, entries, calls, stmts⟩ := hd
  simp only [rawItems, nonInitializerItems, List.mem_append] at hw
  rcases hw with (((((wr | form) | member) | entry) | bound) | ctor)
  · simp only [Modules.DeclView.writtenTypes, List.mem_append] at wr
    rcases wr with (((((par | gen) | field) | ct) | st) | call)
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp par
      cases eq
      exact signature_sound sig ha
    · obtain ⟨g, hg, eq⟩ := List.mem_map.mp gen
      cases eq
      obtain ⟨mem, kind⟩ := List.mem_filter.mp hg
      exact type_sound (generic_const_ok (generic_ok gens mem) (eq_of_beq kind))
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp field
      cases eq
      exact type_sound (List.all_eq_true.mp fields _ ha)
    · split at ct <;> try contradiction
      rename_i nonempty
      cases List.mem_singleton.mp ct
      split at con
      · exact type_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp con).1).2
      · exact (nonempty (Bool.and_eq_true_iff.mp con).1).elim
    · obtain ⟨⟨i, stmt⟩, hm, inside⟩ := List.mem_flatMap.mp st
      have good := List.all_eq_true.mp stmts stmt (List.of_mem_zip hm).2
      obtain ⟨atoms, rest⟩ := Bool.and_eq_true_iff.mp good
      rcases List.mem_append.mp inside with lit | destr
      · obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp lit
        have ok := List.all_eq_true.mp atoms a ha
        cases a <;> try contradiction
        dsimp only at eq
        split at eq <;> cases eq
        exact literal_sound ok
      · dsimp only at destr
        split at destr <;> try contradiction
        rename_i _ _ _ _ _ _ he
        simp only [he, Bool.and_eq_true, List.isEmpty_iff] at rest
        simp [rest.2] at destr
    · obtain ⟨⟨i, c⟩, hm, inside⟩ := List.mem_flatMap.mp call
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp inside
      cases eq
      have good := List.all_eq_true.mp calls (i, c) hm
      simp only [Bool.and_eq_true] at good
      rcases List.mem_append.mp ha with hb | ht
      · exact args_sound (List.all_eq_true.mp good.1.2 _ hb)
      · exact args_sound (List.all_eq_true.mp good.2 _ ht)
  · obtain ⟨_, h, eq⟩ := List.mem_map.mp form
    cases eq
    obtain ⟨sig, hs, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, found⟩ := List.mem_filterMap.mp hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact signature_sound (formal_ok (generic_ok gens hg) found) ha
  · obtain ⟨x, hx, inside⟩ := List.mem_flatMap.mp member
    obtain ⟨_, hw, eq⟩ := List.mem_map.mp inside
    cases eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact signature_sound (List.all_eq_true.mp members x hx) ha
  · obtain ⟨e, he, inside⟩ := List.mem_flatMap.mp entry
    obtain ⟨_, hw, eq⟩ := List.mem_map.mp inside
    cases eq
    exact args_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2 _ hw)
  · obtain ⟨_, hw, eq⟩ := List.mem_map.mp bound
    cases eq
    cases e : d.bindsTo with
    | none => simp [e] at hw
    | some a =>
      simp only [e, Option.map_some, Option.getD_some] at hw
      simp only [e, Option.all_some, Bool.and_eq_true] at bind
      exact args_sound (List.all_eq_true.mp bind.2 _ hw)
  · obtain ⟨c, hc, eq⟩ := List.mem_map.mp ctor
    cases eq
    have ok := call_shape ds hc
    exact List.forall_mem_cons.mpr ⟨proper (Bool.and_eq_true_iff.mp ok.1).1, items_sound ok.2⟩

theorem raw_token {x : Point} {y : Site} {k a : Nat} {rest : TyW} {w : TyW}
    (h : (pt,s,q,k,a,rest) ∈ rawIn x y w) : WTok.fnArg q k a ∈ w := by
  induction w with
  | nil => contradiction
  | cons t w ih =>
    cases t <;> simp only [rawIn, List.mem_cons] at h ⊢
    all_goals try exact .inr (ih h)
    rcases h with eq | later
    · cases eq
      exact .inl rfl
    · exact .inr (ih later)

theorem raw_origin {k a : Nat} {rest : TyW}
    (h : (pt,s,q,k,a,rest) ∈ rawTokens d) :
    ∃ pt' w s', (pt',w,s') ∈ rawItems d ∧ WTok.fnArg q k a ∈ w := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, mem, eq⟩ := List.mem_map.mp h
  cases eq
  obtain ⟨⟨x,w,y⟩, hw, inside⟩ := List.mem_flatMap.mp (List.of_mem_zip mem).2
  exact ⟨x, w, y, hw, raw_token inside⟩

/-- Separate streams in rawItems reappear concatenated in an application.
The synthetic head of a call or destructuring has no argument role. -/
private def Written (d : DeclView) (q : Modules.Path) (k : Nat) : Prop :=
  ∃ pt w site, (pt,w,site) ∈ rawItems d ∧ WTok.name q k ∈ w

private theorem from_args {xs : List TyW} {k : Nat}
    (mem : WTok.name q k ∈ xs.flatten) (src : ∀ w ∈ xs, (pt,w,s) ∈ rawItems d) :
    Written d q k := by
  obtain ⟨w, hw, inside⟩ := List.mem_flatten.mp mem
  exact ⟨_, w, _, src w hw, inside⟩

private theorem from_header {w : TyW} {k : Nat}
    (hw : (pt,w,s) ∈ d.constHeader) (hit : WTok.name q k ∈ w) :
    Written d q k ∨ ∃ args, d.bindsTo = some (q,args) := by
  simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, List.mem_append] at hw
  rcases hw with ((((b | par) | sigMem) | fld) | con)
  · obtain ⟨⟨a,xs⟩, hm, he⟩ := List.mem_map.mp b
    cases he
    have h : d.bindsTo = some (a,xs) := by simpa using hm
    rcases List.mem_cons.mp hit with head | nested
    · cases head
      exact .inr ⟨_, h⟩
    · left
      apply from_args (pt := none) (s := d.site) nested
      intro w hw
      simp only [rawItems, nonInitializerItems, List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨w, by simpa [h] using hw, rfl⟩))
  · refine .inl ⟨pt, w, s, ?_, hit⟩
    simp only [rawItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append, par, true_or]
  · obtain ⟨⟨site,a,flag⟩, hm, he⟩ := List.mem_map.mp sigMem
    cases he
    simp only [Modules.DeclView.signatureTypeRoots, List.mem_append] at hm
    rcases hm with g | member
    · obtain ⟨sig, hs, ha⟩ := List.mem_flatMap.mp g
      simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at ha
      have eq : d.site = site := by grind
      subst site
      refine .inl ⟨none, _, d.site, ?_, hit⟩
      simp only [rawItems, nonInitializerItems, List.mem_append]
      have hb : a.ty ∈ signatureTypes sig := by
        simp [signatureTypes]
        grind
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr
        ⟨a.ty, List.mem_flatMap.mpr ⟨sig,hs,hb⟩, rfl⟩)))))
    · obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp member
      simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at ha
      have eq : x.site = site := by grind
      subst site
      refine .inl ⟨none, _, x.site, ?_, hit⟩
      simp only [rawItems, nonInitializerItems, List.mem_append]
      have hb : a.ty ∈ signatureTypes x.sig := by
        simp [signatureTypes]
        grind
      exact .inl (.inl (.inl (.inr (List.mem_flatMap.mpr
        ⟨x,hx,List.mem_map.mpr ⟨a.ty,hb,rfl⟩⟩))))
  · refine .inl ⟨pt, w, s, ?_, hit⟩
    simp only [rawItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append, fld, or_true, true_or]
  · refine .inl ⟨pt, w, s, ?_, hit⟩
    simp only [rawItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append, con, or_true, true_or]

private theorem from_call {i j k : Nat} {c : CallW} {xs : List TyW} {head : WTok}
    (hc : (i,c) ∈ d.writtenCalls) (sub : ∀ w ∈ xs, w ∈ c.bare ++ c.targs)
    (pos : j ≠ 0) (hit : (head :: xs.flatten)[j]? = some (.name q k)) : Written d q k := by
  cases j with
  | zero => contradiction
  | succ j =>
    refine from_args (pt := some i) (s := c.site) (List.mem_of_getElem? hit) ?_
    intro w hw
    have listed : (some i,w,c.site) ∈ d.writtenTypes := by
      apply List.mem_append.mpr
      exact .inr (List.mem_flatMap.mpr ⟨(i,c), hc, List.mem_map.mpr ⟨w, sub w hw, rfl⟩⟩)
    simp only [rawItems, nonInitializerItems, List.mem_append, listed, true_or]

private theorem from_root {root j k : Nat} {w : TyW}
    (hw : d.constRoots[root]? = some (pt,w,s)) (hit : w[j]? = some (.name q k))
    (pos : j ≠ 0 ∨ d.isTypeRoot root = true) :
    Written d q k ∨ ∃ args, d.bindsTo = some (q,args) := by
  have hmem := List.mem_of_getElem? hit
  by_cases early : root < d.constHeader.length
  · simp only [Modules.DeclView.constRoots, List.append_assoc] at hw
    rw [List.getElem?_append_left early] at hw
    exact from_header (List.mem_of_getElem? hw) hmem
  -- Const formal types and literal suffixes follow the synthetic heads.
  simp only [Modules.DeclView.constRoots, List.append_assoc (d.constHeader ++ d.applicationRoots)] at hw
  by_cases late : (d.constHeader ++ d.applicationRoots).length ≤ root
  · rw [List.getElem?_append_right late] at hw
    rcases List.mem_append.mp (List.mem_of_getElem? hw) with const | lit
    · have listed : (pt,w,s) ∈ d.writtenTypes := by
        simp only [Modules.DeclView.writtenTypes, List.mem_append, const, or_true, true_or]
      refine .inl ⟨pt,w,s,?_,hmem⟩
      simp only [rawItems, nonInitializerItems, List.mem_append, listed, true_or]
    · obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp lit
      have listed : (pt,w,s) ∈ d.writtenTypes := by
        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
          (List.mem_flatMap.mpr ⟨t, ht, List.mem_append.mpr (.inl inside)⟩))))
      refine .inl ⟨pt,w,s,?_,hmem⟩
      simp only [rawItems, nonInitializerItems, List.mem_append, listed, true_or]
  have before : root < (d.constHeader ++ d.applicationRoots).length := by omega
  rw [List.getElem?_append_left before] at hw
  rw [List.length_append] at late
  have nz : j ≠ 0 := pos.resolve_right (by simp [Modules.DeclView.isTypeRoot, early, late])
  rcases List.mem_append.mp (List.mem_of_getElem? hw) with header | mem
  · exact from_header header hmem
  simp only [Modules.DeclView.applicationRoots, List.mem_append] at mem
  rcases mem with (((ctor | call) | destr) | entry)
  · obtain ⟨c,hc,eq⟩ := List.mem_map.mp ctor
    cases eq
    refine .inl ⟨none, _, c.site, ?_, hmem⟩
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · obtain ⟨⟨i,c⟩,hc,inside⟩ := List.mem_flatMap.mp call
    left
    rcases List.mem_append.mp inside with fn | bare
    · split at fn <;> try contradiction
      cases List.mem_singleton.mp fn
      exact from_call (xs := c.targs) (head := .fnArg c.callee c.targs.length)
        hc (fun _ h => List.mem_append.mpr (.inr h)) nz hit
    · split at bare <;> try contradiction
      cases List.mem_singleton.mp bare
      exact from_call (xs := c.bare) (head := .name c.callee c.bare.length)
        hc (fun _ h => List.mem_append.mpr (.inl h)) nz hit
  · obtain ⟨⟨i,t⟩,ht,inside⟩ := List.mem_flatMap.mp destr
    dsimp only at inside
    split at inside <;> try contradiction
    rename_i a xs _ _ _ _ eq
    cases List.mem_singleton.mp inside
    cases j with
    | zero => contradiction
    | succ j =>
      left
      refine from_args (pt := some i) (s := t.site) (xs := xs) (List.mem_of_getElem? hit) ?_
      intro x hx
      have listed : (some i,x,t.site) ∈ d.writtenTypes := by
        refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
          (List.mem_flatMap.mpr ⟨(i,t),ht,List.mem_append.mpr (.inr ?_)⟩))))
        rw [eq]
        exact List.mem_map.mpr ⟨x,hx,rfl⟩
      simp only [rawItems, nonInitializerItems, List.mem_append, listed, true_or]
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp entry
    cases eq
    cases j with
    | zero => contradiction
    | succ j =>
      left
      refine from_args (pt := none) (s := e.site) (xs := e.qualifier ++ e.targs) (List.mem_of_getElem? hit) ?_
      intro x hx
      simp only [rawItems, nonInitializerItems, List.mem_append]
      exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)))

/-- A type name at a root position other than an application's own head
never misses as an inaccessible qualified path, whatever it names. -/
theorem root_type_names (checks : ModuleReports pr l3 p m) (hf : f ∈ p.recordsOf m)
    (hd : shape d = true) (hp : paths f (p.view f) d = true)
    {root j : Nat} {point : Point} {w : TyW} {site : Site} {a : Modules.Path} {k : Nat}
    (hw : d.constRoots[root]? = some (point, w, site)) (ht : w[j]? = some (WTok.name a k))
    (pos : j ≠ 0 ∨ d.isTypeRoot root = true) :
    lookup (NameScope.of pr l3 p m f d) (typeNameUse a point site) ≠ .error .qualified := by
  simp only [paths, Bool.and_eq_true, and_assoc] at hp
  obtain ⟨raw, bound, _⟩ := hp
  have fmt := hd
  simp only [shape, Bool.and_eq_true, and_assoc] at fmt
  apply noMiss (dom := .typeName) checks hf _ _ rfl
  · rcases from_root (d := d) hw ht pos with ⟨x,ys,z,hy,mem⟩ | ⟨args,hb⟩
    · exact raw_sound hd hy _ mem
    · have ok := fmt.2.2.2.2.2.2.1
      simp only [hb, Option.all_some, Bool.and_eq_true] at ok
      exact proper (Bool.and_eq_true_iff.mp ok.1).1
  · rcases from_root (d := d) hw ht pos with ⟨x,ys,z,hy,mem⟩ | ⟨args,hb⟩
    · have tok := List.all_eq_true.mp raw _ hy
      have role := List.all_eq_true.mp (show tokensCovered f (p.view f) ys = true from tok) _ mem
      exact List.all_eq_true.mp (show roleCovered f (p.view f) (typeNameUse a none default) = true
        from role) .typeName List.mem_cons_self
    · rw [hb] at bound
      exact List.all_eq_true.mp (show roleCovered f (p.view f) (groupUse a none default) = true
        from bound) .typeName List.mem_cons_self

/-- Coverage is independent of the site used in the lookup. -/
private theorem argument_paths (checks : ModuleReports pr l3 p m) (hf : f ∈ p.recordsOf m)
    (hd : shape d = true) (hp : paths f (p.view f) d = true)
    (binding : ∀ a xs, d.bindsTo = some (a,xs) →
      ∃ dst, BindingTarget (NameScope.of pr l3 p m f d) a dst) :
    ArgumentNamesResolved (NameScope.of pr l3 p m f d) := by
  have covered := hp
  simp only [paths, Bool.and_eq_true, and_assoc] at hp
  obtain ⟨raw, _, entries, _⟩ := hp
  have fmt := hd
  simp only [shape, Bool.and_eq_true, and_assoc] at fmt
  refine ⟨binding, ?_, ?_, ?_⟩
  · intro i j point w site a k hw ht pos _
    exact root_type_names checks hf hd covered hw ht pos
  · intro point site a k qual rest ht
    obtain ⟨x,w,z,hw,mem⟩ := raw_origin (d := d) ht
    have tok := List.all_eq_true.mp raw _ hw
    have role := List.all_eq_true.mp (show tokensCovered f (p.view f) w = true from tok) _ mem
    exact callable_noMiss checks hf (raw_sound hd hw _ mem) role
  · intro e he
    have ok := List.all_eq_true.mp fmt.2.2.2.2.2.2.2.1 e he
    have cov := List.all_eq_true.mp entries e he
    exact callable_noMiss checks hf (callable_proper (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2) cov

/-- The occurrence-level const reports are appended after filtering.
When none remain, the filter removed nothing. -/
private theorem binding_clean (h : DeclarationReports sc) : bindingFaults sc sc.d = [] := by
  have clean := h.arguments
  unfold argumentFaults argumentReports at clean
  obtain ⟨coarse, names⟩ := List.append_eq_nil_iff.mp clean
  simp only [names, List.any_nil, Bool.and_false, Bool.not_false] at coarse
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at coarse
  simp only [List.append_eq_nil_iff] at coarse
  exact coarse.1.1.1.1.2

/-! ## Binding targets -/

-- Separate what lookup establishes from the reason an imported
-- interface is present. Expansion has unit formation and each recorded
-- path, whereas the module verdict also has SourceFormat.interfaces.
/-- A reference from record `f` of module `m` names a declaration the
record sees in its own module, or one of the interface record of a
registered module `m` may name. -/
def Located (p : Modules.Program) (m : ModId) (f : FileId) (r : DeclRef) (a : DeclView) : Prop :=
  ∃ n, r = .decl n a.name ∧
    ((n = m ∧ a ∈ Modules.visibleDecls p m f) ∨
      (p.isRegistered n = true ∧ p.mayName m n = true ∧ n ≠ m ∧ a ∈ (p.view n.interfaceFile).decls))

/-- What a record sees in its own module is declared in one of the
module's records. -/
theorem visible_record (hf : f ∈ p.recordsOf m) (mem : d ∈ Modules.visibleDecls p m f) :
    ∃ g ∈ p.recordsOf m, d ∈ (p.view g).decls := by
  unfold Modules.visibleDecls at mem
  split at mem
  · exact ⟨f, hf, mem⟩
  · obtain ⟨⟨g,a⟩, ha, rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,hk,decl⟩ := List.mem_flatMap.mp (List.mem_filter.mp ha).1
    obtain ⟨b,hb,e⟩ := List.mem_map.mp decl
    cases e
    exact ⟨g, hk, hb⟩

private theorem visible_located {name : String}
    (mem : d ∈ Modules.visibleDecls p m f) (eq : d.name = name) :
    Located p m f (.decl m name) d :=
  ⟨m, by rw [eq], .inl ⟨rfl, mem⟩⟩

private theorem lookup_located {name : String} {dom : Domain}
    (reg : p.isRegistered n = true) (allowed : p.mayName m n = true)
    (h : Modules.lookupIn p m f n name dom = some d) :
    Located p m f (.decl n name) d := by
  simp only [Modules.lookupIn] at h
  have test := List.find?_some h
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp test).1
  have mem := List.mem_of_find?_eq_some h
  split at mem
  · rename_i he
    have hn : n = m := eq_of_beq he
    subst n
    exact visible_located mem eq
  · rename_i ne
    exact ⟨n, by rw [eq], .inr ⟨reg, allowed, fun e => ne (by rw [e]; simp), mem⟩⟩

/-- An alias has its home at a registered module. -/
theorem home_registered {n k : ModId} {a : Modules.AliasView} {s : Modules.AliasSlot}
    (home : Modules.aliasHome p n a = some (k, s)) : p.isRegistered k = true := by
  unfold Modules.aliasHome at home
  obtain ⟨_, _, slot⟩ := Option.bind_eq_some_iff.mp home
  try dsimp only at slot
  split at slot
  · rename_i whole
    cases slot
    exact (Bool.and_eq_true_iff.mp whole).2
  split at slot
  · rename_i registered
    cases slot
    exact registered
  obtain ⟨_, _, variant⟩ := Option.bind_eq_some_iff.mp slot
  try dsimp only at variant
  split at variant
  · rename_i registered
    cases variant
    exact registered
  · cases variant

private theorem alias_located {a : Modules.AliasView} {r : DeclRef}
    (h : Modules.aliasTarget p m f a = .target (.decl r d)) : Located p m f r d := by
  have found : ∀ n name ds, p.isRegistered n = true → ¬(!p.mayName m n) = true →
      Modules.aliasDecl p m f n name ds = some d → Located p m f (.decl n name) d := by
    intro n name ds reg allowed hit
    obtain ⟨dom, _, ok⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
    exact lookup_located reg (by simpa using allowed) ok
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals refine found _ _ _ (home_registered (n := m) (a := a) (s := .item) ?_) (by assumption) (by assumption)
  all_goals assumption

/-- A name alone resolves, in any domain, to a declaration its reference
names that is `Located`. -/
theorem name_located {name : String} {r : DeclRef} {dom : Domain}
    (h : Modules.resolveName pr p m f dom name = some (.decl r d)) : Located p m f r d := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      exact alias_located ht
    · contradiction
  · split at h
    · rename_i a ha
      cases h
      have test := List.find?_some ha
      exact visible_located (List.mem_of_find?_eq_some ha)
        (eq_of_beq (Bool.and_eq_true_iff.mp test).1)
    · split at h <;> cases h

/-- A qualified path resolves, in any domain, to a declaration its
reference names that is `Located`. -/
theorem path_located {r : DeclRef} {dom : Domain}
    (h : Modules.resolvePath pr p m f dom q = some (.decl r d)) : Located p m f r d := by
  unfold Modules.resolvePath at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact name_located h
  · split at h <;> try contradiction
    rename_i dest destEq
    split at h <;> try contradiction
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have reg : p.isRegistered dest = true := by
      simp only [Modules.prefixModule, Modules.registeredOr] at destEq
      repeat' split at destEq
      all_goals cases destEq
      all_goals assumption
    exact lookup_located reg (by assumption) ha

theorem resolved_located {r : DeclRef} {a : DeclView}
    (hit : PartTypes.resolved (NameScope.of pr l3 p m f d) q = some (.decl r a)) :
    Located p m f r a := by
  simp only [PartTypes.resolved, NameScope.of] at hit
  split at hit
  · exact name_located hit
  · exact path_located hit

theorem resolved_scope {r : DeclRef} {a : DeclView}
    (present : ∀ n, r = .decl n a.name → p.isRegistered n = true → p.mayName m n = true →
      n ≠ m → a ∈ (p.view n.interfaceFile).decls → n.interfaceFile ∈ p.recordsOf n)
    (hf : f ∈ p.recordsOf m)
    (hit : PartTypes.resolved (NameScope.of pr l3 p m f d) q = some (.decl r a)) :
    ∃ dst, scopeOf (NameScope.of pr l3 p m f d) r a = some dst ∧ r = .decl dst.m a.name := by
  obtain ⟨n, rfl, loc⟩ := resolved_located hit
  obtain ⟨g, hg, hb⟩ : ∃ g ∈ p.recordsOf n, a ∈ (p.view g).decls := by
    rcases loc with ⟨rfl, seen⟩ | ⟨reg, allowed, ne, mem⟩
    · exact visible_record hf seen
    · exact ⟨_, present n rfl reg allowed ne mem, mem⟩
  simp only [scopeOf, NameScope.of, declSource]
  cases he : (p.recordsOf n).find? (fun k => (p.view k).decls.any (fun b => b.name == a.name && decide (b = a))) with
  | none =>
    have yes : (p.view g).decls.any (fun b => b.name == a.name && decide (b = a)) = true :=
      List.any_eq_true.mpr ⟨a,hb,by simp⟩
    have no := List.find?_eq_none.mp he g hg
    simp [yes] at no
  | some k => exact ⟨_,rfl,rfl⟩

theorem declared_scope {r : DeclRef} {a : DeclView}
    (src : SourceFormat p) (hf : f ∈ p.recordsOf m)
    (hit : PartTypes.resolved (NameScope.of pr l3 p m f d) q = some (.decl r a)) :
    ∃ dst, scopeOf (NameScope.of pr l3 p m f d) r a = some dst := by
  have present (n : ModId) (_ : r = .decl n a.name) (reg : p.isRegistered n = true)
      (_ : p.mayName m n = true) (_ : n ≠ m) (mem : a ∈ (p.view n.interfaceFile).decls) :
      n.interfaceFile ∈ p.recordsOf n := by
    have file := src.interfaces n
    have nonempty : (p.view n.interfaceFile).decls.isEmpty = false := by
      cases e : (p.view n.interfaceFile).decls with
      | nil => rw [e] at mem; contradiction
      | cons => rfl
    simpa [interfaceRecorded, reg, nonempty] using file
  obtain ⟨dst, scope, _⟩ := resolved_scope present hf hit
  exact ⟨dst, scope⟩

private theorem local_class {u : NameUse} {l : LocalDecl}
    (found : lookup sc u = .ok (.local l)) (dom : u.domain = .nominal) :
    l ∈ sc.locals ∧ l.cls ∈ u.admits := by
  cases hn : u.path.single? with
  | none =>
    simp only [lookup, hn] at found
    split at found <;> cases found
    rename_i h
    have mem : Found.local l ∈ [Found.local l] := List.mem_cons_self
    rw [← h] at mem
    obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,e⟩ := List.mem_map.mp inside
    contradiction
  | some name =>
    have mem : Found.local l ∈ sc.candidates u := by
      rw [PartTypes.single_nominal dom hn found]
      exact List.mem_cons_self
    simp only [NameScope.candidates, hn] at mem
    obtain ⟨hc,adm⟩ := List.mem_filter.mp mem
    refine ⟨?_, by simpa [Found.cls] using adm⟩
    rcases List.mem_append.mp hc with loc | mod
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp loc
      cases he
      exact (List.mem_filter.mp hb).1
    · unfold moduleCandidates at mod
      have orig := (from_candidates (acc := []) mod).resolve_left (by simp)
      simp [dom] at orig

private theorem local_classes {l : LocalDecl} (h : l ∈ localsOf d) :
    l.cls ≠ .interface ∧ l.cls ≠ .binding := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  cases he : x.sort <;> cases hp : x.pos <;>
    simp [Modules.LocalName.decl, hp, he, localClass]

private theorem prelude_classes {name : String} {c : DeclClass}
    (hc : c ∈ prelClasses pr l3 name) :
    c ≠ .interface := by
  rcases List.mem_append.mp hc with pre | extra
  · obtain ⟨⟨x,dom⟩,_,h⟩ := List.mem_filterMap.mp pre
    cases dom <;> simp at h
    all_goals first | subst c; decide | obtain ⟨_,rfl⟩ := h; decide
  · obtain ⟨⟨x,k⟩,mem,eq⟩ := List.mem_map.mp extra
    have dom := (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
    change k = c at eq
    subst k
    intro h
    subst c
    simp [DeclClass.domain] at dom

private theorem binding_lookup (h : bindingFaults sc sc.d = []) {xs : List TyW}
    (b : sc.d.bindsTo = some (q,xs)) (site : s = (sc.d.sitesAt 0 0 sc.d.site).argument)
    (ok : lookup sc (bindUse q s) ≠ .error .qualified) :
    ∃ x, lookup sc (bindUse q s) = .ok x := by
  cases e : lookup sc (bindUse q s) with
  | ok x => exact ⟨x,rfl⟩
  | error miss =>
    subst s
    simp only [bindingFaults, b, e] at h
    cases miss <;> first | contradiction | exact (ok e).elim

private theorem as_interface {x : Found}
    (h : lookup (NameScope.of pr l3 p m f d) (bindUse q s) = .ok x) :
    ∃ r a, PartTypes.resolved (NameScope.of pr l3 p m f d) q = some (.decl r a) ∧
      a.kind = .interface := by
  cases x with
  | «local» l =>
    obtain ⟨mem,adm⟩ := local_class h rfl
    exact ((local_classes mem).1 (List.mem_singleton.mp adm)).elim
  | target t cls =>
    obtain ⟨res,kind,adm⟩ := PartTypes.target_source rfl h
    have eq : cls = .interface := List.mem_singleton.mp adm
    subst cls
    cases t with
    | decl r a =>
      exact ⟨r,a,res,by cases hk : a.kind <;> simp_all [targetClasses,kindClasses]⟩
    | prelude => exact (prelude_classes kind rfl).elim
    | _ => simp [targetClasses] at kind

theorem interface_lookups {r : DeclRef} {a : DeclView}
    (resolved : PartTypes.resolved sc q = some (.decl r a)) (kind : a.kind = .interface)
    (locals : sc.locals = localsOf sc.d) :
    groupTarget sc none s q = some (.iface r a) ∧
    lookup sc (bindUse q s) = .ok (.target (.decl r a) .interface) := by
  have localFree : ∀ (cs : List DeclClass), (cs = [.interface, .binding] ∨ cs = [.interface]) →
      ∀ pred : LocalDecl → Bool,
      (((sc.locals.filter pred).map Found.local).filter
        (fun x => cs.contains x.cls)) = [] := by
    intro cs allowed pred
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    have h := (List.mem_filter.mp hl).1
    rw [locals] at h
    have hn := local_classes h
    rcases allowed with rfl | rfl <;> simp [Found.cls, hn.1, hn.2]
  have look : lookup sc (groupUse q none s) = .ok (.target (.decl r a) .interface) ∧
      lookup sc (bindUse q s) = .ok (.target (.decl r a) .interface) := by
    cases hs : q.single? with
    | none =>
      simp only [PartTypes.resolved, hs] at resolved
      simp only [lookup, groupUse, bindUse, hs, NameDomain.moduleDomains, List.filterMap_cons,
        List.filterMap_nil, resolved, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        targetClasses, kind, kindClasses]
      exact ⟨rfl,rfl⟩
    | some name =>
      simp only [PartTypes.resolved, hs] at resolved
      simp only [lookup, groupUse, bindUse, hs, show (NameDomain.nominal == .label) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, NameScope.candidates, List.filter_append,
        localFree _ (.inl rfl), localFree _ (.inr rfl),
        List.nil_append, moduleCandidates, NameDomain.moduleDomains, List.filterMap_cons,
        List.filterMap_nil, resolved, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        targetClasses, kind, kindClasses]
      exact ⟨rfl,rfl⟩
  refine ⟨?_, look.2⟩
  simp only [groupTarget, look.1, kind]
  rfl

/-- Once a group lookup selects an interface, restricting the role to
interfaces keeps that very declaration. -/
theorem binding_interface {r : DeclRef} {a : DeclView}
    (locals : sc.locals = localsOf sc.d)
    (group : groupTarget sc none s q = some (.iface r a)) :
    lookup sc (bindUse q s) = .ok (.target (.decl r a) .interface) := by
  unfold groupTarget at group
  split at group
  next ref decl cls found =>
    split at group
    · cases group
    split at group
    next kind =>
      have eq : decl.kind = .interface := by
        cases k : decl.kind <;> first | rfl | (rw [k] at kind; contradiction)
      have selected := (interface_lookups (s := s) (q := q)
        (PartTypes.target_source rfl found).1 eq locals).2
      cases group
      exact selected
    · contradiction
  · contradiction

theorem names (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (mem : (f,d) ∈ moduleDecls p m) :
    ArgumentNamesResolved (NameScope.of pr l3 p m f d) := by
  obtain ⟨g,hg,hd⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp hd
  cases eq
  have fmt := src.shape f d ha
  have pathsOK := src.paths f d ha
  apply argument_paths checks hg fmt pathsOK
  intro path xs h
  change d.bindsTo = some (path,xs) at h
  let site := (d.sitesAt 0 0 d.site).argument
  have good : Proper path := by
    simp only [shape, Bool.and_eq_true, and_assoc] at fmt
    have ok := fmt.2.2.2.2.2.2.1
    simp only [h, Option.all_some, Bool.and_eq_true] at ok
    exact proper (Bool.and_eq_true_iff.mp ok.1).1
  have cov : covered f (p.view f) .typeName path = true := by
    simp only [paths, Bool.and_eq_true, and_assoc] at pathsOK
    have cov := pathsOK.2.1
    rw [h] at cov
    exact List.all_eq_true.mp (show roleCovered f (p.view f) (groupUse path none default) = true
      from cov) .typeName List.mem_cons_self
  obtain ⟨x,hx⟩ := binding_lookup (sc := NameScope.of pr l3 p m f d)
    (binding_clean (checks.declarations f d mem)) h
    (s := site) rfl (noMiss (u := bindUse path site) checks hg good cov rfl)
  obtain ⟨r,i,res,kind⟩ := as_interface hx
  obtain ⟨dst,scope⟩ := declared_scope src hg res
  exact ⟨dst,r,i,(interface_lookups res kind rfl).1,scope⟩

/-! ## Constructor lookups -/

/-- Qualified heads remain part of the path check even though expansion
only sees their actual arguments. -/
theorem call_covered {c : CallW} (hp : paths f (p.view f) d = true)
    (hc : c ∈ d.initializerCalls) : covered f (p.view f) .typeName c.callee = true := by
  simp only [paths, Bool.and_eq_true, and_assoc] at hp
  let w := WTok.name c.callee c.bare.length :: c.bare.flatten
  have hw : (none,w,c.site) ∈ rawItems d :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have tok := List.all_eq_true.mp hp.1 _ hw
  have role := List.all_eq_true.mp (show tokensCovered f (p.view f) w = true from tok)
    _ List.mem_cons_self
  exact List.all_eq_true.mp (show roleCovered f (p.view f) (typeNameUse c.callee none default) = true
    from role) .typeName List.mem_cons_self

/-- The lookup result is independent of the span. A failed lookup
gets its diagnostic site when `missRejection` builds the report. -/
private theorem typeCallee_site (sc : NameScope) (c : CallW) :
    typeCallee sc none c.callee c.member c.site =
      typeCallee sc none c.callee c.member sc.d.site := by
  rfl

theorem initializers (src : SourceFormat p) (checks : ModuleReports pr l3 p m)
    (once : Modules.InventoryOnce p m) (mem : (f,d) ∈ moduleDecls p m) :
    InitializersResolved (NameScope.of pr l3 p m f d) := by
  obtain ⟨g,hg,hd⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp hd
  cases eq
  have fmt := src.shape f d ha
  intro c hc
  change c ∈ d.initializerCalls at hc
  let sc := NameScope.of pr l3 p m f d
  let cx := TCtx.of sc (Inventory.ofProgram pr l3 p)
  obtain ⟨id, v, _, _, found, _, _, _⟩ := initializer_value (c := c) checks once mem fmt (call_token hc)
  have spelling : isTypeSpelling (c.callee.comps.getLast?.getD "") = true :=
    (Bool.and_eq_true_iff.mp (call_shape fmt hc).1).2
  refine ⟨id, v, ?_⟩
  have selected : typeCallee cx.sc none c.callee c.member c.site = .ok (some (.construct id v)) :=
    (typeCallee_site sc c).trans found
  change (Id.run ((resolveCallee cx none c).run {})).1 = _
  simp only [resolveCallee, spelling, Bool.or_true, ↓reduceIte, selected]
  rfl

/-- The one interface record of a module other than the bundle's. -/
theorem interface_file {q : Modules.Program} {n : ModId} {f : FileId} (hb : q.isBundleModule n = false)
    (hf : f ∈ q.recordsOf n) (hi : Modules.isInterface f = true) : f = n.interfaceFile := by
  unfold Modules.Program.recordsOf at hf
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf
  rcases List.mem_append.mp hf with hf | hf
  · split at hf
    · exact List.mem_singleton.mp hf
    · cases hf
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
    have e : s = "module.wfm" := by simpa [Modules.isInterface] using hi
    subst e
    rfl

theorem insertBy_mem {α : Type} {lt : α → α → Bool} {x y : α} {ys : List α}
    (h : y ∈ Modules.insertBy lt x ys) : y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simpa [Modules.insertBy] using h
  | cons z zs ih =>
    simp only [Modules.insertBy] at h
    split at h
    · rcases List.mem_cons.mp h with e | e
      · exact .inr (by rw [e]; exact List.mem_cons_self)
      · rcases ih e with e' | e'
        · exact .inl e'
        · exact .inr (List.mem_cons_of_mem _ e')
    · rcases List.mem_cons.mp h with e | e
      · exact .inl e
      · exact .inr e

theorem sortBy_mem {α : Type} {lt : α → α → Bool} {l : List α} {y : α}
    (h : y ∈ Modules.sortBy lt l) : y ∈ l := by
  induction l with
  | nil => simp [Modules.sortBy] at h
  | cons z zs ih =>
    simp only [Modules.sortBy, List.foldr_cons] at h
    rcases insertBy_mem h with e | e
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih e)

/-- An interface record among a module's records is its first. -/
theorem first_interface {dir : Modules.DirId} {names : List String} {g : FileId}
    (hg : g ∈ (if names.contains "module.wfm" then [((dir, "module.wfm") : FileId)] else []) ++
      (Modules.sortBy (fun a b => decide (a < b)) (names.filter (·.endsWith ".wf"))).map (dir, ·))
    (hi : g.2 = "module.wfm") :
    g = (dir, "module.wfm") ∧ names.contains "module.wfm" = true := by
  rcases List.mem_append.mp hg with h | h
  · split at h
    · rename_i hc
      exact ⟨List.mem_singleton.mp h, hc⟩
    · simp at h
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    subst e
    simp only at hi
    subst hi
    have mem := (List.mem_filter.mp (sortBy_mem hx)).1
    exact ⟨rfl, by simpa using mem⟩

theorem interface_head {k : ModId} {g : FileId} (nb : p.isBundleModule k = false)
    (hg : g ∈ p.recordsOf k) (hi : Modules.isInterface g = true) :
    g = k.interfaceFile ∧ ∃ rest, p.recordsOf k = k.interfaceFile :: rest := by
  unfold Modules.Program.recordsOf at hg ⊢
  rw [ite_eq_right (show ¬(p.isBundleModule k = true) by simp [nb])] at hg ⊢
  have hi' : g.2 = "module.wfm" := eq_of_beq hi
  obtain ⟨e, hc⟩ := first_interface hg hi'
  refine ⟨e, ?_⟩
  dsimp only
  rw [ite_eq_left hc]
  exact ⟨_, rfl⟩

end Kernel.L3.Resolution

namespace Kernel

/-- Piece 11, part 4c. Piece 10 supplies the uniqueness of local
declarations used to identify the item evaluated by CONST-2. -/
theorem moduleResolutionSources_of_inventory (once : InventoryConditionsGiveOnce) :
    ModuleResolutionSources := by
  intro pr l3 sel p u passed reports m hm f d mem
  have checks := (reports m hm).2
  exact ⟨L3.Resolution.initializers passed.source checks (once pr l3 p m checks.inventory) mem,
    L3.Resolution.names passed.source checks mem⟩

end Kernel
