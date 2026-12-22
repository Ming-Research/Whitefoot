import Whitefoot.TypeProof.ExpansionReads
import Whitefoot.TypeProof.FullTypes

/-! # The complete reader on a module's restricted input (#1561)

`FullArguments.read` is the fuel-free relation `Expands`
(`FullArguments.reads`), which carries over between a scope and its reading
in the other program (`ReadPair`) token by token, since every token a kept
declaration writes is covered in its record. The types a kept declaration
writes and its bindings' applications then read alike too. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclRef DeclView Generic Site TyW WTok CallW)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

theorem scope_binding {sc bsc : NameScope} {r : DeclRef} {b : DeclView} (loc : Kernel.scopeOf sc r b = some bsc) :
    bsc.d = b := by
  obtain ⟨⟨n, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  rfl

theorem takes_onto (q : Modules.Program) (sc : NameScope) (t : FnArgTarget) :
    t.takesArguments (onto q sc) = t.takesArguments sc := by
  cases t <;> rfl

/-- The function argument a written stream holds after its head names
tokens of the stream. -/
theorem fnArgument_sub {n a : Nat} {rest : Modules.TyW} {qualifier items : List Modules.TyW}
    {tail : Modules.TyW} (h : fnArgumentItems n a rest = some (qualifier, items, tail)) :
    ∀ w ∈ items, ∀ t ∈ w, t ∈ rest := by
  unfold fnArgumentItems at h
  cases ht : takeItems (rest.length + 1) (a + n) rest with
  | none => rw [ht] at h; first | cases h | simp at h
  | some x =>
    obtain ⟨its, tl⟩ := x
    rw [ht] at h
    have e : (its.take a, its.drop a, tl) = (qualifier, items, tail) := Option.some.inj h
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, rfl, _⟩ := e
    intro w hw t htw
    exact (take_sub _ _ _ ht).2 w (List.mem_of_mem_drop hw) t htw

/-- A kept binding's entries are covered in its record. -/
theorem entry_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ w ∈ sc.d.entries.map entryItem, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := by
  have hp := kept_paths fmt h
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  have entries := hp.1.1.1.1.1.1.2
  have items := kept_items fmt h
  intro w hw t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  unfold entryItem at ht
  split at ht
  · unfold entryStream at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tok_fnArg (List.all_eq_true.mp entries e he)
    · obtain ⟨v, hv, htv⟩ := List.mem_flatten.mp ht
      have mem : ((none : Point), v, e.site) ∈ rawItems sc.d :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)))
      exact items _ _ _ mem t htv
  · cases ht

/-! ## A scope and its reading in the restricted program -/

/-- `z` is `o` or `o` read in program `q`. -/
def Near (q : Modules.Program) (o z : NameScope) : Prop := z = o ∨ z = onto q o

section Near
variable {q : Modules.Program} {o z : NameScope}

theorem Near.d (h : Near q o z) : z.d = o.d := by rcases h with rfl | rfl <;> rfl
theorem Near.f (h : Near q o z) : z.f = o.f := by rcases h with rfl | rfl <;> rfl

theorem Near.eq {α : Type} (F : NameScope → α) (h : Near q o z) (hF : F (onto q o) = F o) :
    F z = F o := by
  rcases h with rfl | rfl
  · rfl
  · exact hF

theorem Near.cov (h : Near q o z) {w : TyW} (c : ∀ t ∈ w, TokCov z.f (p.view z.f) t) :
    ∀ t ∈ w, TokCov o.f (p.view o.f) t := by
  rw [← h.f]
  exact c

theorem Near.takes (h : Near q o z) (t : FnArgTarget) : t.takesArguments z = t.takesArguments o :=
  h.eq (fun s => t.takesArguments s) (takes_onto q o t)

end Near

/-- Two readings of one kept scope. -/
def ReadPair (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (x y : NameScope) : Prop :=
  ∃ o, Kept pr l3 p m o ∧ Near (read p m).program o x ∧ Near (read p m).program o y

theorem ReadPair.symm {x y : NameScope} (h : ReadPair pr l3 p m x y) : ReadPair pr l3 p m y x :=
  let ⟨o, k, a, b⟩ := h
  ⟨o, k, b, a⟩

section Readers
variable {o z : NameScope}

theorem Near.scope (ko : Kept pr l3 p m o) (h : Near (read p m).program o z) {r : DeclRef} {b : DeclView}
    (reach : Reached p m r b) {bz : NameScope} (hz : Kernel.scopeOf z r b = some bz) :
    ∃ bo, Kernel.scopeOf o r b = some bo ∧ Kept pr l3 p m bo ∧ Near (read p m).program bo bz := by
  rcases h with rfl | rfl
  · exact ⟨bz, hz, reach.kept ko.prog hz, .inl rfl⟩
  · rw [scopeOf_onto ko.p_eq reach] at hz
    obtain ⟨bo, hb, rfl⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨bo, hb, reach.kept ko.prog hb, .inr rfl⟩

theorem Near.scopeTo (ko : Kept pr l3 p m o) (h : Near (read p m).program o z) {r : DeclRef}
    {b : DeclView} (reach : Reached p m r b) {bo : NameScope} (ho : Kernel.scopeOf o r b = some bo) :
    ∃ bz, Kernel.scopeOf z r b = some bz ∧ Near (read p m).program bo bz := by
  rcases h with rfl | rfl
  · exact ⟨bo, ho, .inl rfl⟩
  · refine ⟨onto (read p m).program bo, ?_, .inr rfl⟩
    simp [scopeOf_onto ko.p_eq reach, ho]

variable (look : Lookups pr l3 p m)
include look

theorem near_group (ko : Kept pr l3 p m o) (h : Near (read p m).program o z) {pt : Point}
    {site : Site} {q : Modules.Path}
    (cov : SourceRecord.roleCovered o.f (p.view o.f) (groupUse q pt site) = true) :
    groupTarget z pt site q = groupTarget o pt site q :=
  h.eq (fun s => groupTarget s pt site q) (groupTarget_onto look ko cov)

theorem near_intro (ko : Kept pr l3 p m o) (h : Near (read p m).program o z) {r : DeclRef}
    {items : List TyW} : introductionOf z r items = introductionOf o r items :=
  h.eq (fun s => introductionOf s r items) (introductionOf_onto look ko r items)

theorem forwards_onto (ko : Kept pr l3 p m o) (gi : Nat) (g : Generic) :
    forwards (onto (read p m).program o) gi g = forwards o gi g := by
  simp only [forwards, fnBinders_onto look ko, onto_d]

theorem near_fwd (ko : Kept pr l3 p m o) (h : Near (read p m).program o z) (gi : Nat) (g : Generic) :
    forwards z gi g = forwards o gi g :=
  h.eq (fun s => forwards s gi g) (forwards_onto look ko gi g)

theorem near_const (ko : Kept pr l3 p m o) (h : Near (read p m).program o z) {pt : Point}
    {site : Site} {c : Modules.ConstW} : elabConst z pt site c = elabConst o pt site c :=
  h.eq (fun s => elabConst s pt site c) (const_onto look ko pt site c)

theorem near_shape (fmt : SourceFormat p) (ko : Kept pr l3 p m o) (h : Near (read p m).program o z)
    {pt : Point} {site : Site} {w : TyW} (cov : ∀ t ∈ w, TokCov o.f (p.view o.f) t) :
    shapeTy z pt site w = shapeTy o pt site w :=
  h.eq (fun s => shapeTy s pt site w) (shape_onto look fmt ko pt site cov)

theorem near_fn (fmt : SourceFormat p) (sp : Supply p m) (ko : Kept pr l3 p m o)
    (h : Near (read p m).program o z) {q : Modules.Path}
    (cov : SourceRecord.roleCovered o.f (p.view o.f) (fnArgNameUse q none default) = true)
    {pt : Point} {site : Site} {qualifier : List TyW} :
    fnArgTarget z q pt site qualifier = fnArgTarget o q pt site qualifier :=
  h.eq (fun s => fnArgTarget s q pt site qualifier) (fnArgTarget_onto look fmt sp ko cov pt site qualifier)

end Readers

/-! ## A binding's receiving interface -/

theorem target_twin (look : Lookups pr l3 p m) (fmt : SourceFormat p) {o x y : NameScope}
    (ko : Kept pr l3 p m o) {target : Modules.Path} {items : List TyW}
    (hb : o.d.bindsTo = some (target, items)) (nx : Near (read p m).program o x)
    (ny : Near (read p m).program o y) {dst : NameScope} (ht : BindingTarget x target dst) :
    ∃ dst', BindingTarget y target dst' ∧ dst'.d = dst.d := by
  obtain ⟨r, i, hg, hs⟩ := ht
  have gc : SourceRecord.roleCovered o.f (p.view o.f)
      (groupUse target none (o.d.sitesAt 0 0 o.d.site).argument) = true :=
    nominal_covered rfl rfl rfl (kept_args fmt ko hb).2
  rw [nx.d] at hg
  have go : groupTarget o none (o.d.sitesAt 0 0 o.d.site).argument target = some (.iface r i) := by
    rw [← near_group look ko nx gc]
    exact hg
  have reach := groupTarget_iface look ko gc go
  obtain ⟨d0, hd0, _, nd⟩ := nx.scope ko reach hs
  obtain ⟨d', hd', nd'⟩ := ny.scopeTo ko reach hd0
  refine ⟨d', ⟨r, i, ?_, hd'⟩, nd'.d.trans nd.d.symm⟩
  rw [ny.d, near_group look ko ny gc]
  exact go

/-! ## Member paths -/

theorem qualifier_eq {q g : Modules.Path} (h : q.memberQualifier? = some g) :
    g = { q with comps := q.comps.dropLast } := by
  unfold Modules.Path.memberQualifier? at h
  split at h
  · cases h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h

theorem group_qualifier {sc : NameScope} {q : Modules.Path} {pt : Point} {site : Site}
    {t : GroupTarget} (h : fnArgGroup sc q pt site = some t) :
    q.memberQualifier? = some { q with comps := q.comps.dropLast } := by
  unfold fnArgGroup at h
  cases hq : q.memberQualifier? with
  | none => rw [hq] at h; cases h
  | some g => rw [qualifier_eq hq]

/-- The group of a member path is covered when the path is. -/
theorem member_tok {f : FileId} {r : Modules.RecordView} {q g : Modules.Path} {k a : Nat}
    (cov : TokCov f r (.fnArg q k a)) (hq : q.memberQualifier? = some g) : TokCov f r (.name g 0) := by
  have c2 := member_group hq (fnArg_tok cov) none default
  have c3 : SourceRecord.roleCovered f r (typeNameUse g none default) = true :=
    nominal_covered rfl rfl rfl c2
  simpa only [TokCov, SourceRecord.tokensCovered, List.all_cons, List.all_nil, Bool.and_true] using c3

/-! ## Expansion in twin scopes -/

theorem expands_twin (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    {x : NameScope} {pt : Point} {site : Site} {ws : List TyW} {xs : List Argument}
    (h : Expands x pt site ws xs) :
    ∀ y, ReadPair pr l3 p m x y → (∀ w ∈ ws, ∀ t ∈ w, TokCov x.f (p.view x.f) t) →
      Expands y pt site ws xs := by
  induction h with
  | nil sc pt site => intro y _ _; exact .nil _ _ _
  | append sc pt site w ws ys zs _ _ ih1 ih2 =>
    intro y tw cov
    exact .append _ _ _ _ _ _ _
      (ih1 y tw fun v hv => cov v (by rw [List.mem_singleton.mp hv]; exact List.mem_cons_self))
      (ih2 y tw fun v hv => cov v (List.mem_cons_of_mem _ hv))
  | const sc pt site c a he =>
    intro y tw _
    obtain ⟨o, ko, nx, ny⟩ := tw
    refine .const _ _ _ _ _ ?_
    rw [near_const look ko ny, ← near_const look ko nx]
    exact he
  | atom sc pt site w t a hg he hne hpart =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have cw := nx.cov (cov w List.mem_cons_self)
    refine .atom _ _ _ _ _ _ ?_ ?_ hne hpart
    · intro q n rest hw
      subst hw
      have gc := group_tok (cw _ List.mem_cons_self) pt site
      rw [near_group look ko ny gc, ← near_group look ko nx gc]
      exact hg q n rest rfl
    · rw [near_shape look fmt ko ny cw, ← near_shape look fmt ko nx cw]
      exact he
  | nominal sc pt site q n rest items d ts cs fs args hg ht he _ ih =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have cw := nx.cov (cov _ List.mem_cons_self)
    have gc := group_tok (cw _ List.mem_cons_self) pt site
    have sub := (take_sub _ _ _ ht).2
    refine .nominal _ _ _ _ _ _ _ d ts cs fs _ ?_ ht ?_ (ih y ⟨o, ko, nx, ny⟩ ?_)
    · rw [near_group look ko ny gc, ← near_group look ko nx gc]
      exact hg
    · rw [near_shape look fmt ko ny cw, ← near_shape look fmt ko nx cw]
      exact he
    · intro v hv t ht'
      exact cov _ List.mem_cons_self t (List.mem_cons_of_mem _ (sub v hv t ht'))
  | formal sc pt site q a rest qualifier j ht hf =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have cw := nx.cov (cov _ List.mem_cons_self)
    have fc := fnArg_tok (cw _ List.mem_cons_self)
    refine .formal _ _ _ _ _ _ _ _ ht ?_
    rw [near_fn look fmt sp ko ny fc, ← near_fn look fmt sp ko nx fc]
    exact hf
  | function sc pt site q n rest items target r args hf hr htk ht _ ih =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have cw := nx.cov (cov _ List.mem_cons_self)
    have fc := fnArg_tok (cw _ List.mem_cons_self)
    have sub := (take_sub _ _ _ ht).2
    refine .function _ _ _ _ _ _ _ _ _ _ ?_ hr ?_ ht (ih y ⟨o, ko, nx, ny⟩ ?_)
    · rw [near_fn look fmt sp ko ny fc, ← near_fn look fmt sp ko nx fc]
      exact hf
    · rw [ny.takes, ← nx.takes]
      exact htk
    · intro v hv t ht'
      exact cov _ List.mem_cons_self t (List.mem_cons_of_mem _ (sub v hv t ht'))
  | boundMember sc pt site q r b j src args selected hf hs _ hm hk ih =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have tok := cov _ List.mem_cons_self _ List.mem_cons_self
    have fc := fnArg_tok (nx.cov (cov _ List.mem_cons_self) _ List.mem_cons_self)
    have hfo : fnArgTarget o q pt site = .ok (.member r b j) := by
      rw [← near_fn look fmt sp ko nx fc]
      exact hf
    have grp : fnArgGroup o q pt site = some (.binding r b) := fnArgTarget_origin hfo
    have reach := fnArgGroup_reached look ko fc grp
    obtain ⟨so, hso, _, _⟩ := nx.scope ko reach hs
    obtain ⟨sy, hsy, _⟩ := ny.scopeTo ko reach hso
    refine .boundMember _ _ _ _ _ _ _ _ _ _ ?_ hsy (ih y ⟨o, ko, nx, ny⟩ ?_) hm hk
    · rw [near_fn look fmt sp ko ny fc]
      exact hfo
    · intro v hv t ht
      rw [List.mem_singleton.mp hv] at ht
      rw [List.mem_singleton.mp ht]
      exact member_tok tok (group_qualifier grp)
  | binding sc pt site q r b bsc target items dst args entries hg hs hb ht _ hk hm _ ihx ihe =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have cw := nx.cov (cov _ List.mem_cons_self)
    have gc := group_tok (cw _ List.mem_cons_self) pt site
    have go : groupTarget o pt site q = some (.binding r b) := by
      rw [← near_group look ko nx gc]
      exact hg
    have reach := groupTarget_binding look ko gc go
    obtain ⟨bo, hbo, kbo, nb⟩ := nx.scope ko reach hs
    obtain ⟨by', hby, nb'⟩ := ny.scopeTo ko reach hbo
    have bd : bo.d = b := scope_binding hbo
    have hb' : bo.d.bindsTo = some (target, items) := by rw [bd]; exact hb
    have tb : ReadPair pr l3 p m bsc by' := ⟨bo, kbo, nb, nb'⟩
    obtain ⟨dst', ht', dd⟩ := target_twin look fmt kbo hb' nb nb' ht
    refine .binding _ _ _ _ _ _ _ _ _ _ _ _ ?_ hby hb ht' (ihx _ tb ?_) (by rw [dd]; exact hk)
      (by rw [dd]; exact hm) (ihe _ tb ?_)
    · rw [near_group look ko ny gc]
      exact go
    · intro v hv t ht''
      rw [nb.f]
      exact tokCov_of ((kept_args fmt kbo hb').1 v hv) t ht''
    · intro v hv t ht''
      rw [nb.f]
      exact entry_cov fmt kbo v (by rw [bd]; exact hv) t ht''
  | group sc pt site q n rest items r d gi g hg ht hi =>
    intro y tw cov
    obtain ⟨o, ko, nx, ny⟩ := tw
    have cw := nx.cov (cov _ List.mem_cons_self)
    have gc := group_tok (cw _ List.mem_cons_self) pt site
    have e1 : forwards y gi g = forwards sc gi g :=
      (near_fwd look ko ny gi g).trans (near_fwd look ko nx gi g).symm
    rw [← e1]
    refine .group _ _ _ _ _ _ _ r d _ _ ?_ ht ?_
    · rw [near_group look ko ny gc, ← near_group look ko nx gc]
      exact hg
    · rw [near_intro look ko ny, ← near_intro look ko nx]
      exact hi

/-- The full argument reader reads covered streams alike in twin scopes. -/
theorem read_twin (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    {x y : NameScope} (tw : ReadPair pr l3 p m x y) {pt : Point} {site : Site} {ws : List TyW}
    (cov : ∀ w ∈ ws, ∀ t ∈ w, TokCov x.f (p.view x.f) t) :
    FullArguments.read x pt site ws = FullArguments.read y pt site ws := by
  have covy : ∀ w ∈ ws, ∀ t ∈ w, TokCov y.f (p.view y.f) t := by
    obtain ⟨o, _, nx, ny⟩ := tw
    rw [ny.f]
    rw [nx.f] at cov
    exact cov
  cases hy : FullArguments.read y pt site ws with
  | none =>
    cases hx : FullArguments.read x pt site ws with
    | none => rfl
    | some xs =>
      have ex := (FullArguments.reads.exactly x pt site ws xs).mp hx
      have ey := expands_twin look fmt sp ex y tw cov
      rw [(FullArguments.reads.exactly y pt site ws xs).mpr ey] at hy
      cases hy
  | some ys =>
    have ey := (FullArguments.reads.exactly y pt site ws ys).mp hy
    exact (FullArguments.reads.exactly x pt site ws ys).mpr (expands_twin look fmt sp ey x tw.symm covy)

theorem read_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {o : NameScope}
    (ko : Kept pr l3 p m o) {pt : Point} {site : Site} {ws : List TyW}
    (cov : ∀ w ∈ ws, ∀ t ∈ w, TokCov o.f (p.view o.f) t) :
    FullArguments.read (onto (read p m).program o) pt site ws = FullArguments.read o pt site ws :=
  read_twin look fmt sp ⟨o, ko, .inr rfl, .inl rfl⟩ cov

/-! ## Written types and binding applications -/

section Types
variable (look : Lookups pr l3 p m)
include look

theorem referentItems_onto {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point) (s : Site)
    {t : TyW} (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    referentItems (onto (read p m).program sc) pt s t = referentItems sc pt s t := by
  cases t with
  | nil => rfl
  | cons tok rest =>
    cases tok with
    | name q n =>
      simp only [referentItems, lookup_onto look h (name_covered (cov _ List.mem_cons_self) pt s)]
    | _ => rfl

theorem referentItems_cov {sc : NameScope} {pt : Point} {s : Site} {t : TyW}
    {f : FileId} {r : Modules.RecordView} (cov : ∀ x ∈ t, TokCov f r x) :
    ∀ w ∈ referentItems sc pt s t, ∀ x ∈ w, TokCov f r x := by
  have whole : ∀ w ∈ [t], ∀ x ∈ w, TokCov f r x := by
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact cov
  cases t with
  | nil => exact whole
  | cons tok rest =>
    cases tok with
    | run =>
      intro w hw
      rw [List.mem_singleton.mp hw]
      exact fun x hx => cov x (List.mem_cons_of_mem _ hx)
    | name q n =>
      simp only [referentItems]
      split
      · split
        · rename_i items take
          exact fun w hw x hx => cov x (List.mem_cons_of_mem _ ((take_sub _ _ _ take).2 w hw x hx))
        · exact whole
      · exact whole
    | _ => exact whole

theorem readTy_onto (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    (pt : Point) (s : Site) {t : TyW} (shape : Ty) (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    readTy (onto (read p m).program sc) pt s t shape = readTy sc pt s t shape := by
  have single {w : TyW} (c : ∀ x ∈ w, TokCov sc.f (p.view sc.f) x) :
      FullArguments.read (onto (read p m).program sc) pt s [w] = FullArguments.read sc pt s [w] :=
    read_onto look fmt sp h (by intro v hv; rw [List.mem_singleton.mp hv]; exact c)
  have inner {w : TyW} (c : ∀ x ∈ w, TokCov sc.f (p.view sc.f) x) :
      FullArguments.read (onto (read p m).program sc) pt s
          (referentItems (onto (read p m).program sc) pt s w) =
        FullArguments.read sc pt s (referentItems sc pt s w) := by
    rw [referentItems_onto look h pt s c]
    exact read_onto look fmt sp h (referentItems_cov c)
  induction t generalizing shape with
  | nil => cases shape <;> simp only [readTy, single cov, inner cov]
  | cons tok rest ih =>
    have more := fun e => ih e fun x hx => cov x (List.mem_cons_of_mem _ hx)
    cases tok <;> cases shape <;> simp only [readTy, single cov, inner cov, more]

theorem ty_onto (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    (s : Modules.Site) {t : Modules.TyW} (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    elabTy (onto (read p m).program sc) pt s t = elabTy sc pt s t := by
  simp only [elabTy, shape_onto look fmt h pt s cov, readTy_onto look fmt sp h pt s _ cov]

theorem tyOr_onto (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    {t : Modules.TyW} (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    elabTy! (onto (read p m).program sc) pt t = elabTy! sc pt t := by
  unfold elabTy!
  rw [ty_onto look fmt sp h pt default cov]

/-- A kept binding's interface application. -/
theorem application_onto (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope} (h : Kept pr l3 p m sc) :
    bindingApplication (onto (read p m).program sc) sc.d = bindingApplication sc sc.d := by
  unfold bindingApplication
  cases hb : sc.d.bindsTo with
  | none => rfl
  | some x =>
    obtain ⟨target, items⟩ := x
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [read_onto look fmt sp h fun w hw => tokCov_of ((kept_args fmt h hb).1 w hw)]

/-- The types a kept declaration writes. -/
theorem scopes_types (fmt : SourceFormat p) (sp : Supply p m) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    ∀ pt w s, (pt, w, s) ∈ rawItems d →
      elabTy (NameScope.of pr l3 (read p m).program n f d) pt s w = elabTy (NameScope.of pr l3 p n f d) pt s w :=
  fun pt w s hx => ty_onto look fmt sp (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ pt s
    (kept_items fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ pt w s hx)

/-- The fields of a kept declaration. -/
theorem scopes_fields (fmt : SourceFormat p) (sp : Supply p m) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    ∀ fl ∈ d.fields, elabTy! (NameScope.of pr l3 (read p m).program n f d) none fl.ty =
      elabTy! (NameScope.of pr l3 p n f d) none fl.ty := by
  intro fl hf
  have mem : ((none : Point), fl.ty, fl.site) ∈ rawItems d :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨fl, hf, rfl⟩)))))))))
  exact tyOr_onto look fmt sp (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ none
    (kept_items fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ _ _ _ mem)

end Types

end Kernel.L3.ModuleInput
