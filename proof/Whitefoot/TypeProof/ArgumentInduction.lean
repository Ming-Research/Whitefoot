module

public import Whitefoot.TypeProof.ArgumentCallables
public import Whitefoot.TypeProof.BindingApplications

/-! # Expansion in the declaring scope of every binding

The induction is on references. At each reference we quantify over the
actual records in its module, so no uniqueness of an arbitrary file
or equality of declarations with the same spelling is required. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (BoundUnit DeclRef DeclView ModId FileId Site TyW WTok Params)

variable {u : BoundUnit} {pr : Params} {l3 : L3Params} {p : Modules.Program} {sc : NameScope}
  {r : DeclRef} {b : DeclView} {pt : Point} {s : Site} {q : Modules.Path} {ws : List TyW}

/-- Lists consumed in the construction of the binding itself. Other
written types in the declaration can use the completed induction. -/
def BindingList (d : DeclView) (s : Site) (ws : List TyW) : Prop :=
  (s = d.site ∧ ∃ target, d.bindsTo = some (target, ws)) ∨
    ∃ e ∈ d.entries, s = e.site ∧ ws = e.targs

theorem BindingList.written {d : DeclView} (l : BindingList d s ws) {w : TyW}
    (mem : w ∈ ws) : (none, w, s) ∈ nonInitializerItems d := by
  rcases l with ⟨rfl, target, app⟩ | ⟨e, he, rfl, rfl⟩
  · exact List.mem_append_right _ (List.mem_map.mpr
      ⟨w, by simpa [app] using mem, rfl⟩)
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e, he, List.mem_map.mpr ⟨w, List.mem_append_right _ mem, rfl⟩⟩))

theorem BindingList.complete {d : DeclView} (l : BindingList d s ws)
    (shape : SourceRecord.shape d = true) : ∀ w ∈ ws, SourceRecord.arguments 1 w = true := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  obtain ⟨_, _, _, _, _, _, header, entries, _, _⟩ := shape
  rcases l with ⟨_, target, app⟩ | ⟨e, he, _, rfl⟩
  · rw [app] at header
    have ok : (SourceRecord.typePath target && SourceRecord.items ws) = true := header
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  · have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2
    exact fun w hw => List.all_eq_true.mp ok w (List.mem_append_right _ hw)

/-- A token may use the binding named at this point and site. No other
part of the binding's record is inserted into the caller's token stream. -/
def CanEnter (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∀ q, WTok.name q 0 ∈ w → ∀ r b, groupTarget sc pt s q = some (.binding r b) →
    ∃ zs, Expands sc pt s [[.name q 0]] zs

theorem CanEnter.slice {w v : TyW} (can : CanEnter sc pt s w)
    (inside : ∀ t ∈ v, t ∈ w) (site : Site) : CanEnter sc pt site v := by
  intro path mem ref decl group
  obtain ⟨zs, read⟩ := can path (inside _ mem) ref decl group
  exact ⟨zs, expansion_at read site⟩

def SuppliedAt (pr : Params) (l3 : L3Params) (p : Modules.Program) (u : BoundUnit) (r : DeclRef) : Prop :=
  ∀ (m : ModId) (f : FileId) (d : DeclView), r = .decl m d.name → d.kind = .binding →
    Checked u (NameScope.of pr l3 p m f d) →
    ∃ zs, Supplied (NameScope.of pr l3 p m f d) zs

/-- Apply the induction hypothesis at the source of this lookup,
including a binding reached through an imported interface. -/
theorem Checked.supplier (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (path : q ∈ sc.d.paths) (group : groupTarget sc pt s q = some (.binding r b))
    (done : SuppliedAt sc.pr sc.l3 sc.p u r) :
    ∃ src zs, scopeOf sc r b = some src ∧ Supplied src zs := by
  obtain ⟨src, loc, ref, _, _, kind⟩ := binding_scope h.source path group
  have other := h.enter reports pass records (h.source.binding path group) loc
  have scope := loc
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
  obtain ⟨zs, body⟩ := done m f b ref kind other
  exact ⟨_, zs, loc, body⟩

/-- Only after construction of the complete body do we use the checker's
application projection to justify publication of its interface. -/
theorem Supplied.application {src : NameScope} {zs : List Argument}
    (body : Supplied src zs) (loc : scopeOf sc r b = some src) :
    ∃ app memo, (bindingShapes (FullArguments.bound sc.p) sc r b).run [] = .ok (app, memo) := by
  have decl : src.d = b := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  obtain ⟨_, _, _, xs, _, written, dest, args, kinds, members, _⟩ := body.body
  rw [decl] at written args members
  exact ⟨BindingProjection.project xs,
    BindingProjection.binding_application loc written dest args kinds members⟩

theorem Checked.member_results (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (prior : ∀ ref, (sc.d.kind = .binding →
      BindingStep sc.pr sc.l3 sc.p (.decl sc.m sc.d.name) ref) →
      SuppliedAt sc.pr sc.l3 sc.p u ref) : MemberResults sc := by
  intro x site path ref decl j use member
  obtain ⟨long, group⟩ := fnArgGroup_member_prefix member.1
  obtain ⟨src, zs, loc, body⟩ := h.supplier reports pass records (use.path long) group
    (prior ref (fun kind => h.member_step kind use member))
  obtain ⟨iface, found⟩ := h.declaredInterface reports pass records use member.1
  obtain ⟨app, memo, ok⟩ := body.application loc
  exact ⟨src, zs, iface, loc, body, by simp [bindingInterface, found, ok]⟩

theorem Checked.can_enter (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    {w : TyW} (written : Selection.Written sc.d w)
    (prior : ∀ q, WTok.name q 0 ∈ w → ∀ r b, groupTarget sc pt s q = some (.binding r b) →
      SuppliedAt sc.pr sc.l3 sc.p u r) : CanEnter sc pt s w := by
  intro path mem ref decl group
  have inRecord := written _ mem path (by simp [WTok.paths, WTok.path?])
  obtain ⟨src, zs, loc, done⟩ := h.supplier reports pass records inRecord group
    (prior path mem ref decl group)
  exact ⟨zs, FullArguments.binding_expands group loc done.body⟩

theorem Checked.binding_step (h : Checked u sc) (kind : sc.d.kind = .binding)
    (list : BindingList sc.d s ws) (token : WTok.name q 0 ∈ ws.flatten)
    (target : groupTarget sc none s q = some (.binding r b)) :
    BindingStep sc.pr sc.l3 sc.p (.decl sc.m sc.d.name) r := by
  obtain ⟨w, mem, name⟩ := List.mem_flatten.mp token
  have home : sc.m ∈ sc.p.unitModules := by
    simpa [Modules.Program.unitModules, h.source.formed] using h.source.home
  have decl : (sc.f, sc.d) ∈ moduleDecls sc.p sc.m :=
    List.mem_flatMap.mpr ⟨_, h.source.file, List.mem_map.mpr ⟨_, h.source.decl, rfl⟩⟩
  have self : NameScope.of sc.pr sc.l3 sc.p sc.m sc.f sc.d = sc := by
    unfold NameScope.of
    rw [← h.locals]
  refine ⟨_, home, _, _, decl, kind, rfl, .inl ⟨w, s, ?_, q, b, name, self.symm ▸ target⟩⟩
  rcases list with ⟨eq, target, app⟩ | ⟨e, he, eq, rfl⟩
  · exact .inl ⟨eq, target, _, app, mem⟩
  · exact .inr ⟨e, he, eq, List.mem_append_right _ mem⟩

/-- The local prefix proof only needs the suppliers actually called by
the binding list. The induction hypothesis can be reused by both siblings. -/
theorem supply_all (cycles : BindingCycleChecks) (reports : ApplicationReportChecks)
    (encoding : ArgumentEncoding) (pass : ArgumentsPass pr l3 p)
    (records : CompleteRecords p)
    (localList : ∀ (m : ModId) (f : FileId) (d : DeclView), let sc := NameScope.of pr l3 p m f d
      Checked u sc → MemberResults sc → ∀ s ws, BindingList d s ws →
        CanEnter sc none s ws.flatten → ∃ xs, Expands sc none s ws xs) :
    ∀ ref, SuppliedAt pr l3 p u ref := by
  intro ref
  refine (bindings cycles pass).induction ref (C := SuppliedAt pr l3 p u) ?_
  intro key ih m f d same kind h
  subst key
  let sc := NameScope.of pr l3 p m f d
  have members := h.member_results reports pass records (fun y edge => ih y (edge kind))
  have expand (site : Site) (ws : List TyW) (role : BindingList d site ws) :
      ∃ xs, Expands sc none site ws xs := by
    apply localList m f d h members site ws role
    have written : Selection.Written d ws.flatten := by
      intro t ht path hp
      obtain ⟨w, hw, mem⟩ := List.mem_flatten.mp ht
      have origin : (none, w, site) ∈ rawItems d := List.mem_append_left _ (role.written hw)
      exact Selection.written_raw origin _ mem path hp
    apply h.can_enter reports pass records written
    exact fun _ mem y _ group => ih y (h.binding_step kind role mem group)
  have shape := h.shape
  change SourceRecord.shape d = true at shape
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have present := eq_of_beq shape.2.2.2.2.2.1
  rw [kind] at present
  obtain ⟨⟨target, items⟩, app⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨xs, read⟩ := expand d.site items (.inl ⟨rfl, target, app⟩)
  refine h.supply reports pass records encoding app (expansion_at read _) ?_
  intro e mem
  obtain ⟨_, args⟩ := expand e.site e.targs (.inr ⟨e, mem, rfl, rfl⟩)
  exact h.entry reports pass records members mem args

end Kernel.L3.ArgumentExpansion
