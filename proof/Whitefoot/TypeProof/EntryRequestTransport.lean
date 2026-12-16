import Whitefoot.TypeProof.EntryRequests

/-! # Discovery with the entry list cleared

The argument reader need only characterize expansion. Its result is
forced even at a failed read, so clearing entries commutes with every
step of discovery.
-/

namespace Kernel
open Modules (Params Site DeclRef CallW TyW withEntries)
open EntryChange
namespace L3.Discovery

/-! ## Expansion in scopes with the same records -/

private def Same (x y : NameScope) := inScope [] x = inScope [] y

namespace Same
variable {x y : NameScope}

private theorem decl (h : Same x y) : x.d = y.d := by
  change (inScope [] x).d = (inScope [] y).d
  exact congrArg NameScope.d h

private theorem keeps {α : Type} (h : Same x y) (f : NameScope → α)
    (e : ∀ sc, f (inScope [] sc) = f sc) : f x = f y :=
  (e x).symm.trans ((congrArg f h).trans (e y))

private theorem group (h : Same x y) (pt : Point) (s : Site) (q : Modules.Path) :
    groupTarget x pt s q = groupTarget y pt s q :=
  h.keeps (fun sc => groupTarget sc pt s q) (fun _ => groupTargetEq ..)

private theorem binders (h : Same x y) : fnBinders x = fnBinders y :=
  h.keeps fnBinders (fun _ => bindersEq ..)

private theorem scope (h : Same x y) {r : DeclRef} {d : Modules.DeclView} {src : NameScope}
    (hs : scopeOf x r d = some src) : ∃ dst, scopeOf y r d = some dst ∧ Same src dst := by
  have eq : (scopeOf y r d).map (inScope []) = some (inScope [] src) := by
    rw [← scopeOfEq, ← (show inScope [] x = inScope [] y from h), scopeOfEq, hs]
    rfl
  obtain ⟨dst, hd, e⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨dst, hd, e.symm⟩

private theorem binding (h : Same x y) {q : Modules.Path} {dst : NameScope}
    (hb : BindingTarget x q dst) : ∃ dst', BindingTarget y q dst' ∧ Same dst dst' := by
  obtain ⟨r, i, hg, hs⟩ := hb
  obtain ⟨dst', hs', same⟩ := h.scope hs
  rw [h.group, h.decl] at hg
  exact ⟨dst', ⟨r, i, hg, hs'⟩, same⟩

private theorem expand {pt : Point} {s : Site} {ws : List TyW} {xs : List Argument}
    (h : Same x y) (exp : Expands x pt s ws xs) : Expands y pt s ws xs := by
  induction exp generalizing y with
  | nil => exact .nil ..
  | append _ _ _ _ _ _ _ _ _ ih it => exact .append _ _ _ _ _ _ _ (ih h) (it h)
  | const sc pt s c a hc =>
    rw [h.keeps (fun z => elabConst z pt s c) (fun _ => constEq ..)] at hc
    exact .const _ _ _ _ _ hc
  | atom sc pt s w t a hn ht ha hp =>
    rw [h.keeps (fun z => elabTy z pt s w) (fun _ => tyEq ..)] at ht
    exact .atom _ _ _ _ _ _ (fun q n rest hw => (h.group ..).symm.trans (hn q n rest hw)) ht ha hp
  | nominal sc pt s q n rest items d ts cs args hg hw ht _ ih =>
    rw [h.group] at hg
    rw [h.keeps (fun z => elabTy z pt s (.name q n :: rest)) (fun _ => tyEq ..)] at ht
    exact .nominal _ _ _ _ _ _ _ _ _ _ _ hg hw ht (ih h)
  | formal sc pt s q a rest qualifier j hq hj =>
    rw [h.keeps (fun z => fnArgTarget z q pt s qualifier) (fun _ => fnArgTargetEq ..)] at hj
    exact .formal _ _ _ _ _ _ _ _ hq hj
  | function sc pt s q n rest items target r args ht hr valid hw _ ih =>
    rw [h.keeps (fun z => fnArgTarget z q pt s) (fun _ => fnArgTargetEq ..)] at ht
    rw [h.keeps (fun z => target.takesArguments z) (fun _ => takesArgumentsEq ..)] at valid
    exact .function _ _ _ _ _ _ _ _ _ _ ht hr valid hw (ih h)
  | boundMember sc pt s q r b j src args selected ht hs _ hp kind ih =>
    rw [h.keeps (fun z => fnArgTarget z q pt s) (fun _ => fnArgTargetEq ..)] at ht
    obtain ⟨src', hs', _⟩ := h.scope hs
    exact .boundMember _ _ _ _ _ _ _ src' _ _ ht hs' (ih h) hp kind
  | binding sc pt s q r b bsc target items dst args entries hg hs hw hb _ hk hm _ ih ie =>
    obtain ⟨bsc', hs', same⟩ := h.scope hs
    obtain ⟨dst', hb', sameDst⟩ := same.binding hb
    rw [h.group] at hg
    rw [sameDst.decl] at hk hm
    exact .binding y pt s q r b bsc' target items dst' args entries hg hs' hw hb'
      (ih same) hk hm (ie same)
  | group sc pt s q n rest items r d gi g hg hw hi =>
    rw [h.group] at hg
    rw [h.keeps (fun z => introductionOf z r items) (fun _ => introductionOfEq ..)] at hi
    have eq : forwards sc gi g = forwards y gi g := by
      simp only [forwards, h.binders, h.decl]
    rw [eq]
    exact .group _ _ _ _ _ _ _ _ _ _ _ hg hw hi

end Same

variable {read : FullReader} (hr : ReadsArguments read)

private theorem readerEq (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW)
    (ok : ReadsArguments read) : read (inScope [] sc) pt s ws = read sc pt s ws := by
  have same : Same (inScope [] sc) sc := by
    simp only [Same, inScope, twice]
  have iff (xs : List Argument) :
      read (inScope [] sc) pt s ws = some xs ↔ read sc pt s ws = some xs := by
    rw [ok.exactly, ok.exactly]
    exact ⟨same.expand, (show Same sc (inScope [] sc) from Eq.symm same).expand⟩
  cases h : read sc pt s ws with
  | some xs => exact (iff xs).mpr h
  | none =>
    cases eq : read (inScope [] sc) pt s ws with
    | none => rfl
    | some xs => exact absurd ((iff xs).mp eq) (by simp [h])

/-! ## Transport of the executable lists -/

variable (pr : Params) (l3 : L3Params) (p : Modules.Program)

private theorem through_map {α β γ : Type} (f : α → β) (g : β → List γ) (o : Option α) :
    through (o.map f) g = through o (fun a => g (f a)) := by
  cases o <;> rfl

private theorem definitionEq (r : DeclRef) :
    definition pr l3 (withEntries p []) r = (definition pr l3 p r).map (inScope []) := by
  simp only [definition, definitionOfEq, ofEq, Option.map_map, Function.comp_def]

private theorem inventoryScopeEq (m : Modules.ModId) (n : String) (accept : Modules.DeclKind → Bool) :
    inventoryScope pr l3 (withEntries p []) m n accept =
      (inventoryScope pr l3 p m n accept).map (inScope []) := by
  simp only [inventoryScope, inventoryEq]
  cases (Modules.inventory p m).find? (fun x => x.2.name == n && accept x.2.kind) with
  | none => rfl
  | some x => cases x; rfl

private theorem boundaryEq (r : DeclRef) :
    boundaryScope pr l3 (withEntries p []) r = (boundaryScope pr l3 p r).map (inScope []) := by
  cases r with
  | prel => rfl
  | decl => simp only [boundaryScope, inventoryScopeEq]

private theorem calleeEq (sc : NameScope) (pt : Point) (c : CallW) :
    callee (inScope [] sc) pt c = callee sc pt c := by
  -- Resolution consults the scope alone. The inventory enters later in typing.
  have independent (inv inv' : Inventory) :
      resolveCallee (TCtx.of sc inv) pt c = resolveCallee (TCtx.of sc inv') pt c := by
    simp only [resolveCallee, TCtx.of, ↓boolBranch]
  unfold callee
  dsimp only
  rw [resolveAtEq, independent _ (Inventory.ofProgram sc.pr sc.l3 sc.p)]

private theorem forwardsEq (sc : NameScope) (i : Nat) (g : Modules.Generic) :
    forwards (inScope [] sc) i g = forwards sc i g := by
  simp only [forwards, scDecl, bindersEq]

private theorem bodyEq (sc : NameScope) (pt : Point) (s : Site) (w : TyW) :
    referentBody (inScope [] sc) pt s w = referentBody sc pt s w := by
  unfold referentBody
  cases w with
  | nil => rfl
  | cons t rest =>
    cases t <;> try rfl
    rename_i q n
    cases n with
    | zero => rfl
    | succ n => cases n <;> simp only [lookupEq]

private theorem constantsEq (sc : NameScope) :
    constantSources (inScope [] sc) =
      (constantSources sc).map (fun a => (a.1, inScope [] a.2)) := by
  simp only [constantSources, scDecl, List.map_flatMap]
  congr 1
  funext x
  obtain ⟨i, st⟩ := x
  dsimp only
  rw [List.map_filterMap]
  congr 1
  funext pl
  simp only [lookupEq, scProgram, scL3, show (inScope [] sc).pr = sc.pr from rfl, inventoryScopeEq]
  split <;> simp only [Option.map_map, Function.comp_def, Option.map_none]

include hr

private theorem callsEq (sc : NameScope) : calls read (inScope [] sc) = calls read sc := by
  simp only [calls, scDecl, targets, calleeEq, binders, bindersEq, memberAppEq,
    readerEq _ _ _ _ hr, scL3]

private theorem itemsEq (sc : NameScope) (pt : Point) (s : Site) (w : TyW) :
    items read (inScope [] sc) pt s w = items read sc pt s w := by
  simp only [items, bodyEq, readerEq _ _ _ _ hr]

private theorem membersEq (sc : NameScope) : members read (inScope [] sc) = members read sc := by
  simp only [members, scDecl, groupScopeEq, through_map, itemsEq hr, forwardsEq]

private theorem usesEq (sc : NameScope) : uses read (inScope [] sc) = uses read sc := by
  simp only [uses, callsEq hr, membersEq hr, scDecl, written, itemsEq hr, constructions,
    constructionSites, constructs, calleeEq, readerEq _ _ _ _ hr]

private theorem edgesEq (i : Instance) :
    edges read pr l3 (withEntries p []) i = edges read pr l3 p i := by
  simp only [edges, definitionEq, through_map, callsEq hr]

private theorem constantsReadEq (sc : NameScope) :
    constantsRead read (inScope [] sc) = constantsRead read sc := by
  simp only [constantsRead, constantsEq, List.flatMap_map, itemsEq hr, scDecl]

private theorem signatureEq (sc : NameScope) : signature read (inScope [] sc) = signature read sc := by
  simp only [signature, membersEq hr, scDecl]
  have f : items read (inScope [] sc) none sc.d.site = items read sc none sc.d.site :=
    funext (itemsEq hr sc none sc.d.site)
  rw [f]

private theorem sourcesEq (i : Instance) :
    sources read pr l3 (withEntries p []) i = sources read pr l3 p i := by
  simp only [sources, inferred, boundaryEq, definitionEq, through_map, scDecl,
    constantsReadEq hr, signatureEq hr, usesEq hr]

omit hr in
private theorem demandsEq (hu : (withEntries p []).unitModules = p.unitModules) (s : Site) (a : Argument) :
    demands pr l3 (withEntries p []) s a =
      (demands pr l3 p s a).map (NominalDemand.inProgram (withEntries p [])) := by
  have hn : (withEntries p []).nominals = p.nominals := by
    simp only [Modules.Program.nominals, hu, (sameData p []).recordsOfEq, viewEq]
  rw [demands, demands, List.map_flatMap]
  congr 1
  funext b
  cases b <;> simp only [records] <;> try rfl
  rw [hn, List.map_filterMap]
  congr 1
  funext x
  split <;> rfl

private theorem directEq (hu : (withEntries p []).unitModules = p.unitModules) (i : Instance) :
    direct read pr l3 (withEntries p []) i =
      (direct read pr l3 p i).map (NominalDemand.inProgram (withEntries p [])) := by
  simp only [direct, sourcesEq hr, demandsEq pr l3 p hu, List.map_flatMap]

private theorem fieldsEq (hu : (withEntries p []).unitModules = p.unitModules)
    (parent : NominalDemand) (hp : parent.scope.p = p) :
    fields read (parent.inProgram (withEntries p [])) =
      (fields read parent).map (NominalDemand.inProgram (withEntries p [])) := by
  have eq : (parent.inProgram (withEntries p [])).scope = inScope [] parent.scope := by
    simp only [NominalDemand.inProgram, inScope, hp]
  simp only [fields, eq, usesEq hr, scProgram, hp, scL3,
    show (inScope [] parent.scope).pr = parent.scope.pr from rfl,
    demandsEq _ _ p hu, List.map_flatMap]
  rfl

/-! ## From a mapped list back to the original witnesses -/

omit hr
variable {pr : Params} {l3 : L3Params} {p q : Modules.Program} {i : Instance} {d : NominalDemand}

private theorem home (h : d.scope.p = p) : d.inProgram p = d := by
  rw [← h]
  rfl

private theorem roundTrip (q : Modules.Program) (h : d.scope.p = p) :
    (d.inProgram q).inProgram p = d := home h

private theorem requestedScope (h : Requested pr l3 p i d) :
    d.scope = NameScope.of pr l3 p d.scope.m d.scope.f d.scope.d := by
  cases h with
  | argument _ _ _ hd _ | inferred _ _ _ _ hd _ => exact hd.2.1
  | written _ _ _ _ _ _ _ _ hd _ | nested _ _ _ _ _ _ _ _ hd _ => exact hd.2.1

private theorem requestedProgram (h : Requested pr l3 p i d) : d.scope.p = p :=
  congrArg NameScope.p (requestedScope h)

private theorem mapped {xs ys : List NominalDemand}
    (eq : ys = xs.map (NominalDemand.inProgram q)) (src : ∀ x ∈ xs, x.scope.p = p) :
    d ∈ ys ↔ d.scope.p = q ∧ d.inProgram p ∈ xs := by
  rw [eq, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, by rw [roundTrip q (src x hx)]; exact hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨_, hx, roundTrip p h⟩

private theorem transfer
    (dir : ∀ d, DirectRequest pr l3 q i d ↔
      d.scope.p = q ∧ DirectRequest pr l3 p i (d.inProgram p))
    (step : ∀ parent, Requested pr l3 p i parent → ∀ d,
      FieldRequest pr l3 q (parent.inProgram q) d ↔
        d.scope.p = q ∧ FieldRequest pr l3 p parent (d.inProgram p)) :
    Requested pr l3 q i d ↔ d.scope.p = q ∧ Requested pr l3 p i (d.inProgram p) := by
  have first (x : NominalDemand) (hx : DirectRequest pr l3 q i x) :
      Requested pr l3 p i (x.inProgram p) :=
    requested_iff.mpr (.inl ((dir x).mp hx).2)
  have back (x : NominalDemand) (hx : DirectRequest pr l3 p i x) :
      Requested pr l3 q i (x.inProgram q) := by
    apply requested_iff.mpr
    apply Or.inl
    apply (dir _).mpr
    refine ⟨rfl, ?_⟩
    rw [roundTrip q (requestedProgram (requested_iff.mpr (.inl hx)))]
    exact hx
  constructor
  · intro h
    refine ⟨requestedProgram h, ?_⟩
    induction h with
    | argument sc x hb hd eq => exact first x (.inl ⟨sc, hb, hd, eq⟩)
    | inferred s a x hi hd eq => exact first x (.inr (.inl ⟨a, eq.symm ▸ hi, hd⟩))
    | written sc s a b x hf hu hs hd eq =>
      exact first x (.inr (.inr ⟨sc, a, b, hf, eq.symm ▸ hu, hs, hd⟩))
    | nested parent s a b x hp hu hs hd eq ih =>
      have fromParent := step _ ih x
      rw [roundTrip p (requestedProgram hp)] at fromParent
      exact requested_iff.mpr (.inr ⟨_, ih, (fromParent.mp ⟨s, a, b, hu, hs, hd, eq⟩).2⟩)
  · rintro ⟨hq, hp⟩
    suffices ∀ x, Requested pr l3 p i x → Requested pr l3 q i (x.inProgram q) by
      simpa only [roundTrip p hq] using this _ hp
    intro x h
    induction h with
    | argument sc x hb hd eq => exact back x (.inl ⟨sc, hb, hd, eq⟩)
    | inferred s a x hi hd eq => exact back x (.inr (.inl ⟨a, eq.symm ▸ hi, hd⟩))
    | written sc s a b x hf hu hs hd eq =>
      exact back x (.inr (.inr ⟨sc, a, b, hf, eq.symm ▸ hu, hs, hd⟩))
    | nested parent s a b x hp hu hs hd eq ih =>
      refine requested_iff.mpr (.inr ⟨_, ih, (step parent hp _).mpr ⟨rfl, ?_⟩⟩)
      rw [roundTrip q (show x.scope.p = p from congrArg NameScope.p hd.2.1)]
      exact ⟨s, a, b, hu, hs, hd, eq⟩

include hr in
theorem enumerates (e : EntryCase) : Enumerates (entryRequestOps read) e := by
  intro q hq i _
  obtain ⟨sel, u, pass⟩ := e.modules
  obtain ⟨_, ok⟩ := typedUnitOk pass.raw.bound
  have hu : (withEntries e.p []).unitModules = e.p.unitModules := by
    simp only [Modules.Program.unitModules, clearedUnit e.p ok]
  have callsSame : edges read e.pr e.l3 q i = edges read e.pr e.l3 e.p i := by
    rcases hq with rfl | rfl
    · rfl
    · exact edgesEq hr _ _ _ _
  have directSame (x : NominalDemand) : DirectRequest e.pr e.l3 q i x ↔
      x.scope.p = q ∧ DirectRequest e.pr e.l3 e.p i (x.inProgram e.p) := by
    have src (y) (hy : y ∈ direct read e.pr e.l3 e.p i) : y.scope.p = e.p :=
      requestedProgram (requested_iff.mpr (.inl ((mem_direct hr).mp hy)))
    rw [← mem_direct hr, ← mem_direct hr]
    refine mapped ?_ src
    rcases hq with rfl | rfl
    · symm
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      exact fun y hy => home (src y hy)
    · exact directEq hr _ _ _ hu i
  have fieldsSame (parent) (hp : e.requests i parent) (x : NominalDemand) :
      FieldRequest e.pr e.l3 q (parent.inProgram q) x ↔
        x.scope.p = q ∧ FieldRequest e.pr e.l3 e.p parent (x.inProgram e.p) := by
    have src (y) (hy : y ∈ fields read parent) : y.scope.p = e.p :=
      requestedProgram (requested_iff.mpr (.inr ⟨parent, hp,
        (mem_fields hr parent (requestedScope hp)).mp hy⟩))
    have hs := requestedScope hp
    have hs' : (parent.inProgram q).scope = NameScope.of e.pr e.l3 q
        parent.scope.m parent.scope.f parent.scope.d :=
      congrArg (fun sc : NameScope => { sc with p := q }) hs
    rw [← mem_fields hr _ hs', ← mem_fields hr _ hs]
    refine mapped ?_ src
    rcases hq with rfl | rfl
    · rw [home (requestedProgram hp)]
      symm
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      exact fun y hy => home (src y hy)
    · exact fieldsEq hr _ hu parent (requestedProgram hp)
  refine ⟨?_, fun x => ⟨mem_direct hr, directSame x⟩, ?_, fun _ => transfer directSame fieldsSame⟩
  · intro s j
    refine ⟨mem_edges hr, ?_⟩
    rw [← mem_edges hr, ← mem_edges hr, callsSame]
  · intro parent hp x
    refine ⟨mem_fields hr _ ?_, fieldsSame parent hp x⟩
    exact congrArg (fun sc : NameScope => { sc with p := q }) (requestedScope hp)

end L3.Discovery

theorem entryRequestsEnumerated : EntryRequestsEnumerated :=
  ⟨L3.entryRequestOps, fun _ hr e => L3.Discovery.enumerates hr e⟩

end Kernel
