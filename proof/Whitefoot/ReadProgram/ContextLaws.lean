module

public import Whitefoot.ReadProgram.CallableLaws

@[expose] public section


namespace Kernel.ReadProgram.Declarations

theorem allParams (J : ChapterInput) (xs : List (String × MT)) :
    (xs.mapM fun (x,t) => ((some : MT → Option J.chapterSetting.Ty) t).map (x, ·)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons, ih]; rfl

private theorem zipParams (xs : List (String × MT)) :
    ((xs.zip xs).map fun (p,x,t) => (x,t,p.2.isRef)).map (fun p => (p.1,p.2.1)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zip_cons_cons, List.map_cons, ih]

theorem declaration {b : Built} {o : Outer} {prm : RowParams} {J : ChapterInput}
    {f : SourceFn} {c : Callable} (found : b.callable? f.name = some c)
    {d : DeclaredFn J.chapterSetting} (decl : (stateParams b o prm J).declared f.name = some d) :
    d.ctx.params = c.params ∧ d.ctx.results.map Prod.snd = [d.resultTy] ∧
    d.ctx.written = (rowRegions b o .writes c.name).map Prod.fst ∧
    d.ctx.supplied = c.supplied ∧ d.ctx.exchange = false ∧ d.params = c.params.map Prod.fst ∧
    ∃ s, (stateParams b o prm J).entry f = some s ∧ s.ctx = d.ctx ∧ s.contract = d.contract ∧
      s.ranges = (c.tree.map writtenRanges).getD [] ∧
      s.params.map (fun p => (p.1,p.2.1)) = c.params := by
  change (match b.callable? f.name with
    | some a => declaredOf b o J.chapterSetting some a
    | none => (o.app? f.name).bind fun (a,s) => suppliedOf J.chapterSetting some a s) = some d at decl
  rw [found] at decl
  change declaredOf b o J.chapterSetting some c = some d at decl
  have entry : (stateParams b o prm J).entry f =
      some { fn := c.name, params := (c.params.zip d.ctx.params).map fun (p,x,t) => (x,t,p.2.isRef)
             contract := d.contract, ctx := d.ctx, ranges := (c.tree.map writtenRanges).getD [] } := by
    change (b.callable? f.name).bind (signatureOf b o J.chapterSetting some) = _
    simp [found, signatureOf, decl]
  unfold declaredOf at decl
  erw [allParams J] at decl
  obtain ⟨_, hparams, decl⟩ := Option.bind_eq_some_iff.mp decl
  cases hparams
  obtain ⟨contract, con, decl⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨block, _, con⟩ := Option.bind_eq_some_iff.mp con
  obtain ⟨params, _, con⟩ := Option.bind_eq_some_iff.mp con
  cases con
  cases decl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, entry, rfl, rfl, rfl, zipParams _⟩

private theorem callOfEntry {b : Built} {o : Outer} {prm : RowParams} {J : ChapterInput}
    {f : SourceFn} {c : Callable} (found : b.callable? f.name = some c)
    {s : EntrySig J.chapterSetting} (entry : (stateParams b o prm J).entry f = some s) :
    ∃ d, (stateParams b o prm J).declared f.name = some d := by
  change (b.callable? f.name).bind (signatureOf b o J.chapterSetting some) = _ at entry
  rw [found, Option.bind_some] at entry
  obtain ⟨d, h, _⟩ := Option.bind_eq_some_iff.mp entry
  refine ⟨d, ?_⟩
  change (match b.callable? f.name with
    | some a => declaredOf b o J.chapterSetting some a
    | none => (o.app? f.name).bind fun (a,s) => suppliedOf J.chapterSetting some a s) = _
  rw [found]
  exact h

private theorem reqs (σ : RelSetting) (ctx : PlaceCtx σ) (h : ctx.exchange = false) :
    (invariantPositions σ ctx).filter (·.2.2 == .requirement) =
    (invariantPositions σ {params := ctx.params}).filter (·.2.2 == .requirement) := by
  unfold invariantPositions
  simp only [h, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append, List.filter_append]
  have no (xs : List (String × σ.Carried × PlaceKind))
      (hp : ∀ x ∈ xs, x.2.2 = .postcondition) :
      xs.filter (·.2.2 == .requirement) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [hp x hx]
    decide
  have posts (c : PlaceCtx σ) :
      (c.params.flatMap fun (x,ty) => if c.written.contains x then
        (((σ.referent ty).map σ.carries).getD []).map fun k => (x,k,PlaceKind.postcondition)
        else []).filter (·.2.2 == .requirement) = [] := by
    apply no
    intro x hx
    obtain ⟨⟨_,_⟩, _, hx⟩ := List.mem_flatMap.mp hx
    dsimp only at hx
    split at hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
    · cases hx
  have results : (ctx.results.flatMap fun (x,ty) =>
      (σ.carries ty).map fun k => (x,k,PlaceKind.postcondition)).filter (·.2.2 == .requirement) = [] := by
    apply no
    intro x hx
    obtain ⟨⟨_,_⟩, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have nil := posts {params := ctx.params}
  split <;> simp only [List.filter_append, results, posts ctx, List.filter_nil, List.append_nil] <;>
    simp_all [List.flatMap_def]

variable {g : Given} {p : SourceProgram}
local notation "B" => (builtOf g p)
local notation "O" => (outerOf B)
local notation "P" => (rowInputs B O (selectedOf B))
local notation "I" => (chapterInput B O P)
local notation "S" => (stateParams B O P I)
local notation "Σ₀" => (ChapterInput.chapterSetting I)

theorem ranges : ∀ t ∈ (B).source.decls, t.prod = "fn_decl" → ∀ s, (S).entry (readFn t) = some s →
    s.ranges = writtenRanges t := by
  intro t ht fn s hs
  obtain ⟨c, hc, _, tree, _⟩ := callable ht fn
  obtain ⟨d, hd⟩ := callOfEntry hc hs
  obtain ⟨_, _, _, _, _, _, z, hz, _, _, r, _⟩ := declaration hc hd
  cases Option.some.inj (hz.symm.trans hs)
  rw [r, tree]
  rfl

theorem required : ∀ f ∈ (B).source.fns, ∀ s d, (S).entry f = some s → (S).declared f.name = some d → ∀ x c,
    (x,c,PlaceKind.requirement) ∈ invariantPositions (Σ₀).toRelSetting s.ctx →
    (x,c,PlaceKind.requirement) ∈ invariantPositions (Σ₀).toRelSetting d.ctx := by
  intro f hf s d hs hd
  obtain ⟨t, ht, fn, rfl⟩ := functions g p f hf
  obtain ⟨c, hc, _⟩ := callable ht fn
  obtain ⟨_, _, _, _, _, _, z, hz, ctx, _⟩ := declaration (f := readFn t) hc hd
  cases Option.some.inj (hz.symm.trans hs)
  rw [ctx]
  exact fun _ _ h => h

theorem called : ∀ f ∈ (B).source.fns, ∀ d, (S).declared f.name = some d →
    invariantPositions (Σ₀).toRelSetting d.ctx = invariantPositions (Σ₀).toRelSetting
      { d.ctx with written := ((Σ₀).rowWrites f.name).map (·.1), supplied := false } := by
  intro f hf d hd
  obtain ⟨t, ht, fn, rfl⟩ := functions g p f hf
  obtain ⟨c, hc, name, _, body, _⟩ := callable ht fn
  obtain ⟨_, _, written, supplied, _⟩ := declaration (f := readFn t) hc hd
  rw [name] at written
  have supplied : d.ctx.supplied = false := by simp [supplied, Callable.supplied, body]
  unfold invariantPositions
  rw [written, supplied]
  rfl

theorem entered : ∀ f ∈ (B).source.fns, ∀ s, (S).entry f = some s →
    (invariantPositions (Σ₀).toRelSetting s.ctx).filter (·.2.2 == .requirement) =
    (invariantPositions (Σ₀).toRelSetting {params := s.params.map fun p => (p.1,p.2.1)}).filter
      (·.2.2 == .requirement) := by
  intro f hf s hs
  obtain ⟨t, ht, fn, rfl⟩ := functions g p f hf
  obtain ⟨c, hc, _⟩ := callable ht fn
  obtain ⟨d, hd⟩ := callOfEntry hc hs
  obtain ⟨params, _, _, _, ex, _, z, hz, ctx, _, _, ps⟩ := declaration (f := readFn t) hc hd
  cases Option.some.inj (hz.symm.trans hs)
  rw [ctx, reqs _ _ ex, params, ps]

end Kernel.ReadProgram.Declarations
