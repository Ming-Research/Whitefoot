module

public import Whitefoot.DescribeProof.BindingChain
public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.ReadProgram.Applications
public import Whitefoot.ReadProgram.Bindings
public import Whitefoot.StateProof.DomainAtom

/-!
# The bindings a chain of links stands for (FN-3, FN-4, #2267)

`formals_chained` gives a chain of names from the formal of a call to the
function it runs. Each link is a listed binding, so in a program whose bindings
are all accepted it is one that was read and judged (`link_listed`), and the
chain is one of `BoundActual.Leads` (`formals_lead`).
-/

@[expose] public section


namespace Kernel.ReadProgram

theorem callable_named {b : Built} {name : String} {c : Callable} (found : b.callable? name = some c) :
    c.name = name := by
  unfold Built.callable? at found
  exact beq_iff_eq.1 (List.find?_some (p := fun c : Callable => c.name == name) found)

/-- A binding that is read is of the names its link has. -/
theorem actual_named {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty} {site : String} {x : BoundAt}
    {y : BoundActual σ} (read : x.actual b o σ toTy site = some y) {f : FormalAt} {a : ActualAt}
    (pair : x.pair = some (f, a)) {g : String} (named : a.name b.parts = some g) :
    y.formal.fn = f.name ∧ y.actual = g := by
  have whole : ∀ {name : String} {c : Callable},
      ((b.callable? name).filter fun c => (c.unread ++ c.unreadContract).isEmpty) = some c → c.name = name :=
    fun h => callable_named (Option.filter_eq_some_iff.1 h).1
  unfold BoundAt.actual at read
  obtain ⟨⟨f', a'⟩, pair', read⟩ := Option.bind_eq_some_iff.1 read
  rw [pair] at pair'
  cases pair'
  obtain ⟨c, found, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨sig, signature, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
  have entered : sig.fn = f.name := by
    unfold signatureOf at signature
    obtain ⟨_, _, signature⟩ := Option.bind_eq_some_iff.1 signature
    cases signature
    exact whole found
  cases a with
  | formal z =>
    obtain ⟨_, target, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨c, here, target⟩ := Option.bind_eq_some_iff.1 target
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.1 target
    cases same
    cases read
    have named : some z.name = some g := named
    cases named
    exact ⟨entered, whole here⟩
  | declared i =>
    obtain ⟨_, target, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨c, here, target⟩ := Option.bind_eq_some_iff.1 target
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.1 target
    cases same
    cases read
    have named : some (b.parts.name i) = some g := named
    cases named
    exact ⟨entered, whole here⟩
  | supplied n args =>
    obtain ⟨_, target, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨⟨app, s⟩, here, target⟩ := Option.bind_eq_some_iff.1 target
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.1 target
    cases same
    cases read
    have here : suppliedAt b.parts n args = some (app, s) := here
    have named : (suppliedAt b.parts n args).map (·.1.id) = some g := named
    rw [here] at named
    have named : some app.id = some g := named
    cases named
    exact ⟨entered, rfl⟩

/-- The declaration uses the contract's names. Its typed parameters have one
entry for each parameter of the callable, including parameters passed by value. -/
private theorem declared_params {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty}
    {c : Callable} {d : DeclaredFn σ} (read : declaredOf b o σ toTy c = some d) :
    d.params = d.contract.params ∧ d.ctx.params.length = c.params.length ∧ d.ctx.routeFields = [] := by
  unfold declaredOf at read
  obtain ⟨_, params, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
  cases read
  exact ⟨rfl, DomainAtom.mapM_length params, rfl⟩

private theorem supplied_params {σ : StateSetting} {toTy : MT → Option σ.Ty}
    {a : Prelude.Application} {s : Prelude.Specialization} {d : DeclaredFn σ}
    (read : suppliedOf σ toTy a s = some d) : d.params = d.contract.params := by
  unfold suppliedOf Prelude.Specialization.declared at read
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 read
  split at rest <;> try contradiction
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 rest
  cases eq
  rfl

/-- The formal is read twice, as an entry and as a declaration. Both use
one contract and the typed parameters in their original order. -/
theorem actual_shape {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty}
    {site : String} {x : BoundAt} {y : BoundActual σ} (read : x.actual b o σ toTy site = some y) :
    y.given.contract = y.formal.contract ∧
    y.given.ctx.params = y.formal.params.map (fun p => (p.1, p.2.1)) ∧
    y.declared.params = y.declared.contract.params ∧ y.returned.ctx.routeFields = [] := by
  unfold BoundAt.actual at read
  obtain ⟨⟨_, actual⟩, _, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨c, _, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨sig, signature, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨given, decl, read⟩ := Option.bind_eq_some_iff.1 read
  unfold signatureOf at signature
  obtain ⟨_, found, signature⟩ := Option.bind_eq_some_iff.1 signature
  rw [decl] at found
  cases found
  cases signature
  obtain ⟨_, len, fields⟩ := declared_params decl
  have params : given.ctx.params = ((c.params.zip given.ctx.params).map
      (fun (p, x, ty) => (x, ty, p.2.isRef))).map (fun p => (p.1, p.2.1)) := by
    rw [List.map_map]
    change given.ctx.params = (c.params.zip given.ctx.params).map Prod.snd
    rw [List.map_snd_zip (Nat.le_of_eq len)]
  cases actual with
  | formal _ | declared _ =>
    obtain ⟨_, target, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨_, _, target⟩ := Option.bind_eq_some_iff.1 target
    obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.1 target
    cases eq
    cases read
    exact ⟨rfl, params, (declared_params found).1, fields⟩
  | supplied _ _ =>
    obtain ⟨_, target, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨⟨_, _⟩, _, target⟩ := Option.bind_eq_some_iff.1 target
    obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.1 target
    cases eq
    cases read
    exact ⟨rfl, params, supplied_params found, fields⟩

/-- The FN-4 result type check and resolution of route binders. -/
structure BindingChecks {σ : StateSetting} (y : BoundActual σ) : Prop where
  result : y.declared.resultTy = y.given.resultTy
  apart : RouteNamesApart σ y.formal.contract

/-- The call whose continuation uses this declaration. At the first link
this is the caller's call. Further along it is the preceding binding's. -/
def UsedAtReturn {σ : StateSetting} (d : DeclaredFn σ) : Prop :=
  ∃ info : CallInfo σ, info.contract = d.contract ∧ info.ctx = d.ctx ∧
    info.resultTy = d.resultTy ∧ info.clausesFormed = true

theorem UsedAtReturn.of_continuation {R : Reader} {src : SourceProgram}
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) {d : DeclaredFn (R.setting src)}
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (result : info.resultTy = d.resultTy) :
    UsedAtReturn d :=
  ⟨info, contract, ctx, result,
    (ClauseReads.returnShape_of (ClauseReads.continuation_formed code into state)).clauses⟩

theorem listed_signed {b : Built} {o : Outer} {prm : RowParams}
    {derives : State (chapterInput b o prm).chapterSetting → Obligation → Bool}
    (accepted : bindingRejections derives (bindingsOf b o prm) = [])
    {y : BoundActual (chapterInput b o prm).chapterSetting}
    (listed : ∃ site, (site, some y) ∈ bindingsOf b o prm) (checked : BindingChecks y)
    (used : UsedAtReturn y.given) : BoundActual.Signed y ∧ UsedAtReturn y.declared := by
  obtain ⟨_, mem⟩ := listed
  obtain ⟨bound, eq, unread, _⟩ := bindingRejections_nil accepted mem
  have same := Option.some.inj eq
  subst bound
  have shape := ClauseReads.returnShape_of (BoundActual.read_formed unread).2.2.2.1
  refine ⟨?_, y.call, rfl, rfl, rfl, shape.clauses⟩
  obtain ⟨_, _, eq⟩ := List.mem_map.1 mem
  obtain ⟨contract, ctx, names, fields⟩ := actual_shape (Prod.mk.inj eq).2
  obtain ⟨info, hc, hx, ht, clauses⟩ := used
  have formed : y.returned.clausesFormed = true := by
    unfold CallInfo.clausesFormed CallInfo.returnCtx at clauses
    rw [hc, contract, hx, ht] at clauses
    exact clauses
  refine ⟨contract, ctx, names, checked.result, ⟨formed, fields, ?_⟩, checked.apart⟩
  have owned := shape.result
  unfold BoundActual.call at owned
  rw [checked.result] at owned
  exact owned

private theorem sign_chain {σ : StateSetting} {ok : BoundActual σ → Prop}
    (step : ∀ y, ok y → UsedAtReturn y.given → BoundActual.Signed y ∧ UsedAtReturn y.declared)
    {ys : List (BoundActual σ)} {sig target : EntrySig σ} {given runs : DeclaredFn σ}
    (chain : BoundActual.Leads (fun y => ok y ∧ y.declared.params = y.declared.contract.params)
      ys sig given target runs) (used : UsedAtReturn given) :
    BoundActual.Leads (fun y => ok y ∧ BoundActual.Signed y) ys sig given target runs := by
  induction chain with
  | last yes meets => exact .last ⟨yes.1, (step _ yes.1 used).1⟩ meets
  | next yes meets _ ih =>
    obtain ⟨signed, nextUsed⟩ := step _ yes.1 used
    exact .next ⟨yes.1, signed⟩ meets (ih nextUsed)

/-- In a program whose bindings have no rejection, each link stands for a binding
that was read. -/
theorem link_listed {b : Built} {o : Outer} {prm : RowParams}
    {derives : State (chapterInput b o prm).chapterSetting → Obligation → Bool}
    (accepted : bindingRejections derives (bindingsOf b o prm) = []) {f g : String}
    (link : (f, g) ∈ bindingLinks b.parts (bindingsWritten b)) :
    ∃ y, (∃ site, (site, some y) ∈ bindingsOf b o prm) ∧ y.formal.fn = f ∧ y.actual = g := by
  obtain ⟨x, mem, formal, actual, pair, rfl, named⟩ := bindingLinks_mem link
  have listed : (siteName x.site, x.actual b o (chapterInput b o prm).chapterSetting
      (some : MT → Option (chapterInput b o prm).chapterSetting.Ty) (siteName x.site)) ∈ bindingsOf b o prm :=
    List.mem_map.2 ⟨x, mem, rfl⟩
  obtain ⟨y, read, _⟩ := bindingRejections_nil accepted listed
  refine ⟨y, ⟨siteName x.site, ?_⟩, actual_named read pair named⟩
  rw [← read]
  exact listed

/-- At each call through a formal of a program with nothing unread and no
rejected binding, listed bindings lead from the formal it is judged by to the
function it runs. `same` says that the program reads the functions of a name once. -/
theorem formals_lead {b : Built} {prm : RowParams}
    {derives : State (chapterInput b (outerOf b) prm).chapterSetting → Obligation → Bool}
    (read : (outerOf b).unread = []) (accepted : bindingRejections derives (bindingsOf b (outerOf b) prm) = [])
    {sign : String → EntrySig (chapterInput b (outerOf b) prm).chapterSetting}
    {decl : String → DeclaredFn (chapterInput b (outerOf b) prm).chapterSetting}
    (same : ∀ y, (∃ site, (site, some y) ∈ bindingsOf b (outerOf b) prm) → BoundActual.ReadAs sign decl y)
    {c : FormalCall} (mem : c ∈ (outerOf b).formals) :
    ∃ ys, BoundActual.Leads (fun y => (∃ site, (site, some y) ∈ bindingsOf b (outerOf b) prm) ∧
      y.declared.params = y.declared.contract.params)
      ys (sign c.formal) (decl c.formal) (sign c.target) (decl c.target) := by
  refine BoundActual.Leads.of_chain (fun _ _ link => ?_) (fun y h => same y h.1) (formals_chained read mem).2.2
  obtain ⟨y, listed, formal, actual⟩ := link_listed accepted link
  refine ⟨y, ⟨listed, ?_⟩, formal, actual⟩
  obtain ⟨_, member⟩ := listed
  obtain ⟨_, _, eq⟩ := List.mem_map.1 member
  exact (actual_shape (Prod.mk.inj eq).2).2.2.1

/-- For a returning call, the caller's continuation starts the proof of
formation. Every subsequent link uses the previous binding's call. -/
theorem formals_signed {b : Built} {prm : RowParams}
    {derives : State (chapterInput b (outerOf b) prm).chapterSetting → Obligation → Bool}
    (read : (outerOf b).unread = []) (accepted : bindingRejections derives (bindingsOf b (outerOf b) prm) = [])
    {sign : String → EntrySig (chapterInput b (outerOf b) prm).chapterSetting}
    {decl : String → DeclaredFn (chapterInput b (outerOf b) prm).chapterSetting}
    (same : ∀ y, (∃ site, (site, some y) ∈ bindingsOf b (outerOf b) prm) →
      BindingChecks y ∧ BoundActual.ReadAs sign decl y)
    {c : FormalCall} (mem : c ∈ (outerOf b).formals) (used : UsedAtReturn (decl c.formal)) :
    ∃ ys, BoundActual.Leads (fun y => (∃ site, (site, some y) ∈ bindingsOf b (outerOf b) prm) ∧ BoundActual.Signed y)
      ys (sign c.formal) (decl c.formal) (sign c.target) (decl c.target) := by
  obtain ⟨ys, chain⟩ := formals_lead read accepted (fun y h => (same y h).2) mem
  exact ⟨ys, sign_chain (fun y h => listed_signed accepted h (same y h).1) chain used⟩

end Kernel.ReadProgram
