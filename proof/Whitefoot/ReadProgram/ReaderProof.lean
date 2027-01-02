module

public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.ReadProgram.ParallelLaws
public import Whitefoot.SourceCopies
public import Whitefoot.ReadProgram.Reader
public import Whitefoot.SiteViewsFormed
public import Whitefoot.FormedRows
public import Whitefoot.DescribeStatements.Premises

@[expose] public section


namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem projected (h : (reader g std).Accepts p) :
    readParallel g p = .ok (project g p) ∧ (project g p).unread = [] := by
  have ok : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have available := (Bool.and_eq_true_iff.mp ok).2
  unfold complete at available
  cases eq : readParallel g p with
  | error => simp [eq, Except.toOption] at available
  | ok r =>
    rw [show project g p = r by unfold project; rw [eq]]
    exact ⟨rfl, by simp only [eq, Except.toOption, Option.any_some] at available; simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp available).1).1).1⟩

attribute [local irreducible] project

theorem actual_code (g : Given) (std : Modules.DirId) (p : SourceProgram) :
    (reader g std).code p = (project g p).code := by
  exact (show ∀ c : SiteCode, (⟨⟨c.base.source,c.base.params⟩, c.sites⟩ : SiteCode) = c from
    fun _ => rfl) (project g p).code

theorem source_read (h : (reader g std).Accepts p) : (reader g std).source p = (builtOf g p).source :=
  (parallelSource (projected h).1).2.2.1

theorem code_read (h : (reader g std).Accepts p) :
    (reader g std).code p = siteCodeOf ((reader g std).code p).base :=
  by rw [actual_code]; exact derivedCode (projected h).1 (projected h).2

theorem sites (h : (reader g std).Accepts p) : SitesFormed ((reader g std).code p) := by
  rw [code_read h]
  exact sitesFormed_of_sitesOf _

theorem permitted (h : (reader g std).Accepts p) : SitesPermitted ((reader g std).code p) := by
  rw [code_read h]
  exact sitesPermitted_of_sitesOf _

theorem tellsWaits (h : (reader g std).Accepts p) :
    ViewsTellWaits ((reader g std).code p) ((reader g std).views p) := by
  rw [actual_code]
  change ViewsTellWaits (project g p).code (project g p).code.launchView
  rw [derivedCode (projected h).1 (projected h).2]
  exact launchView_tellsWaits _

theorem views (h : (reader g std).Accepts p) :
    ViewsHaveTheirMembers ((reader g std).code p) ((reader g std).judges p) ((reader g std).views p) := by
  rw [actual_code]
  let r := project g p
  have original : ViewsHaveTheirMembers r.code r.code.judges r.code.launchView := by
    have eq : r.code = siteCodeOf r.code.base := derivedCode (projected h).1 (projected h).2
    rw [eq]
    exact siteCode_viewsHaveTheirMembers _
  change ViewsHaveTheirMembers r.code r.judges r.code.launchView
  intro pt s here
  obtain ⟨has, sizes, tells⟩ := original pt s here
  have acc (i : Nat) : (r.code.launchView pt).acc r.judges i =
      (r.code.launchView pt).acc r.code.judges i := by
    unfold Parallel.judges SiteCode.judges judgesOf
    apply SiteView.acc_siteJudges
  refine ⟨has, fun i => by rw [acc]; exact sizes i, ?_⟩
  intro i x hx
  obtain ⟨a, eq, ok⟩ := tells i x hx
  exact ⟨a, (acc i).trans eq, ok⟩

theorem same (g : Given) (std : Modules.DirId) (p : SourceProgram) (pt : SourcePt) (i j : Nat)
    (here : (project g p).code.nodeOf (project g p).calls.points.bodies pt = some (i,j)) :
    (project g p).atNode i j = (reader g std).stateAt p (SPt.of pt) :=
  (project g p).calls.points.readerSame (reader g std) p pt i j here

theorem answers (r : Parallel) (i j : Nat) (f : Fn Ty RelClause)
    (fn : r.calls.functions.fn? (r.mapping.name i) = some f) (q : Query Ty) :
    letI := r.built.typeSys
    r.proves i j q = ((r.calls.nodeStates (r.mapping.name i) j).withRow f.boundary).pr q := by
  unfold Parallel.proves
  rw [fn]
  rfl

theorem functions_read {b : Built} {o : Outer} {ss : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o ss = .ok c) :
    c.functions = functionsOf b o (fun n => (c.readings.lookup n).map FunctionReading.view) ∧
      readPointsChecked b o ss = .ok c.points ∧ c.cells = (chapterInput b o c.points.code.base.params).cells := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o ss with
  | error => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact ⟨rfl, rfl, rfl⟩

theorem calls_read (h : (reader g std).Accepts p) :
    let r := project g p
    readCallsChecked r.built r.outer (programSites r.built r.outer) = .ok r.calls := by
  suffices ∀ r, readParallel g p = .ok r →
      readCallsChecked r.built r.outer (programSites r.built r.outer) = .ok r.calls from
    this _ (projected h).1
  intro r read
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g p) (outerOf (builtOf g p))
      (programSites (builtOf g p) (outerOf (builtOf g p))) with
  | error => rw [result] at read; cases read
  | ok calls => rw [result] at read; cases read; exact result

theorem functions (h : (reader g std).Accepts p) :
    let r := project g p
    (reader g std).functions p = functionsOf r.built r.outer
      (fun n => (r.calls.readings.lookup n).map FunctionReading.view) :=
  (functions_read (calls_read h)).1

theorem stateParams_read (g : Given) (std : Modules.DirId) (p : SourceProgram) :
    let r := project g p
    (reader g std).stateParams p = stateParams r.built r.outer r.code.base.params r.input := rfl

theorem own_type (g : Given) (std : Modules.DirId) (p : SourceProgram) (t : Ty) :
    (reader g std).ownType p (MT.owned t) = some t := rfl

end Kernel.ReadProgram

namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq
attribute [local irreducible] project

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem parameterClauses {σ : StateSetting} {sig : EntrySig σ} {d : DeclaredFn σ}
    (ctx : sig.ctx = d.ctx) : ParameterClausesAgree sig d := by
  intro x t mem k kind
  rw [ctx]

theorem signature_context {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty}
    {c : Callable} {sig : EntrySig σ} (read : signatureOf b o σ toTy c = some sig) :
    ∃ d, declaredOf b o σ toTy c = some d ∧ sig.ctx = d.ctx ∧ sig.contract = d.contract ∧
      ParameterClausesAgree sig d := by
  unfold signatureOf at read
  cases h : declaredOf b o σ toTy c with
  | none => rw [h] at read; cases read
  | some d =>
    rw [h] at read
    cases read
    exact ⟨d, rfl, rfl, rfl, parameterClauses rfl⟩

theorem entry_clauses {f : SourceFn} {sig : EntrySig ((reader g std).setting p)}
    (read : ((reader g std).stateParams p).entry f = some sig) :
    ∃ d, ((reader g std).stateParams p).declared f.name = some d ∧
      sig.ctx = d.ctx ∧ sig.contract = d.contract ∧ ParameterClausesAgree sig d := by
  let r := project g p
  change (r.built.callable? f.name).bind (signatureOf r.built r.outer r.input.chapterSetting some) = some sig at read
  obtain ⟨c, found, got⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨d, hd, rest⟩ := signature_context got
  refine ⟨d, ?_, rest⟩
  change (match r.built.callable? f.name with
    | some x => declaredOf r.built r.outer r.input.chapterSetting some x
    | none => (r.outer.app? f.name).bind fun (a,s) => suppliedOf r.input.chapterSetting some a s) = some d
  rw [found]
  exact hd

theorem declaration_context {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty}
    {name : String} {sig : EntrySig σ} {ty : σ.Ty} {written : List σ.Ty}
    (read : declarationOf? b o σ toTy name = some (sig, ty, written)) :
    ∃ d, (match b.callable? name with
      | some c => declaredOf b o σ toTy c
      | none => (o.app? name).bind fun (a,s) => suppliedOf σ toTy a s) = some d ∧
      sig.ctx = d.ctx ∧ ParameterClausesAgree sig d := by
  unfold declarationOf? at read
  cases found : b.callable? name with
  | some c =>
    rw [found] at read
    dsimp only at read
    split at read
    · cases read
    · obtain ⟨x, hs, tail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      cases tail
      obtain ⟨d, hd, ctx, _, agree⟩ := signature_context hs
      exact ⟨d, hd, ctx, agree⟩
  | none =>
    rw [found] at read
    obtain ⟨⟨a,s⟩,app,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨d, hd, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, hs, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases tail
    unfold suppliedSignature at hs
    rw [hd] at hs
    cases hs
    rw [app]
    exact ⟨d, hd, rfl, parameterClauses rfl⟩

theorem declaration_clauses {name : String} {sig : EntrySig ((reader g std).setting p)}
    {ty : ((reader g std).setting p).Ty} {written : List ((reader g std).setting p).Ty}
    (read : (reader g std).declaration p name = some (sig,ty,written)) :
    ∃ d, ((reader g std).stateParams p).declared name = some d ∧
      sig.ctx = d.ctx ∧ ParameterClausesAgree sig d :=
  declaration_context (b := (project g p).built) (o := (project g p).outer)
    (σ := (project g p).input.chapterSetting) (toTy := some) read

theorem rows (g : Given) (std : Modules.DirId) (p : SourceProgram) (name : String) :
    let r := project g p
    ((reader g std).setting p).rowWrites name = rowRegions r.built r.outer .writes name ∧
      ∀ x, ((reader g std).setting p).rowPaths name x =
        (rowRegions r.built r.outer .reads name).filterMap fun (y,region) =>
          if y == x then some region else none :=
  ⟨rfl, fun _ => rfl⟩

end Kernel.ReadProgram

namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq
attribute [local irreducible] project

private theorem input_cells {b : Built} {o : Outer} {prm : RowParams} {I : ChapterInput}
    {inp : ReadBodies.Inputs Ty} (read : bodyInputs b o prm I = some inp) : inp.tc = I.cells := by
  unfold bodyInputs at read
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  rfl

theorem point_params {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) :
    ps.code.base.params =
      ps.bodies.params b.relationInput.cells (rowInputs b o (selectedOf b)) := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    have same := input_cells eq
    generalize Except.mapError _ _ = result at read
    cases result <;> cases read
    dsimp only
    rw [same]
    rfl
  · cases read

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem release_remaining (h : (reader g std).Accepts p) :
    let prm := (reader g std).params p
    let tc := (reader g std).cells p
    let bodies := (project g p).calls.points.bodies
    prm.release = releaseParam tc bodies.edge ∧
      prm.remaining = fun pt act _ => bodies.remaining tc pt act := by
  let r := project g p
  have read := (functions_read (calls_read h)).2
  change r.code.base.params.release = releaseParam r.calls.cells r.calls.points.bodies.edge ∧
    r.code.base.params.remaining = fun pt act _ => r.calls.points.bodies.remaining r.calls.cells pt act
  have eq : r.code.base.params = r.calls.points.bodies.params r.built.relationInput.cells
      (rowInputs r.built r.outer (selectedOf r.built)) := point_params read.1
  have cells : r.calls.cells = r.built.relationInput.cells := read.2
  rw [eq, cells]
  exact ⟨rfl,rfl⟩

theorem once (h : (reader g std).Accepts p) :
    ((reader g std).typing p).SettlesAsRows ((reader g std).params p) ((reader g std).source p) := by
  intro pt k once found
  let r := project g p
  change r.code.base.params.settles r.code.base.source pt k = some once at found
  have eq : r.code.base.params = r.calls.points.bodies.params r.built.relationInput.cells
      (rowInputs r.built r.outer (selectedOf r.built)) :=
    point_params (functions_read (calls_read h)).2.1
  rw [eq] at found
  change r.built.onceAt pt.fn pt.pos k = some once at found
  change (r.built.onceAt pt.fn pt.pos k).getD false = once
  rw [found]
  rfl

/-- Where the reader lists no call through a formal, the whole-run statements
speak of the program (`Reader.CallsDirect`). -/
theorem callsDirect (h : (reader g std).Accepts p) (none_ : (project g p).outer.formals = []) :
    (reader g std).CallsDirect p := by
  let r := project g p
  have eq : r.code.base.params = r.calls.points.bodies.params r.built.relationInput.cells
      (rowInputs r.built r.outer (selectedOf r.built)) :=
    point_params (functions_read (calls_read h)).2.1
  have empty : r.outer.formals = [] := none_
  constructor
  · intro caller offset
    change r.code.base.params.formal caller offset = none
    rw [eq]
    change formalDecls r.built r.outer caller offset = none
    unfold formalDecls
    rw [empty]
    rfl
  · intro caller offset
    change r.outer.formal? caller offset = none
    unfold Outer.formal?
    rw [empty]
    rfl

theorem invariant_formed (h : (reader g std).Accepts p) :
    (builtOf g p).invariantFailures = [] := by
  rw [← (parallelSource (projected h).1).1]
  exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.invariants).1).1

theorem contracts_checked (h : (reader g std).Accepts p) :
    (project g p).contractFailures = [] :=
  (List.append_eq_nil_iff.mp h.invariants).2

theorem declarations_fit (h : (reader g std).Accepts p) : (project g p).declarationsFit = true := by
  have base : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have pass := (Bool.and_eq_true_iff.mp base).2
  unfold complete at pass
  rw [(projected h).1] at pass
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).1

theorem references_fit (h : (reader g std).Accepts p) : (project g p).referencesFit = true := by
  have base : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have pass := (Bool.and_eq_true_iff.mp base).2
  unfold complete at pass
  rw [(projected h).1] at pass
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).2).1

theorem host_calls_fit (h : (reader g std).Accepts p) : (project g p).hostCallsFit = true := by
  have base : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have pass := (Bool.and_eq_true_iff.mp base).2
  unfold complete at pass
  rw [(projected h).1] at pass
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).2).2).2).1

/-- The start of an execution is the first node of body zero, whichever
entry the build selected. -/
theorem entry_node (h : (reader g std).Accepts p) :
    (project g p).code.nodeOf (project g p).calls.points.bodies
      (Code.entry ((reader g std).code p) : SourcePt) = some (0, 0) := by
  have base : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have pass := (Bool.and_eq_true_iff.mp base).2
  unfold complete at pass
  rw [(projected h).1] at pass
  have fit : (project g p).entryRead = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).2).2).2).2
  rw [actual_code]
  exact of_decide_eq_true fit

theorem members_checked (h : (reader g std).Accepts p) :
    (project g p).memberFailures = some [] := by
  have base : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have pass := (Bool.and_eq_true_iff.mp base).2
  unfold complete at pass
  rw [(projected h).1] at pass
  have available : (project g p).memberFailures.isSome = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1).2).1
  have clear : ((project g p).memberFailures.getD []) = [] :=
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.invariants).1).2).1
  cases eq : (project g p).memberFailures with
  | none => rw [eq] at available; contradiction
  | some xs => rw [eq] at clear; exact congrArg some (show xs = [] from clear)

/-- The calls of an accepted program agree with the declared waits, on the
code the reader gives. -/
theorem calls_wait (h : (reader g std).Accepts p) :
    CallsDeclareWaits ((reader g std).code p).base.params ((reader g std).code p).base.source = true := by
  rw [actual_code]
  exact Parallel.waitFailures_nil (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.invariants).1).2).2).2

/-- Each part of each constant's value meets what its type declares. -/
theorem constants_checked (h : (reader g std).Accepts p) :
    (project g p).constantFailures = some [] := by
  have base : (decide (p.stdRoot = std) && complete g p) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.read).1).1
  have pass := (Bool.and_eq_true_iff.mp base).2
  unfold complete at pass
  rw [(projected h).1] at pass
  have available : (project g p).constantFailures.isSome = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1).2).2
  have clear : ((project g p).constantFailures.getD []) = [] :=
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp h.invariants).1).2).2).1
  cases eq : (project g p).constantFailures with
  | none => rw [eq] at available; contradiction
  | some xs => rw [eq] at clear; exact congrArg some (show xs = [] from clear)

end Kernel.ReadProgram

namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq
attribute [local irreducible] project

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

def tyOf (g : Given) (std : Modules.DirId) (p : SourceProgram) :
    (reader g std).BodyTy → ((reader g std).setting p).Ty := MT.owned

theorem tyOf_read (g : Given) (std : Modules.DirId) (p : SourceProgram) (t : Ty) :
    tyOf g std p t = MT.owned t ∧ (reader g std).ownType p (tyOf g std p t) = some t :=
  ⟨rfl, rfl⟩

theorem entry_signature {f : SourceFn} {sig : EntrySig ((reader g std).setting p)}
    (read : ((reader g std).stateParams p).entry f = some sig) :
    let r := project g p
    ∃ c, r.built.callable? f.name = some c ∧
      signatureOf r.built r.outer r.input.chapterSetting some c = some sig ∧
      c.contract r.built.parts r.input.chapterSetting.toRelSetting some = some sig.contract ∧
      sig.fn = c.name ∧ sig.ranges = (c.tree.map writtenRanges).getD [] := by
  let r := project g p
  change (r.built.callable? f.name).bind (signatureOf r.built r.outer r.input.chapterSetting some) = some sig at read
  obtain ⟨c, found, hs⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨c, found, hs, ?_⟩
  unfold signatureOf at hs
  obtain ⟨d, hd, eq⟩ := Option.bind_eq_some_iff.mp hs
  cases eq
  unfold declaredOf at hd
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hc, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨hc, rfl, rfl⟩

theorem cells (h : (reader g std).Accepts p) (fn : String) (j : Nat) :
    ((reader g std).nodeStates p fn j).tc = (reader g std).cells p :=
  (nodeInput (calls_read h) fn j).1

theorem raw (h : (reader g std).Accepts p) (fn : String) (j : Nat) :
    ∀ x y, ((reader g std).nodeStates p fn j).pr (.apart x y) = false :=
  (nodeInput (calls_read h) fn j).2

private theorem edgeReleased {T : Type} {b : Body T} {st : AState T} {scopes : List (List String)}
    {x : String} {t : T} (mem : (x,t) ∈ edgeReleases b st scopes) :
    b.decl? x = some (t,.own) ∧ st.live.contains x = true ∧ ∃ sc ∈ scopes, x ∈ sc.reverse := by
  obtain ⟨sc,scope,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,inside,sel⟩ := List.mem_filterMap.mp h
  cases d : b.decl? z with
  | none => simp [d] at sel
  | some v =>
    rcases v with ⟨ty,mode⟩
    cases mode <;> simp [d] at sel
    obtain ⟨live,rfl,rfl⟩ := sel
    exact ⟨d,by simpa using live,sc,scope,inside⟩

theorem released_owned (h : (reader g std).Accepts p) {pt : SourcePt} {gone : List String} {x : String}
    (mem : x ∈ releasedRoots ((reader g std).params p) pt gone) :
    ∃ t, (((project g p).calls.points.bodies.edge pt gone).1.decl? x = some (t, .own)) ∧
      ((project g p).calls.points.bodies.edge pt gone).2.1.live.contains x = true := by
  unfold releasedRoots at mem
  rw [(release_remaining h).1] at mem
  unfold releaseParam edgeReleasesFor at mem
  obtain ⟨_, inList, selected⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨y,t⟩, release, rfl⟩ := List.mem_map.mp inList
  cases selected
  exact ⟨t,(edgeReleased release).1,(edgeReleased release).2.1⟩

end Kernel.ReadProgram

namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq
attribute [local irreducible] project

theorem release {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) (pt : SourcePt) (act : ActId) (gone : List String)
    (plain : NamesPlain gone) (e) (mem : e ∈ ((reader g std).params p).release pt act gone) :
    e.1.outsideCopies = true := by
  rw [(release_remaining ok).1] at mem
  unfold releaseParam edgeReleasesFor at mem
  obtain ⟨⟨x,t⟩, h, rfl⟩ := List.mem_map.mp mem
  obtain ⟨sc, scope, inside⟩ := (edgeReleased h).2.2
  have gone' : x ∈ gone := by
    change sc ∈ ((project g p).calls.points.bodies.edge pt gone).2.2 at scope
    unfold ReadBodies.ReadBodies.edge at scope
    split at scope
    · contradiction
    · split at scope
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp scope
        have eq : x = y := by simpa using inside
        exact eq.symm ▸ hy
      · contradiction
  change (!x.startsWith copyPrefix) = true
  rw [show x.startsWith copyPrefix = false from plain _ gone']
  rfl

end Kernel.ReadProgram

namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem indexed (h : (reader g std).Accepts p)
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (member : MemberEntry.Indexed ((reader g std).code p) pt s k f m) :
    let r := project g p
    accountsFor r.calls (MemberEntry.context r.code s f m) = true ∧
      memberTransfers encodedMT s.fn m (r.independent s m) =
        memberTransfers id s.fn m (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])) :=
  indexedReading (projected h).1 (projected h).2 member

theorem inventory (h : (reader g std).Accepts p) :
    L3.ProgramInventory (project g p).built.inv := by
  rw [(parallelSource (projected h).1).1]
  exact programInventory g p

theorem no_unread (h : (reader g std).Accepts p) :
    unreadData g p = [] ∧ (project g p).loops.unread = [] ∧
      unreadMembers (project g p).built (project g p).outer (project g p).calls = [] :=
  (parallelSource (projected h).1).2.2.2.2.2 (projected h).2

theorem selected_entry (h : (reader g std).Accepts p) :
    (entryOf g (typedProgram g p)).isSome = true := by
  have clean := (no_unread h).1
  simp only [unreadData, unreadSource, unreadWalk, List.append_eq_nil_iff] at clean
  have last := clean.1.1.2
  split at last
  · assumption
  · contradiction

end Kernel.ReadProgram

namespace Kernel.ReadProgram
local instance : DecidableEq Ty := Ty.decEq
attribute [local irreducible] project

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem parameterClauses_read (g : Given) (std : Modules.DirId) (p : SourceProgram) :
    ∀ f ∈ ((reader g std).source p).fns, ∀ sig, ((reader g std).stateParams p).entry f = some sig →
      ∀ d, ((reader g std).stateParams p).declared f.name = some d → ParameterClausesAgree sig d := by
  intro f _ sig entry d lookup
  obtain ⟨_, got, _, _, clauses⟩ := entry_clauses (g := g) (std := std) (p := p) entry
  rw [lookup] at got
  cases got
  exact clauses

theorem node_name {r : Parallel} {pt : SourcePt} {k j : Nat}
    (found : r.code.nodeOf r.calls.points.bodies pt = some (k,j)) :
    pt.fn = r.mapping.name k ∧ ∃ part, r.calls.points.bodies.parts[k]? = some (pt.fn, some part) := by
  unfold SiteCode.nodeOf at found
  obtain ⟨⟨i,n⟩, first, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_, _, atNode⟩ := Option.bind_eq_some_iff.mp first
  unfold ReadBodies.ReadBodies.nodeAt at atNode
  obtain ⟨_, index, rest⟩ := Option.bind_eq_some_iff.mp atNode
  obtain ⟨part, get, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp rest
  cases eq
  obtain ⟨⟨name,body⟩, here, val⟩ := Option.bind_eq_some_iff.mp get
  change body = some part at val
  subst body
  obtain ⟨lt, same, _⟩ := List.findIdx?_eq_some_iff_getElem.mp index
  rw [List.getElem?_eq_getElem lt] at here
  have named := eq_of_beq same
  rw [Option.some.inj here] at named
  change name = pt.fn at named
  subst name
  have listed := (List.getElem?_eq_getElem lt).trans here
  exact ⟨by simp [Parallel.mapping, listed], part, listed⟩

private theorem part_source {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} (ok : ReadBodies.readBodies inp place = .ok bs)
    {fn : String} {part : ReadBodies.ReadBody Ty} (mem : (fn,some part) ∈ bs.parts) :
    (inp.src.fn? fn).isSome = true := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    obtain ⟨_, h, eq⟩ := List.mem_map.mp mem
    obtain ⟨⟨name,sig⟩, _, rfl⟩ := List.mem_map.mp h
    cases present : inp.src.fn? name with
    | none => simp [present] at eq
    | some =>
      have e : name = fn := congrArg Prod.fst eq
      rw [← e,present]
      rfl
  · cases ok

theorem point_source {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) {fn : String} {part : ReadBodies.ReadBody Ty}
    (mem : (fn,some part) ∈ ps.bodies.parts) : (b.source.fn? fn).isSome = true := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    have src : inp.src = b.source := by
      unfold bodyInputs at eq
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp eq
      cases h
      rfl
    rw [← src]
    split at read
    · cases h : ReadBodies.readBodies inp with
      | error => rw [h] at read; cases read
      | ok => rw [h] at read; cases read; exact part_source h mem
    · cases h : ReadBodies.readLaunched inp ss with
      | error => rw [h] at read; cases read
      | ok =>
        rw [h] at read
        cases read
        unfold ReadBodies.readLaunched at h
        exact part_source h mem
  · cases read

theorem source_node (ok : (reader g std).Accepts p) {pt : SourcePt} {k j : Nat}
    (found : (project g p).code.nodeOf (project g p).calls.points.bodies pt = some (k,j)) :
    pt.fn ≠ suppliedFn := by
  obtain ⟨_,part,get⟩ := node_name (r := project g p) found
  have present := point_source (functions_read (calls_read ok)).2.1 (List.mem_of_getElem? get)
  rw [(parallelSource (projected ok).1).1, show (builtOf g p).source.fn? pt.fn = (sourceOf g p).fn? pt.fn from rfl] at present
  intro eq
  rw [eq, no_supplied_name] at present
  contradiction

theorem site_node (ok : (reader g std).Accepts p) {pt : SourcePt} {k j : Nat}
    (found : (project g p).code.nodeOf (project g p).calls.points.bodies pt = some (k,j)) :
    ((reader g std).layout p).site pt = some ((project g p).mapping.name k,j) := by
  have ne := source_node ok found
  have named := (node_name (r := project g p) found).1
  change (if pt.fn == suppliedFn then none else
    (((project g p).code.nodeOf (project g p).calls.points.bodies pt).map Prod.snd).map (pt.fn, ·)) = _
  simp [ne, found]
  exact named

theorem placed (g : Given) (std : Modules.DirId) (p : SourceProgram) (pt : SourcePt)
    (fn : String) (i : Nat) (site : ((reader g std).layout p).site pt = some (fn,i)) :
    ∃ k j, (project g p).code.nodeOf (project g p).calls.points.bodies pt = some (k,j) := by
  change (if pt.fn == suppliedFn then none else
    (((project g p).code.nodeOf (project g p).calls.points.bodies pt).map Prod.snd).map (pt.fn, ·)) = _ at site
  split at site
  · contradiction
  · obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp site
    obtain ⟨⟨k,j⟩, hit, _⟩ := Option.map_eq_some_iff.mp get
    exact ⟨k,j,hit⟩

theorem named_at (ok : (reader g std).Accepts p) {pt : SourcePt} {k j : Nat}
    (found : (project g p).code.nodeOf (project g p).calls.points.bodies pt = some (k,j)) :
    ((reader g std).layout p).NamedAt ((reader g std).source p) pt ((project g p).mapping.name k) := by
  obtain ⟨name,_⟩ := node_name (r := project g p) found
  have ne := source_node ok found
  refine ⟨fun _ _ eq => eq.symm.trans name, ?_⟩
  intro fn host
  let r := project g p
  change (r.calls.points.layout r.built r.outer).supplied pt = some fn at host
  simp [Points.layout, pointLayout, Prelude.LinkedPoints.linkedAt, Prelude.suppliedPoint?, ne] at host

end Kernel.ReadProgram
