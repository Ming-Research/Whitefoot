module

public import Whitefoot.ReadProgram.ReaderLinks
public import Whitefoot.ViewsProof.Program

/-! # The build selection and the first callable [PROG-3, MOD-9] -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations

open Modules (Inst DeclRef)

private theorem dedupFirst (i : Inst) (is : List Inst) :
    ∃ rest, Modules.dedup (i :: is) = i :: rest := by
  suffices ∀ tail : List Inst, ∃ rest, is.foldl
      (fun acc x => if acc.contains x then acc else acc ++ [x]) (i :: tail) = i :: rest by
    exact this []
  induction is with
  | nil => exact fun tail => ⟨tail, rfl⟩
  | cons x xs ih =>
    intro tail
    rw [List.foldl_cons]
    split
    · exact ih tail
    · exact ih (tail ++ [x])

private theorem walkFirst (pr : Modules.Params) (p : Modules.Program)
    (i : Inst × Option Nat) (fuel : Nat) (queue : List Nat) (tail : List (Inst × Option Nat)) :
    ∃ rest, (Modules.closureLoop pr p fuel queue (i :: tail)).1 = i :: rest := by
  induction fuel generalizing queue tail with
  | zero => cases queue <;> exact ⟨tail, rfl⟩
  | succ n ih =>
    cases queue with
    | nil => exact ⟨tail, rfl⟩
    | cons q qs =>
      rw [Modules.closureLoop]
      split
      · exact ih qs tail
      · simp only [List.cons_append]
        exact ih _ _

theorem selectedFirst {g : Given} {p : Modules.Program} {r : DeclRef}
    (selected : entryOf g p = some r) :
    ∃ rest, instancesOf g p = ⟨r, [], []⟩ :: rest := by
  have first : ∃ rest, roots g p = ⟨r, [], []⟩ :: rest := by
    unfold roots
    rw [selected]
    exact dedupFirst _ _
  obtain ⟨tail, head⟩ := first
  unfold instancesOf walk
  rw [head, List.map_cons]
  obtain ⟨rest, reached⟩ := walkFirst g.modules p (⟨r, [], []⟩, none) g.fuel
    (List.range (tail.length + 1)) (tail.map (·, none))
  exact ⟨rest.map Prod.fst, congrArg (List.map Prod.fst) reached⟩

private theorem firstMapped {A B : Type} {xs : List A} {f : A → Option B}
    {x : A} {y : B} (first : ∃ rest, xs = x :: rest) (made : f x = some y) :
    ∃ rest, xs.filterMap f = y :: rest := by
  obtain ⟨rest, rfl⟩ := first
  exact ⟨rest.filterMap f, by rw [List.filterMap_cons, made]⟩

/-- A successful source lookup of main gives the build-selected instance,
its definition and the head of the very same callable table. -/
theorem processCallable {g : Given} {src : SourceProgram} {f : SourceFn}
    (found : (builtOf g src).source.fn? "main" = some f) :
    ∃ r c rest, entryOf g (typedProgram g src) = some r ∧
      (builtOf g src).callables = c :: rest ∧ c.name = "main" ∧
      c.inst = ⟨r, [], []⟩ ∧ c.bodied = true ∧
      ∃ m file d, Modules.definitionOf (ReadRecords.readProgram src) r = some (m,file,d) := by
  have main : f.name = "main" := by simpa using List.find?_some found
  obtain ⟨t, ht, fn, rfl⟩ := functions g src f (List.mem_of_find?_eq_some found)
  obtain ⟨c, hc, name, _, body, m, file, d, _, defn, _⟩ := callable (g := g) (p := src) ht fn
  have named := name.trans main
  have mem := List.mem_of_find?_eq_some hc
  unfold builtOf assembledOf at mem
  obtain ⟨i, _, made⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨_,_,_⟩, _, built⟩ := Option.bind_eq_some_iff.mp made
  have key := keyOf built
  have spelled : (partsOf g src).name i = "main" := key.1.symm.trans named
  change (match entryOf g (typedProgram g src) with
    | some r => ReadRecords.unitName ⟨r, [], []⟩ i
    | none => ReadRecords.instanceName i) = "main" at spelled
  cases selected : entryOf g (typedProgram g src) with
  | none =>
    rw [selected] at spelled
    exact absurd spelled (ReadRecords.instanceName_apart i (by decide))
  | some r =>
    rw [selected] at spelled
    have eq : i = ⟨r, [], []⟩ := ReadRecords.unitName_main.mp spelled
    have actual := key.2.2.2.1.trans eq
    rw [actual] at defn
    have first : ∃ rest, (builtOf g src).callables = c :: rest := by
      unfold builtOf assembledOf
      refine firstMapped ?_ made
      rw [eq]
      exact selectedFirst selected
    obtain ⟨rest, head⟩ := first
    exact ⟨r,c,rest,rfl,head,named,actual,body,m,file,d,defn⟩

private theorem zipModes (xs : List (String × MT)) :
    ((xs.zip xs).map fun (p,x,t) => (x,t,p.2.isRef)).map (fun p => (p.1,p.2.2)) =
      xs.map (fun p => (p.1,p.2.isRef)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zip_cons_cons, List.map_cons, ih]

private theorem boundaryModes {ps : List (String × MT)} {bs : List (BoundaryParam Ty)}
    (made : (ps.mapM fun x => match x.2 with
      | .owned t => some ({ name := x.1, mode := .owned, type := t } : BoundaryParam Ty)
      | .ref (.one t) => some { name := x.1, mode := .ref, type := t }
      | .ref (.run p e) => some { name := x.1, mode := .rangeRef, type := .run p e }
      | _ => none) = some bs) :
    ps.map (fun p => (p.1,p.2.isRef)) =
      bs.map (fun p => (p.name, p.mode != .owned)) := by
  induction ps generalizing bs with
  | nil => cases made; rfl
  | cons x ps ih =>
    rw [List.mapM_cons] at made
    obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨rest, tail, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [List.map_cons, List.map_cons, ih tail]
    obtain ⟨n,t⟩ := x
    cases t with
    | unread => cases first
    | owned => cases first; rfl
    | ref k => cases k <;> cases first <;> rfl

/-- The source signature and ownership boundary read the same names and
modes. This also covers both kinds of reference in non-entry functions. -/
theorem signatureBodyModes {b : Built} {o : Outer} {J : ChapterInput} {c : Callable}
    {sig : EntrySig J.chapterSetting} {bd : Boundary Ty RelClause}
    (entry : signatureOf b o J.chapterSetting some c = some sig)
    (boundary : b.boundary? c = some bd) :
    sig.params.map (fun p => (p.1,p.2.2)) =
      bd.bodyParams.map (fun p => (p.1,p.2.2 == .ref)) := by
  obtain ⟨d, decl, eq⟩ := Option.bind_eq_some_iff.mp entry
  cases eq
  unfold declaredOf at decl
  erw [allParams J] at decl
  obtain ⟨_, copy, more⟩ := Option.bind_eq_some_iff.mp decl
  cases copy
  obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp more
  cases more
  unfold Built.boundary? Callable.boundary at boundary
  obtain ⟨bs, made, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  cases boundary
  refine (zipModes c.params).trans ((boundaryModes made).trans ?_)
  change _ = (bs.map fun p => (p.name,p.type,if p.mode == .owned then BindMode.own else .ref)).map
    (fun p => (p.1,p.2.2 == .ref))
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨_, mode, _⟩ := p
  cases mode <;> rfl

private theorem readBoundary {b : Built} {o : Outer} {ps : Points} {I : ChapterInput} {inputs : InputAt} {prog : Prog Ty RelClause}
    {f : SourceFn} {c : Callable} {v : CheckedBody I.cells b ps inputs f.name}
    (found : b.callable? f.name = some c)
    (read : readFunction ps b o I inputs prog f = some v) :
    ∃ bd, b.boundary? c = some bd := by
  obtain ⟨r, record, more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨bd, boundary, _⟩ := Option.bind_eq_some_iff.mp more
  have record := r.property
  have boundary := bd.property
  unfold recordBody at record
  obtain ⟨caller, lookup, record⟩ := Option.bind_eq_some_iff.mp record
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain ⟨⟨_,_,_⟩, _, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
  cases record
  exact ⟨bd.val, boundary⟩

private theorem noFailures {A : Type} {xs : List A} (ok : ¬ (!xs.isEmpty) = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => exact (ok rfl).elim

private theorem checkedFunction {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    {f : SourceFn} {c : Callable}
    (read : readCallsChecked b o sites = .ok calls)
    (mem : f ∈ b.source.fns) (found : b.callable? f.name = some c) :
    (∃ bd, b.boundary? c = some bd) ∧ ∃ v, calls.readings.lookup f.name = some v := by
  unfold readCallsChecked at read
  cases hp : readPointsChecked b o sites with
  | error => rw [hp] at read; cases read
  | ok ps =>
    rw [hp] at read
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    rename_i good
    cases read
    have clear := noFailures good
    let I := chapterInput b o ps.code.base.params
    let get := readFunction ps b o I (ps.inputs b o I) (functionsOf b o fun _ => none)
    let results : List (ResultAt I.cells b ps (ps.inputs b o I)) :=
      b.source.fns.map fun a => ⟨a.name, get a⟩
    have inside : (⟨f.name, get f⟩ : ResultAt I.cells b ps (ps.inputs b o I)) ∈ results :=
      List.mem_map.mpr ⟨f, mem, rfl⟩
    have ok := List.filterMap_eq_nil_iff.mp clear _ inside
    cases result : get f with
    | none => rw [result] at ok; contradiction
    | some v =>
      refine ⟨readBoundary found result, ?_⟩
      let rows := readingsOf results
      have listed : (f.name, v.val) ∈ rows :=
        List.mem_filterMap.mpr ⟨_, inside, by
          change (get f).map (fun x => (f.name, x.val)) = _
          rw [result]; rfl⟩
      change ∃ x, rows.lookup f.name = some x
      cases lookup : rows.lookup f.name with
      | some x => exact ⟨x, rfl⟩
      | none =>
        have missing := List.lookup_eq_none_iff.mp lookup _ listed
        simp at missing

/-- The same process instance supplies the first callable, the boundary
and the function body used for the call judgment. -/
theorem processFunction {g : Given} {src : SourceProgram} {o : Outer}
    {sites : List SourceSite} {calls : CallReading} {f : SourceFn}
    (read : readCallsChecked (builtOf g src) o sites = .ok calls)
    (found : (builtOf g src).source.fn? "main" = some f) :
    ∃ r c rest bd fn v, entryOf g (typedProgram g src) = some r ∧
      (builtOf g src).callables = c :: rest ∧ c.name = "main" ∧
      c.inst = ⟨r, [], []⟩ ∧ c.bodied = true ∧ (builtOf g src).boundary? c = some bd ∧
      calls.functions.fn? "main" = some fn ∧ fn.boundary = bd ∧ fn.body = some v ∧
      ∀ (J : ChapterInput) sig,
        ((builtOf g src).callable? f.name).bind (signatureOf (builtOf g src) o J.chapterSetting some) = some sig →
        sig.params.map (fun p => (p.1,p.2.2)) = bd.bodyParams.map (fun p => (p.1,p.2.2 == .ref)) := by
  obtain ⟨r,c,rest,selected,head,name,inst,body,_⟩ := processCallable found
  have main : f.name = "main" := by simpa using List.find?_some found
  have lookup : (builtOf g src).callable? f.name = some c := by
    simp [Built.callable?, head, name, main]
  obtain ⟨⟨bd, boundary⟩, v, hv⟩ := checkedFunction read (List.mem_of_find?_eq_some found) lookup
  rw [main] at hv
  refine ⟨r,c,rest,bd,⟨"main", bd, some v.view, false⟩,v.view,selected,head,name,inst,body,boundary,
    ?_,rfl,rfl,?_⟩
  · rw [(callFunctions read).1]
    simp [functionsOf, head, body, boundary, name, Prog.fn?, hv]
  · intro J sig entry
    rw [lookup, Option.bind_some] at entry
    exact signatureBodyModes (J := J) entry boundary

private theorem firstSignature {b : Built} {o : Outer} {prm I} {inp : ReadBodies.Inputs Ty}
    {c rest bd} (head : b.callables = c :: rest) (name : c.name = "main")
    (body : c.bodied = true) (boundary : b.boundary? c = some bd)
    (made : bodyInputs b o prm I = some inp) :
    ∃ sig tail, inp.sigs = ("main", sig) :: tail := by
  obtain ⟨sigs, listed, eq⟩ := Option.bind_eq_some_iff.mp made
  cases eq
  simp only [functionsOf, head, List.filterMap_cons, body, ite_true, boundary,
    Option.map_some, List.cons_append, List.mapM_cons, name] at listed
  obtain ⟨pair, first, more⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨tail, _, eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  split at first
  · obtain ⟨_, _, first⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_, _, first⟩ := Option.bind_eq_some_iff.mp first
    cases first
    exact ⟨_, tail, rfl⟩
  · obtain ⟨_, _, first⟩ := Option.bind_eq_some_iff.mp first
    cases first
    exact ⟨_, tail, rfl⟩

local instance : DecidableEq Ty := Ty.decEq

private theorem firstPart {inp : ReadBodies.Inputs Ty} {place bodies sig tail}
    (read : ReadBodies.readBodies inp place = .ok bodies)
    (head : inp.sigs = ("main", sig) :: tail) :
    (bodies.parts[0]?.map Prod.fst).getD "" = "main" := by
  unfold ReadBodies.readBodies at read
  dsimp only at read
  split at read <;> cases read
  simp [head]

private theorem launchedFirst {inp : ReadBodies.Inputs Ty} {sites bodies sig tail}
    (read : ReadBodies.readLaunched inp sites = .ok bodies)
    (head : inp.sigs = ("main", sig) :: tail) :
    (bodies.parts[0]?.map Prod.fst).getD "" = "main" := by
  unfold ReadBodies.readLaunched at read
  dsimp only at read
  apply firstPart (sig := sig) (tail := tail) read
  exact head

private theorem pointsFirst {b : Built} {o : Outer} {sites : List SourceSite} {ps : Points}
    {c rest bd} (head : b.callables = c :: rest) (name : c.name = "main")
    (body : c.bodied = true) (boundary : b.boundary? c = some bd)
    (read : readPointsChecked b o sites = .ok ps) :
    (ps.bodies.parts[0]?.map Prod.fst).getD "" = "main" := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp made
    obtain ⟨sig, tail, first⟩ := firstSignature head name body boundary made
    cases result : (if sites.isEmpty then ReadBodies.readBodies inp else ReadBodies.readLaunched inp sites) with
    | error => rw [result] at read; cases read
    | ok bodies =>
      rw [result] at read
      cases read
      split at result
      · exact firstPart result first
      · exact launchedFirst result first
  · cases read

/-- The name at body index zero is selected before any call view
comparison. Launch placement changes rows but preserves this index. -/
theorem processIndex {g : Given} {src : SourceProgram} {o : Outer}
    {sites : List SourceSite} {calls : CallReading} {f : SourceFn}
    (read : readCallsChecked (builtOf g src) o sites = .ok calls)
    (found : (builtOf g src).source.fn? "main" = some f) :
    (calls.points.bodies.parts[0]?.map Prod.fst).getD "" = "main" := by
  obtain ⟨_, c, rest, bd, _, _, _, head, name, _, body, boundary, _⟩ := processFunction read found
  unfold readCallsChecked at read
  cases hp : readPointsChecked (builtOf g src) o sites with
  | error => rw [hp] at read; cases read
  | ok ps =>
    rw [hp] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact pointsFirst head name body boundary hp

/-- Match the entry signature to the ownership body selected by the
actual numbering, including launches that change the placement of rows. -/
theorem processModes {g : Given} {src : SourceProgram} {r : Parallel} {vm : ViewMap}
    {b : Body Ty} {sig : EntrySig r.input.chapterSetting}
    (read : readParallel g src = .ok r)
    (entry : (r.code.base.source.fn? "main").bind r.params.entry = some sig)
    (number : vm.name 0 = (r.calls.points.bodies.parts[0]?.map Prod.fst).getD "")
    (signatures : signaturesAgree r.calls.points.bodies.prog r.calls.functions vm = true)
    (first : r.calls.points.bodies.prog[0]? = some b) :
    vm.name 0 = "main" ∧
    sig.params.map (fun p => (p.1,p.2.2)) = b.params.map (fun p => (p.1,p.2.2 == .ref)) := by
  obtain ⟨built, _, calls, source, _⟩ := parallelOrigin read
  obtain ⟨f, found, got⟩ := Option.bind_eq_some_iff.mp entry
  change (r.built.callable? f.name).bind
    (signatureOf r.built r.outer r.input.chapterSetting some) = some sig at got
  rw [source, built] at found
  rw [built] at calls got
  have index := number.trans (processIndex calls found)
  obtain ⟨_, _, _, bd, fn, _, _, _, _, _, _, _, lookup, eq, _, modes⟩ :=
    processFunction calls found
  rw [← index] at lookup
  have checked := ViewsProof.functionsAll_at signatures first lookup
  try dsimp only at checked
  have params : b.params = fn.boundary.bodyParams :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  rw [params, eq]
  exact ⟨index, modes r.input sig got⟩

end Kernel.ReadProgram.Declarations

#print axioms Kernel.ReadProgram.Declarations.processCallable
#print axioms Kernel.ReadProgram.Declarations.signatureBodyModes
#print axioms Kernel.ReadProgram.Declarations.processFunction
#print axioms Kernel.ReadProgram.Declarations.processIndex
#print axioms Kernel.ReadProgram.Declarations.processModes
