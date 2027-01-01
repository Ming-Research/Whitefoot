module

public import Whitefoot.SafetyPremises.Common
public import Whitefoot.ReadProgram.Library
public import Whitefoot.Prelude.LinkedTurn
public import Whitefoot.OwnProofs.SuppliedCreation

/-! # Ownership points and dispatch on the machine prepared for this run -/

@[expose] public section

namespace Kernel
open Prelude

theorem Reader.startedFor_start {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} (formed : start.Formed) {c : LinkedSites}
    (prepared : R.codeFor src env.inputs = some c) :
    Machine.start (R.startedFor src env start formed prepared) = R.startOf src start :=
  (Reader.execution_parts prepared).2.2.2.1 start

namespace ReadProgram

local instance : DecidableEq Ty := Ty.decEq

private theorem signatureNames {A B : Type} {xs : List A} {ys : List (String × B)}
    {read : A → Option (String × B)} (name : A → String)
    (keeps : ∀ x y, read x = some y → y.1 = name x) (ok : xs.mapM read = some ys) :
    ys.map Prod.fst = xs.map name := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, hit, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨zs, rest, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rw [List.map_cons, List.map_cons, keeps _ _ hit, ih rest]

private theorem inputNames {b : Built} {o : Outer} {prm : RowParams} {I : ChapterInput}
    {inp : ReadBodies.Inputs Ty} (ok : bodyInputs b o prm I = some inp) :
    inp.sigs.map Prod.fst = (functionsOf b o (fun _ => none)).map (·.name) := by
  unfold bodyInputs at ok
  obtain ⟨sigs, read, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine signatureNames (fun f : Fn Ty RelClause => f.name) ?_ read
  intro f y hit
  split at hit
  · obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    rfl
  · obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    rfl

private theorem bodyNames {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} (ok : ReadBodies.readBodies inp place = .ok bs) :
    bs.parts.map Prod.fst = inp.sigs.map Prod.fst ∧ bs.parts.length = bs.prog.length := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok <;> cases ok
  constructor
  · simp only [List.map_map]
    apply List.map_congr_left
    rintro ⟨_, _⟩ _
    rfl
  · simp only [List.length_map]

private theorem placedNames {inp : ReadBodies.Inputs Ty} {sites : List SourceSite}
    {bs : ReadBodies.ReadBodies Ty}
    (ok : (if sites.isEmpty then ReadBodies.readBodies inp else
      ReadBodies.readLaunched inp sites) = .ok bs) :
    bs.parts.map Prod.fst = inp.sigs.map Prod.fst ∧ bs.parts.length = bs.prog.length := by
  split at ok
  · exact bodyNames ok
  · unfold ReadBodies.readLaunched at ok
    dsimp only at ok
    have same := bodyNames ok
    exact same

def Points.Numbered (ps : Points) (b : Built) (o : Outer) : Prop :=
  ps.bodies.parts.map Prod.fst = (functionsOf b o (fun _ => none)).map (·.name) ∧
  ps.bodies.parts.length = ps.bodies.prog.length

private theorem numberedPoints {b : Built} {o : Outer} {sites : List SourceSite} {ps : Points}
    (read : readPointsChecked b o sites = .ok ps) : ps.Numbered b o := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp ok
    have names := inputNames ok
    generalize h : (if sites.isEmpty then ReadBodies.readBodies inp else
      ReadBodies.readLaunched inp sites) = result at read
    cases result with
    | error => cases read
    | ok bs =>
      cases read
      have eq := placedNames (inp := inp) (sites := sites) h
      exact ⟨eq.1.trans names, eq.2⟩
  · cases read

private theorem numberedCalls {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked b o sites = .ok calls) : calls.points.Numbered b o := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error e => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact numberedPoints ps

namespace Parallel

variable {r : Parallel} {src : SourceProgram} {g : Given}

theorem numbered (read : readParallel g src = .ok r) :
    r.calls.points.Numbered r.built r.outer ∧ r.outer = outerOf r.built := by
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g src) (outerOf (builtOf g src))
      (programSites (builtOf g src) (outerOf (builtOf g src))) with
  | error e => rw [result] at read; cases read
  | ok calls => rw [result] at read; cases read; exact ⟨numberedCalls result, rfl⟩

def declarationIndex (r : Parallel) (name : String) :=
  r.calls.points.bodies.parts.findIdx? (·.1 == name)

theorem declared (read : readParallel g src = .ok r) {app : Application}
    (mem : app ∈ r.outer.apps.map Prod.fst) :
    ∃ fn, r.declarationIndex app.id = some fn ∧ (r.calls.points.bodies.prog[fn]?).isSome = true := by
  obtain ⟨⟨names, size⟩, outer⟩ := numbered read
  obtain ⟨⟨a, s⟩, hit, rfl⟩ := List.mem_map.mp mem
  have same := (application_named (b := r.built) (a := a) (s := s) (by rw [← outer]; exact hit)).2
  have named : a.id ∈ r.calls.points.bodies.parts.map Prod.fst := by
    rw [names]
    exact List.mem_map.mpr ⟨s.fn, List.mem_append_right _ (List.mem_map.mpr ⟨(a,s), hit, rfl⟩), same⟩
  change ∃ fn, r.declarationIndex a.id = some fn ∧ (r.calls.points.bodies.prog[fn]?).isSome = true
  unfold declarationIndex
  cases idx : r.calls.points.bodies.parts.findIdx? (·.1 == a.id) with
  | none =>
    obtain ⟨p, member, eq⟩ := List.mem_map.mp named
    have miss := List.findIdx?_eq_none_iff.mp idx p member
    simp [eq] at miss
  | some fn =>
    have lt := (List.findIdx?_eq_some_iff_getElem.mp idx).1
    rw [size] at lt
    exact ⟨fn, rfl, by rw [List.getElem?_eq_getElem lt]; rfl⟩

def creation (d : Definition SourcePt) : Option (String × Ty) := do
  let sel ← d.selected
  let name := sel.fn.name
  match name with
  | "decision_cell_new" => return (name, Ty.prelude "DecisionState" [])
  | "shared_new" | "frozen_new" =>
    let [p] := sel.fn.boundary.params | none
    return (name, p.type)
  | _ => none

def markAt (r : Parallel) (c : LinkedSites) (pt : SourcePt) : Option (SuppliedPoint Ty) := do
  let (i, first) ← suppliedPoint? pt
  let (name, _) ← suppliedRow? c.definitions pt
  let fn ← r.declarationIndex name
  return ⟨fn, i, first, if first then c.definitions[i]?.bind creation else none⟩

def linkedNodes (r : Parallel) (c : LinkedSites) (base : NodeMap SourcePt Ty) : NodeMap SourcePt Ty :=
  { base with
    node := fun pt => if pt.fn = suppliedFn then none else r.code.nodeOf r.calls.points.bodies pt
    memberEnd := fun pt => if pt.fn = suppliedFn then none else r.code.memberEndNode r.calls.points.bodies pt
    supplied := r.markAt c }

variable {R : Reader} {formal : String → Nat → Option String}
  {S : Realized (Started LinkedSites) SourcePt Ty}

/-- The site alternative of dispatch rules out an operation at this
point only. Earlier frames may already have recorded changes. -/
theorem siteNoWindow {c : Started LinkedSites} {f : Frame SourcePt}
    (site : suppliedRow? c.code.definitions f.point = none) (rest : List (Frame SourcePt)) :
    appliesNoWindow c f rest = true := by
  cases rest with
  | nil => rfl
  | cons g gs =>
    change (Code.windowEntry c.code f.point g.point).isNone = true
    suffices Code.windowEntry c.code f.point g.point = none by rw [this]; rfl
    change (do
      let (j, true) ← suppliedPoint? f.point | none
      let defn ← c.code.definitions[j]?
      defn.windowEntry (!c.code.indirect g.point)) = none
    cases phase : suppliedPoint? f.point with
    | none => rfl
    | some pair =>
      rcases pair with ⟨i, first⟩
      cases first with
      | false => rfl
      | true =>
        cases hit : c.code.definitions[i]? with
        | none => simp [hit]
        | some d => simp [suppliedRow?, phase, hit] at site

/-- Dispatch from the actual row, including private continuations. The
source alternative uses the linked parameters and the original sites. -/
theorem dispatch (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (prepared : R.codeFor src S.env.inputs = some S.code.code)
    (prog : S.prog = r.calls.points.bodies.prog)
    {base : NodeMap SourcePt Ty} (nodes : S.nodeOf = r.linkedNodes S.code.code base)
    (f : Frame SourcePt) :
    (suppliedRow? S.code.code.definitions f.point = none ∧
      Code.rowAt S.code f.point f.act = Code.rowAt S.code.code.sites f.point f.act) ∨
    ∃ mark, LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark := by
  rcases S.code.code.rowAt_cases f.point f.act with site | ⟨name, row, found, _⟩
  · exact .inl site
  right
  have link := (Reader.execution_parts prepared).1
  rw [library] at link
  obtain ⟨i, d, hit, named, whereAt⟩ := suppliedRow?_origin found
  obtain ⟨app, sel, orig, index, _, _, rfl⟩ := linkDefinitions_at link hit
  have eq : app.id = name := named
  obtain ⟨fn, decl, body⟩ := declared read (app := app) (List.mem_of_getElem? index)
  rw [eq] at decl
  have phase : ∃ first, suppliedPoint? f.point = some (i, first) ∧ f.point.fn = suppliedFn := by
    rcases whereAt with ⟨pt, _⟩ | ⟨pt, _⟩
    · rw [pt]; exact ⟨true, rfl, rfl⟩
    · rw [pt]; exact ⟨false, rfl, rfl⟩
  obtain ⟨first, atPoint, reserved⟩ := phase
  refine ⟨⟨fn, i, first, if first then S.code.code.definitions[i]?.bind creation else none⟩,
    ?_, ?_, ?_, atPoint, ?_, rfl, rfl, link, name, row, found, decl⟩
  · rw [nodes]; simp [linkedNodes, reserved]
  · rw [nodes]; simp [linkedNodes, reserved]
  · rw [nodes]
    change r.markAt S.code.code f.point = _
    simp [markAt, atPoint, found, decl]
  · rw [prog]; exact body

/-- A real continuation fixes both marks. Its entry may create an object,
but the continuation never carries a second creation. -/
theorem resumeMarks {c : LinkedSites} {base : NodeMap SourcePt Ty}
    {i fn : Nat} {name : String} {after : ActId → Row SourcePt}
    (found : suppliedRow? c.definitions (resumePt i) = some (name, after))
    (decl : r.declarationIndex name = some fn) :
    ∃ created, (r.linkedNodes c base).supplied (suppliedPt i) = some ⟨fn, i, true, created⟩ ∧
      (r.linkedNodes c base).supplied (resumePt i) = some ⟨fn, i, false, none⟩ := by
  have lookup := found
  rw [suppliedRow?_resume] at lookup
  obtain ⟨d, hit, lookup⟩ := Option.bind_eq_some_iff.mp lookup
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp lookup
  have named := (Prod.mk.inj eq).1
  have entry : suppliedRow? c.definitions (suppliedPt i) = some (name, d.first) := by
    rw [suppliedRow?_entry, hit, Option.map_some, named]
  refine ⟨creation d, ?_, ?_⟩
  · have phase : suppliedPoint? (suppliedPt i) = some (i, true) := rfl
    simp [linkedNodes, markAt, phase, entry, decl, hit]
  · have phase : suppliedPoint? (resumePt i) = some (i, false) := rfl
    simp [linkedNodes, markAt, phase, found, decl]

theorem continuation {base : NodeMap SourcePt Ty} (nodes : S.nodeOf = r.linkedNodes S.code.code base)
    {f : Frame SourcePt} {mark : SuppliedPoint Ty}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    {m : Machine SourcePt} {st : Strand SourcePt} {u es ctl n}
    (ran : S.result m st f = .ok u es ctl) (edge : n ∈ ctl.continuations) :
    S.nodeOf n = none ∧ S.nodeOf.functionAt n = S.nodeOf.functionAt f.point ∧
      S.nodeOf.creationResume mark.instanceIndex f.point n = true := by
  obtain ⟨name, decl, turn⟩ := statement.turn
  obtain ⟨defs, i, after, linked, pt, next, found⟩ := turn.continuation ran edge
  have same : defs = S.code.code.definitions := Option.some.inj (linked.symm.trans statement.linked)
  subst defs
  have phase := statement.phase
  rw [pt] at phase
  change some (i, true) = some (mark.instanceIndex, mark.entry) at phase
  have index := (Prod.mk.inj (Option.some.inj phase)).1
  rw [next] at found
  obtain ⟨created, entry, resume⟩ := resumeMarks (c := S.code.code) (base := base) found decl
  have absent : S.nodeOf.node (suppliedPt i) = none := by rw [nodes]; rfl
  have last : S.nodeOf.node (resumePt i) = none := by rw [nodes]; rfl
  rw [← nodes] at entry resume
  rw [pt, next, ← index]
  exact ⟨last, by simp [NodeMap.functionAt, absent, last, entry, resume],
    by simp [NodeMap.creationResume, absent, last, entry, resume]⟩

/-- The ownership creation mark reads the original specialization, even
when the definition is installed under an instance name. -/
theorem creationAt {base : NodeMap SourcePt Ty} (nodes : S.nodeOf = r.linkedNodes S.code.code base)
    {f : Frame SourcePt} {mark : SuppliedPoint Ty}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark) (first : mark.entry = true)
    {app : Application} {sel : Specialization} {kind : ObjKind} {ty : Ty}
    (index : (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    (creator : sel.fn.name = kind.creatorName)
    (payload : match kind with
      | .word => ty = Ty.prelude "DecisionState" []
      | _ => ∃ p, sel.fn.boundary.params = [p] ∧ ty = p.type) :
    S.nodeOf.creationType S.prog f.point kind = some ty := by
  obtain ⟨orig, _, hit⟩ := linkDefinitions_selected statement.linked index chosen
  obtain ⟨name, row, found, decl⟩ := statement.lookup
  have marked := statement.marked
  rw [nodes] at marked
  change r.markAt S.code.code f.point = some mark at marked
  have phase := statement.phase
  rw [first] at phase
  have data := congrArg (Option.map (fun m : SuppliedPoint Ty => m.creation)) marked
  simp [markAt, phase, found, decl, hit] at data
  have info : mark.creation = some (kind.creatorName, ty) := by
    rw [← data]
    cases kind with
    | word =>
      change ty = Ty.prelude "DecisionState" [] at payload
      simp [creation, creator, ObjKind.creatorName, payload]
    | shared | frozen =>
      obtain ⟨p, params, rfl⟩ := payload
      simp [creation, creator, ObjKind.creatorName, params]
  unfold NodeMap.creationType
  rw [statement.absent, statement.marked]
  simp [first, info, guard]

theorem windowAt (library : R.library src = r.library formal)
    (prepared : R.codeFor src S.env.inputs = some S.code.code)
    {f caller : Frame SourcePt} {mark : SuppliedPoint Ty}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark) (first : mark.entry = true)
    {app : Application} {sel : Specialization} {row : WindowRow}
    (index : (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    {token : Nat} (found : token ∈ r.code.returnTokens caller.point)
    (agree : ∀ k ∈ r.code.returnTokens caller.point,
      (formal caller.point.fn k).isSome = (formal caller.point.fn token).isSome) :
    Code.windowEntry S.code f.point caller.point = some (row.op,
      sel.fn.boundary.params.filterMap (fun p =>
        if p.mode == .ref || row.op == .freeEmpty then some p.name else none),
      !(formal caller.point.fn token).isSome) := by
  rw [statement.window first index chosen lookup caller, Reader.codeFor_origin prepared, library]
  exact congrArg (fun bit : Bool => some (row.op,
    sel.fn.boundary.params.filterMap (fun p =>
      if p.mode == .ref || row.op == .freeEmpty then some p.name else none), !bit))
    (SiteCode.indirectAt_token found agree)

end Parallel
end ReadProgram
end Kernel

namespace Kernel.ReadProgram.Parallel
open Prelude

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {c : LinkedSites}

/-- Use the witness's valuation, answers and cells at the reader's body
type. Only the node map is extended with the actual instance table. -/
def preparedRun (r : Parallel) (w : Witness R) (types : R.BodyTy = Ty)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c) :
    Realized (Started LinkedSites) SourcePt Ty where
  code := R.startedFor src env start formed prepared
  env := env
  tc := cast (congrArg TypeCells types) (R.cells src)
  pr := cast (congrArg (fun T => Nat → Nat → Query T → Bool) types) (R.answers src)
  prog := cast (congrArg OwnProgram types) (R.bodies src)
  nodeOf := r.linkedNodes c (cast (congrArg (NodeMap SourcePt) types) w.nodeOf)
  val := w.ownVal

/-- The body agreement comes from the reader. The successful link
fixes the executable code and the node map for this very execution.
The equivalence leaves the entire list of machines unchanged. -/
theorem preparedAttempt (r : Parallel) (w : Witness R) (types : R.BodyTy = Ty)
    (bodies : cast (congrArg OwnProgram types) (R.bodies src) = r.calls.points.bodies.prog)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c) :
    let S := r.preparedRun (env := env) w types formed prepared
    R.codeFor src S.env.inputs = some S.code.code ∧
    S.prog = r.calls.points.bodies.prog ∧
    S.nodeOf = r.linkedNodes S.code.code (cast (congrArg (NodeMap SourcePt) types) w.nodeOf) ∧
    ∀ ms, Execution S.code S.env ms ↔
      ExecutionFrom S.code.code S.env (R.startOf src S.code.start) ms := by
  refine ⟨prepared, bodies, rfl, ?_⟩
  intro ms
  let code := R.startedFor src env start formed prepared
  change Execution code env ms ↔ ExecutionFrom c env (R.startOf src start) ms
  rw [← (Reader.execution_parts prepared).2.2.2.1 start]
  exact (executionFrom_started (c := code) (env := env) ms).symm

#print axioms preparedAttempt

end Kernel.ReadProgram.Parallel
