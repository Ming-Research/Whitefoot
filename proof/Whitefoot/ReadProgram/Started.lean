module

public import Whitefoot.SafetyPremises.Common
public import Whitefoot.ReadProgram.Library
public import Whitefoot.Prelude.LinkedTurn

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
  split at ok <;> cases ok
  constructor
  · simp only [List.map_map, Function.comp_def]
  · simp only [List.length_map]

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
      have eq : bs.parts.map Prod.fst = inp.sigs.map Prod.fst ∧ bs.parts.length = bs.prog.length := by
        split at h
        · exact bodyNames h
        · unfold ReadBodies.readLaunched at h
          exact bodyNames h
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
