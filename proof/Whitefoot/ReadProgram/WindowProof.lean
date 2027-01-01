module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.ChapterSettingProof.RowWindows
public import Whitefoot.WriteActs

/-! # The PRE-1 record of each application (OP-17) -/

@[expose] public section


namespace Kernel.ReadProgram

open WindowRecords

def refIndices (ps : List Modules.Param) (n : Nat := 0) :=
  (ps.zipIdx n).filterMap fun (p, i) => if p.kind == "&" then some (p.name, i) else none

def effects (op : WinOp) : EffRow :=
  (windowWrites op).map fun (x, r) => { cat := .writes, root := x, steps := r.code.getD [] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem records (op : WinOp) :
    ((Prelude.function? op.spelling).map fun f => (refIndices f.header.params, f.effectRow)) =
      some (windowRefs op, some (effects op)) := by
  cases op <;> decide +kernel

def refsAt (ps : List (BoundaryParam Ty)) (n : Nat) :=
  (ps.zipIdx n).filterMap fun (p, i) => if p.mode == .owned then none else some (p.name, i)

private theorem params {read : Modules.Param → Option (BoundaryParam Ty)}
    (keeps : ∀ x p, read x = some p → p.name = x.name ∧ (p.mode == .owned) = !(x.kind == "&"))
    {xs : List Modules.Param} {ps : List (BoundaryParam Ty)} (h : xs.mapM read = some ps) (n : Nat) :
    refsAt ps n = refIndices xs n := by
  induction xs generalizing ps n with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs, hq, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨name, mode⟩ := keeps x p hp
    have tail := ih hq (n+1)
    unfold refsAt refIndices at tail ⊢
    simp only [List.zipIdx_cons, List.filterMap_cons, mode, name, tail]
    cases k : x.kind == "&" <;> rfl

private theorem specialized {op : WinOp} {ts : List Ty} {cs : List CArg} {inv : Inventory}
    {s : Prelude.Specialization} (h : Prelude.specializationOf op.spelling ts cs inv = some s) :
    windowParams s = windowRefs op ∧ s.fn.boundary.row = effects op ∧
    (∀ e ∈ s.fn.boundary.row, ∃ t, (s.fn.boundary.params.map fun p => (p.name, p.type)).lookup e.root = some t) := by
  obtain ⟨f, hf, found⟩ := Option.bind_eq_some_iff.mp h
  have record := records op
  rw [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at record
  unfold Prelude.Function.instantiate at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ps, hp, found⟩ := Option.bind_eq_some_iff.mp found
  have same : refsAt ps 0 = refIndices f.header.params := by
    refine params ?_ hp 0
    intro x p got
    obtain ⟨t, _, got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    constructor
    · rfl
    · cases t <;> cases k : x.kind == "&" <;> rfl
  split at found
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨row, hr, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, guardOk, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine ⟨same.trans record.1, Option.some.inj (hr.symm.trans record.2), ?_⟩
    intro e he
    have valid : (row.all fun e => ps.any fun p => p.name == e.root && p.mode != .owned) = true := by
      unfold guard at guardOk
      split at guardOk
      · assumption
      · contradiction
    obtain ⟨p, mem, test⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid e he)
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1
    change ∃ t, (ps.map fun q => (q.name, q.type)).lookup e.root = some t
    cases lookup : (ps.map fun q => (q.name, q.type)).lookup e.root with
    | some t => exact ⟨t, rfl⟩
    | none =>
      have mem' : (e.root, p.type) ∈ ps.map fun q => (q.name, q.type) := List.mem_map.mpr ⟨p, mem, by rw [eq]⟩
      have off := List.lookup_eq_none_iff.mp lookup _ mem'
      simp at off
  · contradiction

def project (inv : Inventory) (ps : List (String × Ty)) (es : EffRow) :=
  (es.filter (·.cat == .writes)).filterMap fun e =>
    ((ps.lookup e.root).bind (regionOf inv · e.steps)).map (e.root, ·)

/-- Unlike a general source row, these regions read back at any operand type. -/
private theorem project_effects (inv : Inventory) (ps : List (String × Ty)) (op : WinOp)
    (roots : ∀ e ∈ effects op, ∃ t, ps.lookup e.root = some t) :
    project inv ps (effects op) = windowWrites op := by
  have atRoot : ∀ x, (∃ e ∈ effects op, e.root = x) → ∃ t, ps.lookup x = some t := by
    rintro x ⟨e, he, rfl⟩
    exact roots e he
  cases op
  all_goals first
    | rfl
    | (obtain ⟨_, h⟩ := atRoot "window" ⟨_, List.mem_cons_self, rfl⟩
       unfold project
       simp only [effects, windowWrites, List.map_cons, List.map_nil, List.filter_cons,
         List.filter_nil, List.filterMap_cons, List.filterMap_nil, h, beq_self_eq_true, ↓reduceIte]
       rfl)
    | (obtain ⟨_, h⟩ := atRoot "cell" ⟨_, List.mem_cons_self, rfl⟩
       unfold project
       simp only [effects, windowWrites, List.map_cons, List.map_nil, List.filter_cons,
         List.filter_nil, List.filterMap_cons, List.filterMap_nil, h, beq_self_eq_true, ↓reduceIte]
       rfl)
    | (obtain ⟨_, h⟩ := atRoot "source" (by simp [effects, windowWrites])
       obtain ⟨_, k⟩ := atRoot "destination" (by simp [effects, windowWrites])
       unfold project
       simp only [effects, windowWrites, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
         List.filter_cons, List.filter_nil, List.filterMap_cons, List.filterMap_nil, h, k, beq_self_eq_true, ↓reduceIte]
       rfl)

def FromPrelude (b : Parts) (a : Prelude.Application) (s : Prelude.Specialization) : Prop :=
  (∃ i : Modules.Inst, i.fn = .prel a.name ∧ a.id = b.name i) ∧
  ∃ z, Prelude.specializationOf a.name a.types a.consts b.inv = some z ∧
    s.fn.boundary = z.fn.boundary

/-- Keep the contract and constant substitutions as well as the boundary. -/
def ExactApplication (b : Parts) (a : Prelude.Application) (s : Prelude.Specialization) : Prop :=
  (∃ i : Modules.Inst, i.fn = .prel a.name ∧ a.id = b.name i) ∧
  ∃ z, Prelude.specializationOf a.name a.types a.consts b.inv = some z ∧
    s = { z with fn := { z.fn with name := a.id } }

private theorem made {b : Parts} {cx : TCtx} {i : Modules.Inst} {pt : Nat} {c : Modules.CallW}
    {n : String} {a : Prelude.Application} {s : Prelude.Specialization}
    (h : applicationOf b cx i pt c n = some (a, s)) : ExactApplication b a s := by
  unfold applicationOf at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨⟨_, rfl, rfl⟩, z, hz, rfl⟩

private theorem inUnit {b : Built} {u : Piece} {tree : Option Tree} {call : OuterCall}
    {a : Prelude.Application} {s : Prelude.Specialization}
    (h : .inl call ∈ unitCalls b u tree) (named : call.called = .inl (a, s)) :
    ExactApplication b.parts a s := by
  unfold unitCalls at h
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨⟨pt, c⟩, _, got⟩ := List.mem_filterMap.mp h
  dsimp only at got
  split at got <;> try contradiction
  · split at got
    · rename_i pair hpair
      cases got
      cases named
      exact made hpair
    · cases got
  · split at got
    · contradiction
    split at got <;> cases got
    contradiction
  all_goals cases got

private theorem kept (xs : List (Prelude.Application × Prelude.Specialization))
    (z : Prelude.Application × Prelude.Specialization) :
    z ∈ xs.foldr (init := []) (fun a as => if as.any (·.1.id == a.1.id) then as else a :: as) → z ∈ xs := by
  induction xs with
  | nil => exact id
  | cons x xs ih =>
    rw [List.foldr_cons]
    split
    · exact fun h => List.mem_cons_of_mem _ (ih h)
    · intro h
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)

theorem application_call {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf b).apps) :
    ∃ call ∈ (outerOf b).calls, call.called = .inl (a, s) := by
  simp only [outerOf] at mem
  obtain ⟨call, hcall, named⟩ := List.mem_filterMap.mp (kept _ _ mem)
  refine ⟨call, hcall, ?_⟩
  cases e : call.called with
  | inr => rw [e] at named; contradiction
  | inl pair =>
    rw [e] at named
    cases named
    rfl

/-- Deduplication keeps the application and its declaration together. -/
theorem application_exact {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf b).apps) : ExactApplication b.parts a s := by
  simp only [outerOf] at mem
  obtain ⟨call, hcall, named⟩ := List.mem_filterMap.mp (kept _ _ mem)
  obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp hcall
  obtain ⟨⟨u, tree⟩, _, hu⟩ := List.mem_flatMap.mp hz
  cases z <;> cases eq
  cases e : call.called with
  | inr => rw [e] at named; contradiction
  | inl pair =>
    rw [e] at named
    cases named
    exact inUnit hu e

theorem application_named {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf b).apps) : FromPrelude b.parts a s ∧ s.fn.name = a.id := by
  obtain ⟨key, z, hz, rfl⟩ := application_exact mem
  exact ⟨⟨key, z, hz, rfl⟩, rfl⟩

theorem application_member {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf b).apps) : FromPrelude b.parts a s :=
  (application_named mem).1

private theorem origin {b : Built} {fn : String} {a : Prelude.Application} {s : Prelude.Specialization}
    (found : (outerOf b).app? fn = some (a, s)) : FromPrelude b.parts a s :=
  application_member (List.mem_of_find?_eq_some found)

theorem application_ids (b : Built) :
    ((outerOf b).apps.map (fun x => x.1.id)).Nodup := by
  suffices ∀ xs : List (Prelude.Application × Prelude.Specialization),
      ((xs.foldr (init := []) (fun a as => if as.any (·.1.id == a.1.id) then as else a :: as)).map
        (fun x => x.1.id)).Nodup from this _
  intro xs
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.foldr_cons]
    split
    · exact ih
    · rename_i absent
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro mem
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
      exact absent (List.any_eq_true.mpr ⟨y, hy, by simp [eq]⟩)

private theorem apart {g : Given} {src : SourceProgram} {i : Modules.Inst} {n : String}
    (pre : i.fn = .prel n) :
    (builtOf g src).callable? ((partsOf g src).name i) = none := by
  cases h : (builtOf g src).callable? ((partsOf g src).name i) with
  | none => rfl
  | some c =>
    have mem := List.mem_of_find?_eq_some h
    have name : c.name = (partsOf g src).name i := by simpa using List.find?_some h
    simp only [builtOf] at mem
    obtain ⟨j, _, got⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨_, _, _⟩, decl, read⟩ := Option.bind_eq_some_iff.mp got
    unfold callableAt at read
    split at read
    · cases read
      have eq : j = i := name_injective name
      rw [eq, pre] at decl
      contradiction
    · contradiction

/-- Recover the original boundary and exclude source lookup at this application.
The instance identifier can be the distinguished unit entry. -/
theorem suppliedApplication {g : Given} {src : SourceProgram} {fn : String}
    {a : Prelude.Application} {s : Prelude.Specialization}
    (found : (outerOf (builtOf g src)).app? fn = some (a, s)) :
    (builtOf g src).callable? fn = none ∧
    (∃ i : Modules.Inst, a.id = "main" ∨ a.id = ReadRecords.instanceName i) ∧
    ∃ z, Prelude.specializationOf a.name a.types a.consts (partsOf g src).inv = some z ∧
      s.fn.boundary = z.fn.boundary := by
  obtain ⟨⟨i, pre, name⟩, original⟩ := origin found
  have eq : a.id = fn := by simpa using List.find?_some found
  refine ⟨?_, ⟨i, ?_⟩, original⟩
  · rw [← eq, name]
    exact apart pre
  · rw [name]
    unfold Parts.name
    split
    · unfold ReadRecords.unitName
      split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inr rfl

/-- A supplied application has an instance name and cannot be a source callable. -/
theorem applicationOrigin {g : Given} {p : SourceProgram} {fn : String}
    {a : Prelude.Application} {s : Prelude.Specialization}
    (found : (outerOf (builtOf g p)).app? fn = some (a, s)) :
    (∃ i, fn = (partsOf g p).name i) ∧ (builtOf g p).callable? fn = none := by
  obtain ⟨i, pre, eq⟩ := (origin found).1
  have h : a.id = fn := by simpa using List.find?_some found
  rw [← h, eq]
  exact ⟨⟨i, rfl⟩, apart pre⟩

private theorem distinct (b : Parts) (i : Modules.Inst) (op : WinOp) : b.name i ≠ op.spelling := by
  have other : ReadRecords.instanceName i ≠ op.spelling :=
    ReadRecords.instanceName_apart i (by cases op <;> decide +kernel)
  unfold Parts.name
  split
  · unfold ReadRecords.unitName
    split
    · cases op <;> decide
    · exact other
  · exact other

private theorem empty (I : ChapterInput) (name : String)
    (outside : ∀ op : WinOp, name ≠ op.spelling) (os : List (MT × Owned)) (ws : List Owned) (r : Owned)
    (stored : I.rowStored name os = some (ws, r)) : ws = [] := by
  unfold ChapterInput.rowStored at stored
  obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp stored
  split at stored
  · rename_i row h
    have test := List.find?_some h
    exact False.elim (outside row.op (beq_iff_eq.mp test).symm)
  · obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp stored
    cases stored
    rfl

/-- Every operation selected by the program reader uses the reference
indices and writes of its own record. Construction results have no windows. -/
theorem chapterInput_records (g : Given) (src : SourceProgram) (prm : RowParams) :
    let b := builtOf g src
    RecordRows (chapterInput b (outerOf b) prm).chapterSetting := by
  intro b fn name h
  let o := outerOf b
  change (o.app? fn).bind (fun (a, s) => operationOf b.relationInput.cells a s) = some name at h
  obtain ⟨⟨a, s⟩, found, op⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, pre, idEq⟩, z, hz, boundary⟩ := origin found
  have exactName : a.id = fn := by simpa using List.find?_some found
  have noSource : b.callable? fn = none := by rw [← exactName, idEq]; exact apart pre
  dsimp only at op
  unfold operationOf at op
  split at op
  · rename_i isWindow
    cases op
    unfold windowRow? at isWindow
    split at isWindow
    · contradiction
    obtain ⟨row, hr⟩ := Option.isSome_iff_exists.mp isWindow
    have test := List.find?_some hr
    have spelling : a.name = row.op.spelling := (beq_iff_eq.mp test).symm
    rw [spelling] at hz
    obtain ⟨refs, rowEq, roots⟩ := specialized hz
    refine .inl ⟨row.op, spelling, ?_, ?_⟩
    · change ((o.app? fn).map fun x => windowParams x.2).getD [] = _
      rw [found]
      change windowParams s = _
      unfold windowParams
      rw [boundary]
      exact refs
    · change rowRegions b o .writes fn = _
      simp only [rowRegions, noSource, found, boundary, rowEq]
      rw [rowEq] at roots
      exact project_effects b.inv _ _ roots
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp op
    subst name
    apply Or.inr
    exact empty (chapterInput b o prm) a.id (by rw [idEq]; exact distinct b.parts i)

theorem chapterInput_windows (g : Given) (src : SourceProgram) (prm : RowParams) :
    let b := builtOf g src
    let I := chapterInput b (outerOf b) prm
    L3.ProgramInventory I.inv → RowKeeps I.chapterSetting ∧ RowChanges I.chapterSetting := by
  intro _ I program
  have leaves := ChapterInput.stored_leaves (I := I) program
  have records := chapterInput_records g src prm
  exact ⟨rowKeeps_of records leaves, rowChanges_of records leaves⟩

end Kernel.ReadProgram
