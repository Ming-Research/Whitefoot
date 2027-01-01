module

public import Whitefoot.ReadProgram.BodyProof
public import Whitefoot.ReadProgram.Selected

/-!
# The nodes whose call applies a window row itself (OP-17, OP-10)

`Body.rowCalls` lists a node exactly when one of its events calls an instance
of a prelude function that a row of the window table evaluates. A call through
a function of the source, or one that a formal parameter names, is not listed.
-/

@[expose] public section


namespace Kernel.ReadProgram
open ReadBodies

section
variable {T : Type} [DecidableEq T]

theorem numbered_rows {applies : Ev T → Bool} {f : SourceFn} {sig : Body T} {pts : Drafts T} {m : Made T}
    {part : ReadBody T} (read : number applies f sig pts m = .ok part) (j : Nat) :
    part.body.rowCalls.contains j = true ↔ ∃ n, part.body.nodes[j]? = some n ∧ n.evs.any applies = true := by
  have rows : part.body.rowCalls =
      (part.body.nodes.zipIdx.filter fun (n, _) => n.evs.any applies).map (·.2) := by
    unfold number at read
    obtain ⟨_,_,read⟩ := success read
    obtain ⟨_,_,read⟩ := success read
    cases read
    rfl
  rw [rows, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨n,k⟩, mem, rfl⟩
    obtain ⟨mem, hit⟩ := List.mem_filter.mp mem
    exact ⟨n, List.mk_mem_zipIdx_iff_getElem?.mp mem, hit⟩
  · rintro ⟨n, get, hit⟩
    exact ⟨(n,j), List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr get, hit⟩, rfl⟩

theorem body_rows {inp : ReadBodies.Inputs T} {f : SourceFn} {place : Placing T}
    {part : ReadBody T} (read : readBody inp f place = .ok part) (j : Nat) :
    part.body.rowCalls.contains j = true ↔
      ∃ n, part.body.nodes[j]? = some n ∧ n.evs.any inp.appliesRow = true := by
  unfold readBody at read
  dsimp only at read
  split at read
  · split at read
    · split at read
      · cases read
      split at read
      · cases read
      repeat obtain ⟨_,_,read⟩ := success read
      exact numbered_rows (mapped_ok read) j
    · cases read
  · cases read

theorem part_rows {inp : ReadBodies.Inputs T} {place : Placing T} {bs : ReadBodies T}
    (ok : readBodies inp place = .ok bs) {fn : String} {part : ReadBody T}
    (mem : (fn,some part) ∈ bs.parts) (j : Nat) :
    part.body.rowCalls.contains j = true ↔
      ∃ n, part.body.nodes[j]? = some n ∧ n.evs.any inp.appliesRow = true := by
  unfold readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    obtain ⟨⟨name,sig,r⟩, listed, eq⟩ := List.mem_map.mp mem
    have same : r.bind (·.toOption) = some part := congrArg Prod.snd eq
    obtain ⟨name',sig',row⟩ : ∃ n s, (n,s) ∈ inp.sigs ∧ r = (inp.src.fn? n).map (readBody inp · place) := by
      obtain ⟨⟨n,s⟩, h, e⟩ := List.mem_map.mp listed
      cases e
      exact ⟨n,s,h,rfl⟩
    obtain ⟨x, hx, good⟩ := Option.bind_eq_some_iff.mp same
    rw [row.2] at hx
    obtain ⟨f, _, read⟩ := Option.map_eq_some_iff.mp hx
    cases x with
    | error => cases good
    | ok b =>
      cases good
      exact body_rows read j
  · cases ok
end

/-- An event that applies a row, by the application that its callee is. -/
def AppliesWindow (names : List String) (o : Outer) (e : Ev Ty) : Prop :=
  ∃ c, e.callee = some c ∧ ∃ callee, names[c.1]? = some callee ∧
    ∃ a s, o.app? callee = some (a,s) ∧ (windowRow? a s).isSome = true

private theorem applies_window {b : Built} {o : Outer} {prm : RowParams} {I : ChapterInput}
    {inp : ReadBodies.Inputs Ty} (read : bodyInputs b o prm I = some inp) (e : Ev Ty) :
    inp.appliesRow e = true ↔ AppliesWindow (inp.sigs.map Prod.fst) o e := by
  have row : inp.windowRow = fun n => (o.app? n).any fun (a,s) => (windowRow? a s).isSome := by
    unfold bodyInputs at read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    rfl
  unfold ReadBodies.Inputs.appliesRow AppliesWindow
  rw [Option.any_eq_true, row]
  constructor
  · rintro ⟨c, call, hit⟩
    obtain ⟨sig, at_, hit⟩ := (Option.any_eq_true _ _).mp hit
    obtain ⟨⟨a,s⟩, app, hit⟩ := (Option.any_eq_true _ _).mp hit
    exact ⟨c, call, sig.1, by rw [List.getElem?_map, at_]; rfl, a, s, app, hit⟩
  · rintro ⟨c, call, callee, at_, a, s, app, hit⟩
    rw [List.getElem?_map] at at_
    obtain ⟨sig, got, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨c, call, (Option.any_eq_true _ _).mpr ⟨sig, got, (Option.any_eq_true _ _).mpr ⟨(a,s), app, hit⟩⟩⟩

local instance windowTypes : DecidableEq Ty := Ty.decEq

private theorem point_rows {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) {fn : String} {part : ReadBody Ty}
    (mem : (fn,some part) ∈ ps.bodies.parts) (j : Nat) :
    part.body.rowCalls.contains j = true ↔ ∃ n, part.body.nodes[j]? = some n ∧
      ∃ e ∈ n.evs, AppliesWindow (ps.bodies.parts.map Prod.fst) o e := by
  suffices ∃ inp prm I, bodyInputs b o prm I = some inp ∧
      ps.bodies.parts.map Prod.fst = inp.sigs.map Prod.fst ∧
      (part.body.rowCalls.contains j = true ↔
        ∃ n, part.body.nodes[j]? = some n ∧ n.evs.any inp.appliesRow = true) by
    obtain ⟨inp,prm,I,eq,keys,rows⟩ := this
    rw [rows, keys]
    simp only [List.any_eq_true, applies_window eq]
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    refine ⟨inp,_,_,eq,?_⟩
    split at read
    · cases h : readBodies inp with
      | error => rw [h] at read; cases read
      | ok => rw [h] at read; cases read; exact ⟨(body_keys h).1, part_rows h mem j⟩
    · cases h : readLaunched inp ss with
      | error => rw [h] at read; cases read
      | ok =>
        rw [h] at read
        cases read
        unfold readLaunched at h
        exact ⟨(body_keys h).1, part_rows h mem j⟩
  · cases read

attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- For every accepted program, a node carries the mark exactly when an event
of it calls an application that a row of the window table evaluates. -/
theorem window_marks (ok : (reader g std).Accepts p) {fn : String} {part : ReadBody Ty}
    (mem : (fn,some part) ∈ (project g p).calls.points.bodies.parts) (j : Nat) :
    part.body.rowCalls.contains j = true ↔ ∃ n, part.body.nodes[j]? = some n ∧
      ∃ e ∈ n.evs, AppliesWindow ((project g p).calls.points.bodies.parts.map Prod.fst) (project g p).outer e :=
  point_rows (functions_read (calls_read ok)).2.1 mem j

#print axioms window_marks
end Kernel.ReadProgram
