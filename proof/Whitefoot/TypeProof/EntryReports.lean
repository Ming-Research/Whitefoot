module

public import Whitefoot.TypeProof.EntryRows
public import Whitefoot.TypeProof.Names

/-! # The reports of one entry (L3, piece 14.4)

Each inspection keeps its faults in order and adds the first caller of
its row. The breadth-first order supplies that caller and the call it
wrote. Coverage of the rows and of the visits then relates an empty
report list to the success of every reachable check.
-/

@[expose] public section


namespace Kernel
namespace L3
open Modules (Program Params DeclRef Inst Rejection Site)

namespace EntryReports

/-! ## The call that requested a row -/

def attach (call : Option (DeclRef × Site)) (bad : Rejection) : Rejection :=
  match call with
  | none => bad
  | some (caller, site) => { bad with payload := bad.payload ++ [caller.text, reprStr site] }

def select (callee caller : Inst) : Modules.CallStep → Option (DeclRef × Site)
  | .inst i site => if i == callee then some (caller.fn, site) else none
  | _ => none

variable {pr : Params} {l3 : L3Params} {p typed : Program} {r : DeclRef} {vs : ClosureRows}
  {k : Nat} {i : Inst} {parent : Option Nat}

/-- Only the first row has no caller. The search at any other row returns
a call written by its recorded parent, whichever of its calls that is. -/
private theorem requester (order : BreadthFirst (Modules.succsOf pr typed) r vs)
    (get : vs[k]? = some (i, parent)) :
    (k = 0 ∧ requestingCall pr typed vs k = none) ∨
    ∃ j caller site, j < k ∧ vs[k]? = some (i, some j) ∧ (vs[j]?).map Prod.fst = some caller ∧
      Modules.CallStep.inst i site ∈ Modules.callsOf pr typed caller ∧
      requestingCall pr typed vs k = some (caller.fn, site) := by
  cases parent with
  | none =>
    refine .inl ⟨(order.parentless get).1, ?_⟩
    simp only [requestingCall, get, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  | some j =>
    obtain ⟨lt, caller, above, edge, _⟩ := order.2.2.1 k i j get
    obtain ⟨⟨c, up⟩, row, same⟩ := Option.map_eq_some_iff.mp above
    change c = caller at same
    subst same
    have search : requestingCall pr typed vs k =
        (Modules.callsOf pr typed c).findSome? (select i c) := by
      simp only [requestingCall, get, row, Option.bind_eq_bind, Option.bind_some] <;> rfl
    obtain ⟨written, call⟩ := mem_succsOf.mp edge
    cases found : (Modules.callsOf pr typed c).findSome? (select i c) with
    | none =>
      have miss := List.findSome?_eq_none_iff.mp found _ call
      simp [select] at miss
    | some hit =>
      obtain ⟨step, real, selected⟩ := List.exists_of_findSome?_eq_some found
      cases step with
      | op _ _ _ => simp [select] at selected
      | inst callee site =>
        by_cases eq : callee = i
        · subst eq
          simp only [select, beq_self_eq_true, ite_true, Option.some.injEq] at selected
          exact .inr ⟨j, c, site, lt, get, above, real, search.trans (found.trans (congrArg some selected.symm))⟩
        · simp [select, eq] at selected

/-- No fault is lost, merged or moved when its caller is added. -/
private theorem reportsFor (order : BreadthFirst (Modules.succsOf pr (p.typed pr l3)) r vs)
    (get : vs[k]? = some (i, parent)) (faults : List Rejection) :
    ReportsFor pr l3 p vs k faults
      (faults.map (attach (requestingCall pr (p.typed pr l3) vs k))) := by
  refine ⟨by simp only [List.length_map], ?_⟩
  intro n bad hit
  refine ⟨attach (requestingCall pr (p.typed pr l3) vs k) bad,
    by simp only [List.getElem?_map, hit, Option.map_some], ?_⟩
  rcases requester order get with ⟨zero, call⟩ | ⟨j, caller, site, lt, row, above, real, call⟩
  · rw [call]
    exact ⟨rfl, rfl, rfl, .inl ⟨zero, rfl⟩⟩
  · rw [call]
    exact ⟨rfl, rfl, rfl, .inr ⟨j, caller, i, site, lt, row, above, real, rfl⟩⟩

/-! ## The rows of a run -/

private theorem checked_at (checks : Modules.InstanceChecks NominalDemand)
    (visits : Array (List NominalDemand)) (get : vs[k]? = some (i, parent)) :
    (Modules.inspectVisits checks typed vs visits).checked[k]? =
      some (checks.inspect typed vs k i none,
        ((visits[k]?).getD []).map fun d => (d, checks.inspect typed vs k i (some d))) := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  have row : (Modules.indexed vs)[k]? = some (k, (i, parent)) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range lt, get⟩
  simp only [Modules.inspectVisits, List.getElem?_map, row, Option.map_some]

private theorem mem_inspected {run : Modules.EntryRun NominalDemand} {d : NominalDemand} :
    (k, d) ∈ inspectedNominals run ↔
      ∃ row rs, run.checked[k]? = some row ∧ (d, rs) ∈ row.2 := by
  constructor
  · intro mem
    obtain ⟨⟨n, row⟩, atRow, seen⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨x, rs⟩, hx, eq⟩ := List.mem_map.mp seen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨row, rs, indexed_iff.mp atRow, hx⟩
  · rintro ⟨row, rs, get, mem⟩
    exact List.mem_flatMap.mpr
      ⟨(k, row), indexed_iff.mpr get, List.mem_map.mpr ⟨(d, rs), mem, rfl⟩⟩

private theorem silent {run : Modules.EntryRun NominalDemand} :
    run.reports = [] ↔ ∀ (k : Nat) row, run.checked[k]? = some row →
      row.1 = [] ∧ ∀ d rs, (d, rs) ∈ row.2 → rs = [] := by
  unfold Modules.EntryRun.reports
  rw [List.flatMap_eq_nil_iff]
  constructor
  · rintro quiet k ⟨own, tasks⟩ get
    obtain ⟨clear, rest⟩ := List.append_eq_nil_iff.mp (quiet _ (List.mem_of_getElem? get))
    exact ⟨clear, fun d rs mem => List.flatMap_eq_nil_iff.mp rest (d, rs) mem⟩
  · rintro quiet ⟨own, tasks⟩ mem
    obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨clear, rest⟩ := quiet k _ get
    exact List.append_eq_nil_iff.mpr
      ⟨clear, List.flatMap_eq_nil_iff.mpr fun x hx => rest x.1 x.2 hx⟩

variable {visit : NominalVisits} {e : EntryCase} {visits : Array (List NominalDemand)}

/-- The reports kept beside a visit are the faults of that very request,
each with the caller of its row. -/
private theorem visit_reports {d : NominalDemand} {rs : List Rejection}
    {row : List Rejection × List (NominalDemand × List Rejection)}
    (get : vs[k]? = some (i, parent))
    (found : (Modules.inspectVisits (e.checks visit) e.typed vs visits).checked[k]? = some row)
    (mem : (d, rs) ∈ row.2) :
    rs = (nominalQuestions (Inventory.ofProgram e.pr e.l3 e.p) i.fn d).map
      (attach (requestingCall e.pr e.typed vs k)) := by
  have eq := Option.some.inj ((checked_at (e.checks visit) visits get).symm.trans found)
  subst eq
  obtain ⟨d', _, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rfl

private theorem checkedReports (complete : CompleteRows e vs) :
    CheckedReports e.pr e.l3 e.p (Modules.inspectVisits (e.checks visit) e.typed vs visits) := by
  refine ⟨by simp [Modules.inspectVisits, Modules.indexed], ?_⟩
  intro k i parent get
  change vs[k]? = some (i, parent) at get
  refine ⟨_, _, checked_at (e.checks visit) visits get,
    reportsFor complete.1 get (chapter6InstanceCheck e.pr e.l3 e.typed i), ?_⟩
  intro d rs mem
  rw [visit_reports get (checked_at (e.checks visit) visits get) mem]
  exact reportsFor complete.1 get _

/-- An empty list says that every row and every visit passed. Each
reachable instance has a row and each request a visit with its term,
which has the same faults. Conversely each row and visit is reachable. -/
private theorem success_iff (complete : CompleteRows e vs)
    (nominals : CheckedNominals e.pr e.l3 e.p e.r
      (Modules.inspectVisits (e.checks visit) e.typed vs visits))
    (same : SameFaults e) (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc e.pr e.l3 e.p) :
    (Modules.inspectVisits (e.checks visit) e.typed vs visits).reports = [] ↔
      EntrySuccess enc e.pr e.l3 e.p e.r := by
  obtain ⟨_, keys, sources⟩ := nominals
  refine silent.trans ⟨?_, ?_⟩
  · intro quiet i reach
    constructor
    · obtain ⟨⟨key, parent⟩, row, eq⟩ := List.mem_map.mp
        ((complete.2 enc faithful view (enc.pack i)).mpr ⟨i, reach, rfl⟩)
      change key = enc.pack i at eq
      subst eq
      obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp row
      have clear : (chapter6InstanceCheck e.pr e.l3 e.typed (enc.pack i)).map
          (attach (requestingCall e.pr e.typed vs k)) = [] :=
        (quiet k _ (checked_at (e.checks visit) visits get)).1
      exact List.map_eq_nil_iff.mp clear
    · intro d request
      obtain ⟨⟨k, d'⟩, seen, eq⟩ := List.mem_map.mp ((keys d.term).mpr ⟨i, d, reach, request, rfl⟩)
      change d'.term = d.term at eq
      obtain ⟨j, atRow, reached, own⟩ := (sources k d' seen).1 enc faithful view
      obtain ⟨⟨key, parent⟩, get, _⟩ := Option.map_eq_some_iff.mp atRow
      change vs[k]? = some (key, parent) at get
      obtain ⟨row, rs, found, mem⟩ := mem_inspected.mp seen
      have clear := (visit_reports get found mem).symm.trans ((quiet k row found).2 d' rs mem)
      have asked : nominalQuestions (Inventory.ofProgram e.pr e.l3 e.p) key.fn d' = [] :=
        List.map_eq_nil_iff.mp clear
      unfold nominalQuestions at asked
      exact (same i j reach reached d d' request own eq.symm).trans (List.map_eq_nil_iff.mp asked)
  · intro success k row found
    have lt : k < vs.length := by
      simpa [Modules.inspectVisits, Modules.indexed] using (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨⟨key, parent⟩, get⟩ : ∃ x, vs[k]? = some x := ⟨_, List.getElem?_eq_getElem lt⟩
    constructor
    · obtain ⟨i, reach, eq⟩ := (complete.2 enc faithful view key).mp
        (List.mem_map.mpr ⟨_, List.mem_of_getElem? get, rfl⟩)
      subst eq
      have eq := Option.some.inj ((checked_at (e.checks visit) visits get).symm.trans found)
      subst eq
      exact List.map_eq_nil_iff.mpr (success i reach).1
    · intro d rs mem
      obtain ⟨j, _, reached, own⟩ :=
        (sources k d (mem_inspected.mpr ⟨row, rs, found, mem⟩)).1 enc faithful view
      refine (visit_reports get found mem).trans (List.map_eq_nil_iff.mpr ?_)
      exact List.map_eq_nil_iff.mpr ((success j reached).2 d own)

/-- Both conclusions read the rows of one run, for any assignment of the
visits that covers the entry's requests. -/
theorem correct (visit : NominalVisits) (e : EntryCase) (vs : ClosureRows)
    (visits : Array (List NominalDemand)) (complete : CompleteRows e vs)
    (nominals : CheckedNominals e.pr e.l3 e.p e.r
      (Modules.inspectVisits (e.checks visit) e.typed vs visits)) (same : SameFaults e) :
    let run := Modules.inspectVisits (e.checks visit) e.typed vs visits
    CheckedReports e.pr e.l3 e.p run ∧
      ∀ enc, EncodingFaithful enc → ViewOf enc e.pr e.l3 e.p →
        (run.reports = [] ↔ EntrySuccess enc e.pr e.l3 e.p e.r) :=
  ⟨checkedReports complete, success_iff complete nominals same⟩

end EntryReports
end L3

theorem entryReportsExact : EntryReportsExact := by
  intro visit e fuel checks vs run _ complete _ _ nominals same
  exact L3.EntryReports.correct visit e vs (checks.schedule fuel e.typed vs).1 complete nominals same

end Kernel
