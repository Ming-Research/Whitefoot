module

public import Whitefoot.TypeProof.Names
public import Whitefoot.TypeProof.EntryRows
public import Whitefoot.TypeProof.ArgumentEncoding
public import Whitefoot.TypeProof.PartTypes

/-! # Every needed nominal instance is visited

The closure keeps one row for each instance key, and a key determines its
instance, so the row's requests are those of every reachable instance with
that key. A visit's key is the nominal's whole argument list, so its field
requests are those of every request for the same nominal instance. -/

@[expose] public section


namespace Kernel

namespace L3.RequestCoverage

open Modules (ModId FileId DeclView Params)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {d d' : NominalDemand}

/-! ## The declaring record -/

def Source (pr : Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop :=
  (sc.m, sc.f, sc.d) ∈ p.nominals ∧ sc = NameScope.of pr l3 p sc.m sc.f sc.d

private theorem source {i : Instance} (h : Requested pr l3 p i d) : Source pr l3 p d.scope := by
  cases h with
  | argument _ _ _ hd _ | inferred _ _ _ _ hd _ | written _ _ _ _ _ _ _ _ hd _
  | nested _ _ _ _ _ _ _ _ hd _ => exact ⟨hd.1, hd.2.1⟩

private theorem inInventory {f : FileId} {x : DeclView} (h : (m, f, x) ∈ p.nominals) :
    m ∈ p.unitModules ∧ (f, x) ∈ Modules.inventory p m ∧ (x.kind = .struct ∨ x.kind = .enum) := by
  obtain ⟨hm, mem, kind⟩ := PartTypes.nominal_source.mp h
  refine ⟨hm, List.mem_filter.mpr ⟨mem, ?_⟩, kind⟩
  have keep : (x.kind != .func) = true := by rcases kind with h|h <;> rw [h] <;> rfl
  simp [keep]

private theorem uniqueRecord (formed : Formed pr l3 p) {f g : FileId} {x y : DeclView}
    (hx : (m, f, x) ∈ p.nominals) (hy : (m, g, y) ∈ p.nominals) (same : x.name = y.name) :
    (f, x) = (g, y) := by
  obtain ⟨hm, mx, kx⟩ := inInventory hx
  obtain ⟨_, my, ky⟩ := inInventory hy
  apply inventoryConditionsGiveOnce pr l3 p m (formed.arguments m hm).1 _ mx _ my same
  change x.kind.domain = y.kind.domain
  rcases kx with h|h <;> rcases ky with g|g <;> rw [h, g] <;> rfl

private theorem sameScope (formed : Formed pr l3 p)
    (hd : Source pr l3 p d.scope) (hd' : Source pr l3 p d'.scope) (eq : d.term = d'.term) :
    d.scope = d'.scope ∧ d.args = d'.args := by
  simp only [NominalDemand.term, Argument.nominal.injEq, DeclId.program.injEq] at eq
  obtain ⟨⟨moduleEq, name⟩, args⟩ := eq
  have other := hd'.1
  rw [← moduleEq] at other
  have records := uniqueRecord formed hd.1 other name
  obtain ⟨file, decl⟩ := Prod.mk.inj records
  refine ⟨hd.2.trans (Eq.trans ?_ hd'.2.symm), args⟩
  rw [moduleEq, file, decl]

theorem faults (e : EntryCase) (formed : Formed e.pr e.l3 e.p) : SameFaults e := by
  intro i j _ _ d d' hd hd' eq
  obtain ⟨scope, args⟩ := sameScope formed (source hd) (source hd') eq
  simp only [nominalFaults, scope, args]

/-! ## Rows and visits stand for every instance with their key -/

variable {e : EntryCase} {ds : Visits} {i j : Instance}

/-- Two reachable instances of one function with one key are one instance.
The function's header fixes the order of their kinds. -/
private theorem same_instance {enc : Encoding} (formed : Formed e.pr e.l3 e.p)
    (faith : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (hi : e.reaches i) (hj : e.reaches j) (key : enc.pack i = enc.pack j) {sc : NameScope}
    (scope : Defined e.pr e.l3 e.p i.fn sc ∨ boundaryScope e.pr e.l3 e.p i.fn = some sc) : i = j := by
  have fn : i.fn = j.fn := (faith.2.1 i).symm.trans ((congrArg Modules.Inst.fn key).trans (faith.2.1 j))
  have vi := view e.r e.entry i hi
  have vj := view e.r e.entry j hj
  obtain ⟨ki, fi⟩ := vi.2.1 sc scope
  obtain ⟨kj, fj⟩ := vj.2.1 sc (fn ▸ scope)
  have order := same_kinds sc [] [] i.args j.args fi fj (ki.trans kj.symm)
  exact (faith.2.2.1 _ i j formed.declarations fn order vi.1 vj.1
    vi.2.2.2.2.2.1 vj.2.2.2.2.2.1).mp key

structure Run (e : EntryCase) (ds : Visits) where
  formed : Formed e.pr e.l3 e.p
  rows : RowReader
  vs : ClosureRows
  complete : CompleteRows e vs
  recoveredRows : Recovers rows e vs
  closed : VisitClosure rows e vs ds
  genuine : ∀ k d, (k, d) ∈ ds → ∃ i, e.reaches i ∧ e.requests i d

private theorem seeded (run : Run e ds) (hi : e.reaches i) {sc : NameScope}
    (scope : Defined e.pr e.l3 e.p i.fn sc ∨ boundaryScope e.pr e.l3 e.p i.fn = some sc)
    (direct : DirectRequest e.pr e.l3 e.p i d) : d.term ∈ visitKeys ds := by
  obtain ⟨enc, faith, view, representatives⟩ := run.recoveredRows.representatives run.complete
  obtain ⟨k, _, j, hk, read, hj, same⟩ := representatives i hi
  obtain rfl := same_instance run.formed faith view hi hj same scope
  exact run.closed.seeds k _ hk i read d direct

private theorem requested (run : Run e ds) (hi : e.reaches i) (req : e.requests i d) :
    d.term ∈ visitKeys ds := by
  induction req with
  | argument sc d boundary hd site =>
    exact seeded run hi (.inr boundary) (.inl ⟨sc, boundary, hd, site⟩)
  | inferred s a d inf hd site =>
    have direct : DirectRequest e.pr e.l3 e.p i d := .inr (.inl ⟨a, site.symm ▸ inf, hd⟩)
    cases inf with
    | constant sc _ _ _ _ defined _ _ _ => exact seeded run hi (.inl defined) direct
    | signature sc _ _ boundary _ _ => exact seeded run hi (.inr boundary) direct
  | written sc s a b d defined used sub hd site =>
    exact seeded run hi (.inl defined) (.inr (.inr ⟨sc, a, b, defined, site.symm ▸ used, sub, hd⟩))
  | nested parent s a b d req used sub hd site ih =>
    obtain ⟨⟨k, visit⟩, mem, eq⟩ := List.mem_map.mp ih
    obtain ⟨j, _, own⟩ := run.genuine k visit mem
    obtain ⟨scope, args⟩ := sameScope run.formed (source own) (source req) eq
    exact run.closed.fields k visit mem { d with request := visit.request }
      ⟨s, a, b, scope ▸ used, args ▸ sub, ⟨hd.1, hd.2.1, hd.2.2⟩, rfl⟩

theorem coverage (formed : Formed e.pr e.l3 e.p) (rows : RowReader) (vs : ClosureRows)
    (complete : CompleteRows e vs) (lifted : Recovers rows e vs)
    (closed : VisitClosure rows e vs ds)
    (genuine : ∀ k d, (k, d) ∈ ds → ∃ i, e.reaches i ∧ e.requests i d) {a : Argument}
    (needed : Needed e.pr e.l3 e.p e.r a) : a ∈ visitKeys ds := by
  obtain ⟨i, d, hi, req, rfl⟩ := needed
  exact requested ⟨formed, rows, vs, complete, lifted, closed, genuine⟩ hi req

end L3.RequestCoverage

open L3 in
theorem requestsCovered_of (verdicts : ModuleVerdictSources) : RequestsCovered := by
  intro e
  obtain ⟨sel, u, passed⟩ := e.modules
  have formed := (verdicts e.pr e.l3 sel e.p u passed).1
  refine ⟨RequestCoverage.faults e formed, ?_⟩
  intro rows vs complete lifted ds closed genuine a needed
  exact RequestCoverage.coverage formed rows vs complete lifted closed genuine needed

end Kernel
