import Fixtures.Review2401Client

namespace Probe.Review2401Again
open Kernel Kernel.MemberEntry HostSource

theorem fixed {prm src caller act s target ts d hs w scope fuel cut d' hs'}
    (h : Result prm src caller act s target ts d hs w scope fuel cut)
    (h' : Result prm src caller act s target ts d' hs' w scope fuel cut)
    (same : w.place act d = w.place act d') :
    d = d' ∧ hs = hs' := by
  obtain ⟨p | u, shape, run⟩ := h <;> obtain ⟨q | v, other, run'⟩ := h'
  · obtain ⟨x,rfl,_⟩ := shape
    obtain ⟨y,rfl,_⟩ := other
    have dx : d = Place.binding act x := run.destination
    have dy : d' = Place.binding act y := run'.destination
    rw [dx,dy] at same
    simp [MemberAt.place,Place.binding] at same
    have xy : x = y := by simp_all
    subst y
    exact Prod.mk.inj (Control.goto.inj (RowResult.ok.inj (run.symm.trans run')).2.2)
  · obtain ⟨_,_,_,bad | bad⟩ := shape <;> obtain ⟨_,found,_,_,_,kind⟩ := other
    · exact (bad kind).elim
    · cases bad.symm.trans found
  · obtain ⟨_,found,_,_,_,kind⟩ := shape
    obtain ⟨_,_,_,bad | bad⟩ := other
    · exact (bad kind).elim
    · cases bad.symm.trans found
  · obtain ⟨_,found,_⟩ := shape
    obtain ⟨_,found',_⟩ := other
    cases Option.some.inj (found.symm.trans found')
    exact Prod.mk.inj (Control.goto.inj (RowResult.ok.inj (run.symm.trans run')).2.2)

theorem uniqueOperands {R : Reader} {src start received env m b y k fn args dest ps q}
    {w : Witness R}
    (single : SingleLet (R.source src))
    (formed : SitesFormed (R.code src))
    (c : HostCut w src start received env m b y k fn args dest ps q)
    (a z : c.capture) :
    a.offset = z.offset ∧ a.target = z.target ∧ a.original = z.original ∧ a.held = z.held := by
  have phase := HostCut.phase c formed
  have pair := Probe.Review2358Reader.uniqueSite (a.hostSite single phase) (z.hostSite single phase)
  refine ⟨pair.1,pair.2,?_⟩
  have mem := SiteCaller.member.inj (Option.some.inj (a.role.symm.trans z.role))
  have caller := Option.some.inj (a.function.symm.trans z.function)
  have info := Option.some.inj (a.position.symm.trans (caller.symm ▸ z.position))
  have exp := Option.some.inj ((a.expression single phase).symm.trans (info.symm ▸ z.expression single phase))
  have trees := (Prod.mk.inj (Option.some.inj (a.instanceAt.symm.trans (exp.symm ▸ z.instanceAt)))).2
  obtain ⟨st,sc⟩ | ⟨_,_,_,_,bad⟩ := a.carried
  · obtain ⟨st',sc'⟩ | ⟨_,_,_,_,bad⟩ := z.carried
    · have left := a.result
      have right := z.result
      rw [st,sc,info,mem,pair.2,trees] at left
      rw [st',sc'] at right
      exact fixed left right ((mem ▸ a.place : z.member.place c.f.act a.original = dest).trans z.place.symm)
    · exact (bad phase).elim
  · exact (bad phase).elim

#print axioms uniqueOperands
end Probe.Review2401Again

namespace Probe.Review2401Again
open Kernel Kernel.MemberEntry ReadProgram

theorem noLinked {R : Reader} {src given r}
    (read : readParallel given src = .ok r) (same : R.code src = r.code) :
    (R.source src).linked = [] := by
  change (R.code src).base.source.linked = []
  rw [same, (parallelSource read).2.2.1]
  rfl

theorem noLinkedRow {R : Reader} {src given r} (ctx : MemberCtx)
    (read : readParallel given src = .ok r) (same : R.code src = r.code)
    (source : ctx.src = R.source src) (pos : SPos) (entry : Bool) (call : Tree) :
    ctx.linkedRow pos entry call = [unresolvedWrite] := by
  have empty : ctx.src.linked = [] := source ▸ noLinked read same
  have missing : ctx.linkedAt? call = none := by
    unfold MemberCtx.linkedAt?
    cases h : instanceAt ctx.prm ctx.f.name call <;> simp [empty]
  simp [MemberCtx.linkedRow,missing]

theorem noCopyConsume {T : Type} [DecidableEq T] {o : OverlapAt T} {val s act targets rename}
    {site : CallSite} {child events update}
    (copy : ∃ path reads name, site.args = [.byValue false path reads name])
    (edit : ∃ e ∈ RowEvent.accesses events, e.writes = true) :
    ¬ Consumes o val s act targets rename site child events update := by
  obtain ⟨p,rs,n,eq⟩ := copy
  obtain ⟨e,mem,wr⟩ := edit
  intro cons
  obtain ⟨i,_,_,_,_,arg,_⟩ := cons e mem wr
  cases i <;> simp [eq] at arg

#print axioms noLinkedRow
end Probe.Review2401Again

namespace Probe.Review2401Again
open Kernel Kernel.MemberEntry ReadProgram

-- A host declaration need not change the grammatical uniqueness of a let.
theorem withLinks {given src r} (read : readParallel given src = .ok r)
    {R : Reader} (same : R.code src = r.code) (ds : List (String × LinkedDecl)) :
    SingleLet {R.source src with linked := ds} :=
  SingleLet.ofParallel read same

end Probe.Review2401Again

namespace Probe.Review2401Again
open Kernel Kernel.MemberEntry

-- As soon as one member of the range is not redirected, the storage
-- hypothesis requires the shape of the entire relocated held range.
theorem rangeInput {R : Reader} {src start received env m b y k fn args dest ps q}
    {w : Witness R} (c : HostCut w src start received env m b y k fn args dest ps q)
    {roots holes base es keys u}
    (born : BirthSelection c roots holes (.range base es keys) u)
    (miss : ∃ z ∈ es, c.child.reached z = z) :
    rangeHeldOk (base.root, .range base es keys) = true := by
  letI := R.bodyTypes src
  obtain ⟨sel,_,eq,_,unmoved,_⟩ := born
  cases eq
  obtain ⟨_,_,typed,_⟩ := unmoved miss
  exact (Bool.and_eq_true_iff.mp typed).2

#print axioms rangeInput
end Probe.Review2401Again
