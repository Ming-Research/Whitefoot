module

public import Whitefoot.DescribeProof.Expressions.ExchangeSite
public import Whitefoot.DescribeProof.Expressions.ExchangeHeld
public import Whitefoot.DescribeProof.Expressions.ExchangeUnbound

/-! # The second destination at the exchange's own event [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof FormsProof HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The two walks and two reads fix the edge and its versions.
Use the row's own event for selector and physical slot information. -/
theorem exchange_site_held (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (events : ExchangesAtTheirEvents (w.realized src env start received))
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (u : ExchangeSite R src m prior)
    (S : State (R.setting src)) (atReads : S = (u.st.applyAll u.as).applyAll u.bs)
    (T : State (R.setting src)) (atWrite : T = (S.perform u.i).perform u.j)
    {out after : SValuation → Prop} {v z : SValuation} {b : ArrivalAt (R.setting src)}
    (reads : ActsTaken (R.setting src) S [u.i,u.j] u.endWalk u.endWalk u.out out)
    (sy : Saved T u.endWalk out (u.name ++ " operand 1") (.owned u.y))
    (named : ∀ v, out v → CoversUnder (R.setting src) T u.endWalk v →
      u.l.Is T u.endWalk v u.p ∧ u.r.Is T u.endWalk v u.q)
    (taken : ActsTaken (R.setting src) T [u.c] u.endWalk b out after)
    (before : out v) (cv : CoversUnder (R.setting src) T u.endWalk v)
    (memo : evalAll (R.setting src) z T = evalAll (R.setting src) v T)
    (places : z.place = v.place) (took : z.took = v.took)
    (cz : CoversUnder (R.setting src) (T.perform u.c) b z)
    {root old : String} {ty : (R.setting src).Ty} {base : Place} {path : Path}
    (write : Writes.Wrote T (T.perform u.c) u.endWalk z root old ty base u.p path (some (.owned u.y)))
    {ref : String} (via : u.r.through = some ref) (held : T.holdersOf ref ≠ [])
    {A : Place → (R.setting src).Ty → Prop} (alive : Alive (R.setting src) T v u.endWalk A) :
    ({u.r with root := none} : PlaceAt).Is (T.perform u.c) b z u.q ∨
    (∃ g key, contentIn (evalAll (R.setting src) v T) (T.canon ref) = some g ∧
      key ∈ g.selectors ∧ u.p.covers key = true ∧
      ∃ fn j body, w.nodeOf u.f.point = some (fn,j) ∧
        (R.bodies src)[fn]? = some body ∧ ¬ EntryKey m.store body u.f.act key) ∨
    (∃ name t k rv, u.l.through = some name ∧ t ∈ T.targetsOf T.nodes.length name ∧
      t.selected v (evalAll (R.setting src) v T) = false ∧ (t.root,k) ∈ T.holdersOf ref ∧
      rv ∈ T.holdersOf ref ∧ rv ∈ (T.perform u.c).holdersOf ref ∧
      (∀ target ∈ T.targetsOf T.nodes.length name, rv.1 ≠ target.root) ∧
      ∀ a ∈ T.holdersOf ref, a ∈ (T.perform u.c).holdersOf ref → ∀ loc, u.endWalk.place a.1 = some loc →
        (R.setting src).refValid u.endWalk.history loc.root = true →
        u.endWalk.store.get? loc ≠ contentIn (evalAll (R.setting src) v T) (T.canon ref)) ∨
    (let U := T.perform u.c
     ∃ t g tr el, (U.targetsOf U.nodes.length ref).filter (RefTarget.selected z (evalAll (R.setting src) z U)) = [t] ∧
       t.root = root ∧ (t.capture ≠ .plain ∨ U.formal? t.root ≠ none) ∧
       contentIn (evalAll (R.setting src) z U) (U.canon ref) = some g ∧
       U.tyOf (U.canon ref) = some tr ∧ (R.setting src).referent tr = some el ∧
       targetAt (R.setting src) U z b.store t g el = true ∧
       selectedPlace (R.setting src) b.store (contentIndex (evalAll (R.setting src) z U)) el g
         (u.r.path.canonical U.canon) = some u.q ∧
       referenceValid U b z ref = true ∧ TemporaryResolves (R.setting src) U z b ref) := by
  have edge : OnEdge R src m prior u.s u.f [u.c,u.d,.lit u.name .unit u.ty] T u.endWalk out := by
    rw [atWrite]
    apply onEdge_after (xs := [u.i,u.j]) (ys := [u.c,u.d,.lit u.name .unit u.ty]) _ reads
    rw [atReads]
    exact u.located.last.on
  have wd := u.wd
  simp only [PlaceAt.writing,via,Option.some.injEq] at wd
  rw [← wd] at edge
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨wf,acts⟩ := edge.formed h.accepts h.reads h.laws
  have once := exchange_roots_once know h.accepts edge
  have listed := exchange_listing h free so u.ready
    (onEdge_after (xs := [u.c]) (ys := [_,.lit u.name .unit u.ty]) edge taken)
  obtain ⟨store,prefix_,kept,_⟩ := u.located.stands.stands
  obtain ⟨good,run⟩ := row_runs (h.runsAt free (newest_reached so.execution)) u.ready u.found
  obtain ⟨fn,j,body,node,input,point,bodyAt,nodeAt,state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point bodyAt nodeAt state prefix_
  obtain ⟨pre,post,l,r,⟨I⟩,count,x,y,gx,gy,_⟩ := EventCut.exchange_boundary part
    (h.tries free).headers h.ownership.named h.ownership.states
    (fun a b more path => events _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow a b more _ _ path) u.plain rfl
  obtain ⟨dest,other⟩ := named v before cv
  rcases exchange_held_at I count u.plain rfl gx gy kept h.laws wf once alive u.wc
      (RootTypes.formed_append (xs := [_,_]) (ys := [_]) acts).1 taken before cv dest other via
      u.px u.qy (sy v before cv).1 u.safe write memo places took cz held with
    ⟨g,key,value,mem,hit,local_⟩ | ⟨name,t,k,through,mem,skip,holder,survives⟩ |
    ⟨t,g,tr,el,one,value,type,refer,at_,sel,valid,resolves,found⟩
  · exact .inr (.inl ⟨g,key,value,mem,hit,fn,j,body,point,bodyAt,local_⟩)
  · obtain ⟨rv,was,now,ne,noLive⟩ := survives listed
    exact .inr (.inr (.inl ⟨name,t,k,rv,through,mem,skip,holder,was,now,ne,noLive⟩))
  · by_cases same : t.root = root
    · by_cases plain : t.capture = .plain ∧ (T.perform u.c).formal? t.root = none
      · exact .inl (found (.inr ⟨plain.1,.inl plain.2⟩))
      exact .inr (.inr (.inr ⟨t,g,tr,el,one,same,Classical.or_iff_not_imp_left.2 fun eq =>
        fun own => plain ⟨Classical.byContradiction eq,own⟩,
        value,type,refer,at_,sel,valid,resolves⟩))
    exact .inl (found (.inl same))

end Kernel.DescribeProof
