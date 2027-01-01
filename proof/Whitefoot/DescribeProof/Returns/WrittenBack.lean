module

public import Whitefoot.DescribeProof.Returns.ObservationGround

/-!
# A place the caller writes back to, after the call

The caller may write the result to a place its row declares it writes, besides what the
call writes. Where the arguments are evaluated that place is apart from what the other
roots read (`row_write_apart`). Joined to the places the call writes, it stays so in
every store the call can leave (`ArgumentsMade.written_back`): the comparisons of a
replay ask of each place only what the caller's row gives (`RowWrite`). The call's
result and the acts after it are not read.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites CallWriteApart

/-- A change at some places is one at these and another, where the places around that
other one hold parts. -/
theorem changed_more {ws : List (String × Place)} {x : String × Place} {s t : Store}
    (changed : Changed (Listed ws) s t) (around : ∀ z : Place, z.covers x.2 = true → z ≠ x.2 → SameParent s s z) :
    Changed (Listed (x :: ws)) s t := by
  refine ⟨fun z off => changed.frame z fun q ⟨r, hq⟩ => off q ⟨r, List.mem_cons_of_mem _ hq⟩, ?_⟩
  rintro p ⟨r, listed⟩ z above ne clear
  have clear' : ∀ q, Listed ws q → q.covers z = false := fun q ⟨r, hq⟩ => clear q ⟨r, List.mem_cons_of_mem _ hq⟩
  rcases List.mem_cons.mp listed with eq | old
  · have eq : p = x.2 := congrArg Prod.snd eq
    subst eq
    by_cases hit : ∃ q, Listed ws q ∧ z.covers q = true
    · obtain ⟨q, hq, over⟩ := hit
      refine changed.above q hq z over ?_ clear'
      intro same
      have no := clear' q hq
      rw [same, ov_covers_refl] at no
      cases no
    · have value : ownedAt t z = ownedAt s z := changed.value fun q hq => by
        unfold Place.overlaps
        rw [clear' q hq, Bool.false_or]
        exact Bool.eq_false_iff.mpr fun over => hit ⟨q, hq, over⟩
      have here := around z above ne
      unfold SameParent at here ⊢
      rw [value]
      exact here
  · exact changed.above p ⟨r, old⟩ z above ne clear'

/-- A place is apart from what every root but one reads, each length an element is looked
up by included. A write of the caller's own asks this where a call's asks less
(`PhysicalApart`). -/
structure ReadsApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) (q : Place) : Prop where
  ordinary : ∀ {r ver p}, (r, ver) ∈ st.roots → root ≠ r → st.formal? r = none →
    a.place r = some p → q.overlaps p = false
  formal : ∀ {r ver d c ty}, (r, ver) ∈ st.roots → root ≠ r → st.formal? r = some d →
    a.capture d = some c → st.tyOf ver = some ty →
    ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c), ∀ z,
      placeOf c part.path = some z → PartApart q z part

/-- A place that the caller's row can write, of a parameter's storage or of an opened
state with one name, stays apart from what every other root reads in any store that a
replay of the call's writes leaves. -/
theorem ArgumentsMade.written_back {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
    {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (K : OwnWriteApart.RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src c.made c.earlier c.s c.g).entry c.g.readAct)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args)
    {v : SValuation} (given : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v)
    {x : String × Place} (good : RowWrite R w src c.made c.g fn.boundary o rt c.state c.a1 x)
    (single : c.state.formal? x.1 = none → OpenedOnce c.state c.a1 x.2.root)
    (around : ∀ z : Place, z.covers x.2 = true → z ≠ x.2 → SameParent c.a1.store c.a1.store z)
    {a2 : ArrivalAt (R.setting src)} {finish : Store}
    (replay : ReplayedWrites (callPlaces (R.setting src) c.state c.info v c.a1.store) c.a1 a2 finish) :
    ReadsApart c.state a2 x.1 x.2 := by
  have rooted : c.state.formalsRooted = true := formed_roots (call_formed h.accepts h.reads c.at_.into c.at_.state).1
  have placed : RootsPlaced R src c.made c.earlier c.s c.g c.a1 := fun r => .inl (congrFun c.at_.place r)
  have writes : ∀ z ∈ x :: callPlaces (R.setting src) c.state c.info v c.a1.store,
      RowWrite R w src c.made c.g fn.boundary o rt c.state c.a1 z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact good
    · exact call_row_write K outside c.at_.into c.at_.state on given cov hz
  have once : ∀ z ∈ x :: callPlaces (R.setting src) c.state c.info v c.a1.store,
      c.state.formal? z.1 = none → OpenedOnce c.state c.a1 z.2.root := by
    intro z hz none_
    rcases List.mem_cons.mp hz with rfl | hz
    · exact single none_
    · exact K.reach.calledOnce c.q c.before c.info c.after c.st c.a1 c.args c.at_.into c.at_.state on v given cov z hz
  have changed := changed_more (changed_at_return replay.outside replay.around) around
  have separate := covering_writes K outside on placed given writes fun z hz _ _ none_ _ _ => once z hz none_
  have before : PhysicalApart c.state c.a1 x.1 x.2 := .of_place
    (row_write_apart K outside on placed given cov rooted good (once x List.mem_cons_self))
  constructor
  · intro r ver p mem ne hd hp
    rw [replay.same.2.1] at hp
    exact before.ordinary mem ne hd hp
  · intro r ver d held ty mem ne hd cap ht part hp z hz
    unfold ArrivalAt.capture at cap
    rw [replay.same.1, replay.same.2.1] at cap
    unfold ArrivalAt.inputs at hp
    rw [replay.same.1, replay.same.2.1] at hp
    by_cases hit : ∃ y ∈ x :: callPlaces (R.setting src) c.state c.info v c.a1.store, y.1 = r ∧ y.2.covers z = true
    · obtain ⟨y, hy, root, over⟩ := hit
      exact apart_below_write separate List.mem_cons_self hy (by rw [root]; exact ne) over
    · exact c.observed_apart h free so K outside on given cov writes a2 changed r ver d held ty mem hd cap ht part hp z hz
        (fun y hy root over => hit ⟨y, hy, root, over⟩) x List.mem_cons_self ne

end Kernel.DescribeProof.Returns
