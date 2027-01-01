module

public import Whitefoot.StateProof.Header.ChosenVisits

/-! # An answer does not depend on an alternative a visit did not select

A visit fixes the integers of the paths its edge delivered. The ownership side
keeps a number at each index of the header's other alternatives too. Another
number there is met by another valuation of the state that covers the same
arrival. `free_answer` applies this to the comparisons of two header identities
at the header's own node. Fixed subscripts, lengths and the nodes of the loop's
body are the subject of `Carried.inputs`, at the ownership side's own numbers. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T} {b : Body T}
  {pr : Nat → Query T → Bool} {j : Nat} {heads : Nat → Option String} {input : AState T} {E I : State σ}
  {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ} {v0 v : SValuation} {val next other : Valuation}
  {act : ActId} {hs : List (Holder T)} {before tracks : Holder T → Loc T → Prop} {Known : Sym → Prop}
  {saved : Nat → String → Option Held} {visited : Visits T}

omit [DecidableEq T] in
/-- `other` differs from `next` only at the indices of locations the visit did
not select: the known steps of each delivered path and the symbols of the
earlier visits keep their integers. -/
structure Unselected (j : Nat) (input : AState T) (tracks : Holder T → Loc T → Prop) (Known : Sym → Prop)
    (next other : Valuation) : Prop where
  delivered : ∀ g ∈ input.holders, g.invalid = none → ∀ L ∈ g.targets, tracks g L →
    ∀ i ∈ L.known.steps.flatMap StepR.syms, other i = next i
  earlier : ∀ i, Known i → (∀ g root tags e, i ≠ .header j g root tags e) → other i = next i

omit [DecidableEq T] in
private theorem Positions.same {S : State σ} {u : SValuation} {t : RefTarget} {ss : List (StepR T)}
    (p : Positions S u t ss next) (same : ∀ i ∈ ss.flatMap StepR.syms, other i = next i) :
    Positions S u t ss other := by
  intro k y i atY atI
  rw [same i (List.mem_of_getElem? atI)]
  exact p k y i atY atI

/-- The visit as `Carried.visited` has it, for any integers at the indices of
the alternatives not selected. -/
theorem Carried.visited_free (c : Carried tc act heads I v val hs before Known saved visited)
    (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (ha : ArrivesAtHeader σ E h nexts I a v)
    (from_ : SummaryFrom σ E I h v (h.atArrival E I a v (h.indexValues I v)) a)
    (one : Distinct (headerSummaries E h) b j input) (nodes : ∀ n ∈ E.nodes, n ∈ I.nodes)
    (chosen : ∀ g ∈ input.holders, g.invalid = none → ∃ L ∈ g.targets, tracks g L ∧
      Measures tc next a.store act g L)
    (selects : ∀ g ∈ input.holders, required (reboundAt b j) g = true → ∀ L ∈ g.targets, tracks g L →
      Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) next g L)
    (others : ∀ u, HeaderInputs σ E h a v u → Between E I (headerSummaries E h) v u →
      ∀ g ∈ input.holders, g.invalid = none → g.name ∉ reboundAt b j → ∀ L ∈ g.targets, tracks g L →
        Aligned (headerSummaries E h) u next g.name L)
    (placed : ∀ g ∈ input.holders, required (reboundAt b j) g = true →
      a.place g.name = some (Place.binding act g.name))
    (older : ∀ i, Known i → (∀ g root tags e, i ≠ .header j g root tags e) → next i = val i)
    (free : Unselected j input tracks Known next other)
    (fits : ∀ i, HeaderSyms b j input i →
      inTypeRange σ (.owned (.int 64 false (Int.ofNat (other i)))) (σ.int 64 false) = true) :
    ∃ u, CoversUnder σ (headerSummaries E h) a u ∧ HeaderInputs σ E h a v u ∧ SummaryFrom σ E I h v u a ∧
      Carried tc act heads (headerSummaries E h) u other input.holders tracks (AfterVisit heads E b j input Known)
        (savedAfter heads E b j input act a.store saved) (visitedAfter b j input a.store visited) := by
  refine c.visited read A ha from_ one nodes ?_ ?_ ?_ placed fits
    fun i known outer => (free.earlier i known outer).trans (older i known outer)
  · intro g mem valid
    obtain ⟨L, hL, track, measured⟩ := chosen g mem valid
    exact ⟨L, hL, track, measured.moved (free.delivered g mem valid L hL track)⟩
  · intro g mem req L hL track
    have valid : g.invalid = none := by simpa using (Bool.and_eq_true_iff.1 req).1
    obtain ⟨ls, d, t, hr, hd, incoming, roots, loc, pick, rooted, reads⟩ := selects g mem req L hL track
    exact ⟨ls, d, t, hr, hd, incoming, roots, loc, pick, rooted,
      Positions.same reads (free.delivered g mem valid L hL track)⟩
  · intro u inputs B g mem valid off L hL track
    obtain ⟨t, picked, rooted, reads⟩ := others u inputs B g mem valid off L hL track
    exact ⟨t, picked, rooted, Positions.same reads (free.delivered g mem valid L hL track)⟩

/-- A comparison of header identities that the state `headerSummaries E h`
derives at the header's node holds of any integers at the alternatives not
selected on the visit. It covers neither a fixed subscript nor a length, and no
later node. The premises are those of the visit; none of them speaks of the
answer. -/
theorem free_answer (c : Carried tc act heads I v val hs before Known saved visited)
    (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (ha : ArrivesAtHeader σ E h nexts I a v)
    (from_ : SummaryFrom σ E I h v (h.atArrival E I a v (h.indexValues I v)) a)
    (one : Distinct (headerSummaries E h) b j input) (nodes : ∀ n ∈ E.nodes, n ∈ I.nodes)
    (chosen : ∀ g ∈ input.holders, g.invalid = none → ∃ L ∈ g.targets, tracks g L ∧
      Measures tc next a.store act g L)
    (selects : ∀ g ∈ input.holders, required (reboundAt b j) g = true → ∀ L ∈ g.targets, tracks g L →
      Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) next g L)
    (others : ∀ u, HeaderInputs σ E h a v u → Between E I (headerSummaries E h) v u →
      ∀ g ∈ input.holders, g.invalid = none → g.name ∉ reboundAt b j → ∀ L ∈ g.targets, tracks g L →
        Aligned (headerSummaries E h) u next g.name L)
    (placed : ∀ g ∈ input.holders, required (reboundAt b j) g = true →
      a.place g.name = some (Place.binding act g.name))
    (older : ∀ i, Known i → (∀ g root tags e, i ≠ .header j g root tags e) → next i = val i)
    (free : Unselected j input tracks Known next other)
    (fits : ∀ i, HeaderSyms b j input i →
      inTypeRange σ (.owned (.int 64 false (Int.ofNat (other i)))) (σ.int 64 false) = true)
    (point : ∀ u, CoversUnder σ (headerSummaries E h) a u → ArrivalValues.AtPoint (headerSummaries E h) a u)
    {q : Query T} {clause : Stated} (translated : q.toValues heads b j (headerSummaries E h) = some clause)
    (derived : ObligationProblem.derivesValues (headerSummaries E h) [] [] clause = true)
    (asks : ∀ i ∈ q.compared.1, AfterVisit heads E b j input Known i) (indices : q.compared.2 = none) :
    ∀ x, KeyVals other x → q.holds tc x a.store act = true := by
  obtain ⟨u, cover, _, _, carried⟩ := c.visited_free (act := act) read A ha from_ one nodes chosen selects others placed
    older free fits
  have pt := point u cover
  have holds := valueDerivationSound σ (headerSummaries E h) [] [] [] [] clause u a.entry a.store a.history pt.laws
    derived pt.wf cover.2.2.1 cover.2.2.2.2 (StateProof.constantsInStore_stores pt.folds rfl rfl)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  intro x keys
  refine StateProof.Identities.headAnswersAgree σ T tc heads b j (headerSummaries E h) u a.entry a.store a.history
    x act q clause pt.wf translated ?_ ?_ holds
  · intro i mem y name
    have known := asks i mem
    obtain ⟨l, g, root, tags, e, rfl⟩ := carried.header known
    change identityIn heads (headerSummaries E h) (.header l g root tags e) = some y at name
    have plain : (Sym.header l g root tags e).keyed = false := by
      cases keyed : (Sym.header l g root tags e).keyed with
      | false => rfl
      | true => simp [identityIn, keyed] at name
    refine ⟨_, carried.reads _ known y name, Int.natCast_nonneg _, ?_⟩
    rw [keys _ plain]
    rfl
  · intro p lone
    rw [indices] at lone
    cases lone

#print axioms free_answer

end Kernel.HeaderPaths
