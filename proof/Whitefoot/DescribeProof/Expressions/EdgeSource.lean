module

public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Expressions.ListedRuns
public import Whitefoot.RowActsStatements

/-!
# Any edge that is taken part of the way

`OnEdge` is of the edges of the whole program's symbolic code, from an arrival
the program's own execution describes. The induction over an evaluation reads
neither: it goes along the acts of an edge from where they begin. Here the edges
and the arrivals they begin at are a parameter (`EdgeSource`), and what the
induction reads of them is `EdgeTyping`. The whole program is one instance
(`wholeEdge`). The code a member of an overlap site is judged on has edges and
arrivals of its own.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open RootTypes StateProof StateProof.Extend

/-- Edges from one point, and the arrivals they are taken from.

- `edge`: that the acts are those of an edge whose first act is taken in the state.
- `begins`: the state, the arrival and the valuations an edge is taken from.
- `row`: that the row stands at the arrival too, with the records it has made, where the acts are next.
- `derives`: the derivation that judges the acts. -/
structure EdgeSource (σ : StateSetting) where
  edge : State σ → List (Act σ) → Prop
  begins : State σ → ArrivalAt σ → (SValuation → Prop) → Prop
  row : List RowEvent → List (Act σ) → State σ → ArrivalAt σ → (SValuation → Prop) → Prop
  derives : State σ → Obligation → Bool

/-- The arrival is part of the way along an edge of the source, `acts` being what
the edge does next. -/
def EdgeSource.At {σ : StateSetting} (W : EdgeSource σ) (acts : List (Act σ)) (st : State σ) (a : ArrivalAt σ)
    (held : SValuation → Prop) : Prop :=
  ∃ st0 a0 before after inputs, W.edge st0 (before ++ acts ++ after) ∧ st = st0.applyAll before ∧
    W.begins st0 a0 inputs ∧ ActsTaken σ st0 before a0 a inputs held

namespace EdgeSource.At

variable {σ : StateSetting} {W : EdgeSource σ} {xs ys : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
  {held out : SValuation → Prop}

/-- After the first acts of an edge the others follow on it. -/
theorem after (on : W.At (xs ++ ys) st a held) (taken : ActsTaken σ st xs a b held out) :
    W.At ys (st.applyAll xs) b out := by
  obtain ⟨st0, a0, before, after, inputs, mem, rfl, from_, first⟩ := on
  exact ⟨st0, a0, before ++ xs, after, inputs, by simpa using mem, (State.applyAll_append _ _ _).symm, from_,
    first.append taken⟩

/-- The first acts of an edge are on it. -/
theorem next (on : W.At (xs ++ ys) st a held) : W.At xs st a held := by
  obtain ⟨st0, a0, before, after, inputs, mem, same, from_, first⟩ := on
  exact ⟨st0, a0, before, ys ++ after, inputs, by simpa using mem, same, from_, first⟩

end EdgeSource.At

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn}

/-- What the source and its judgments give of the edges, whatever their arrivals hold.

- `formed`: each act is formed where it is taken.
- `formals`: a state an edge begins in is well formed, and its formals are referents.
- `typed`: the roots have the source's types all along an edge.
- `listed`: so does an ordinary range parameter's referent list its elements. -/
structure EdgeTyping (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (fn : SourceFn)
    (W : EdgeSource (R.setting src)) : Prop where
  reads : R.Reads src
  laws : StateLaws (R.setting src)
  fn_ : (R.source src).fn? f.point.fn = some fn
  formed : ∀ {st acts}, W.edge st acts → st.actsFormed acts = true
  formals : ∀ {st a inputs}, W.begins st a inputs → st.WellFormed = true ∧ Referents st
  typed : ∀ {st acts pre post}, W.edge st acts → acts = pre ++ post → WF (st.applyAll pre) ∧
    Typed (Want (R.params src) (R.stateParams src) (R.source src) fn (SPt.of f.point).pos (SPt.of f.point).phase)
      (st.applyAll pre)
  listed : ∀ {st acts pre post}, W.edge st acts → acts = pre ++ post →
    FormsProof.RunsListed (R.setting src) (st.applyAll pre)

/-- What the walks of an evaluation read of the edges beside the types: the stores an edge
is taken from hold the named constants, and the derivation is sound and answers for each
subscript and each payload step an act's place has, where acceptance asks them
(`subscriptRejections`, `payloadRejections`). -/
structure EdgeFacts (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (fn : SourceFn)
    (W : EdgeSource (R.setting src)) : Prop extends EdgeTyping R src f fn W where
  sound : DerivesSound (R.setting src) W.derives
  folds : ∀ {st a inputs}, W.begins st a inputs → StoresFold a
  subscripts : ∀ {st : State (R.setting src)} {pre post : List (Act (R.setting src))} {act : Act (R.setting src)}
    {base : PathBase} {i : String} {front tl : SPath}, W.edge st (pre ++ act :: post) →
      act.place? = some ⟨base, front ++ .index i :: tl⟩ →
    ∃ r, (st.applyAll (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) pre)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel W.derives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = []
  payloads : ∀ {st : State (R.setting src)} {pre post : List (Act (R.setting src))} {act : Act (R.setting src)}
    {base : PathBase} {variant g : String} {front tail : SPath}, W.edge st (pre ++ act :: post) →
      act.place? = some ⟨base, front ++ .payload variant g :: tail⟩ →
    ∃ view enum ty, (st.applyAll ((⟨base, front ++ .payload variant g :: tail⟩ : ActPath).settled front.length pre)).bindPlace
        ⟨base, front⟩ = some (view, enum, ty) ∧ askRel W.derives view (.isV enum false variant) = []

theorem EdgeTyping.mem {W : EdgeSource (R.setting src)} (T : EdgeTyping R src f fn W) : fn ∈ (R.source src).fns :=
  List.mem_of_find?_eq_some T.fn_

/-- The edges of the whole program's code from the point of the frame, taken from the
arrivals of the program's own execution. -/
def wholeEdge (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) : EdgeSource (R.setting src) where
  edge st acts := (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)
  begins := EdgeFrom R src m prior s f
  row := InRow R src m prior s f
  derives := R.derives src

variable {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {held : SValuation → Prop}

theorem _root_.Kernel.OnEdge.whole (on : OnEdge R src m prior s f acts st a held) :
    (wholeEdge R src m prior s f).At acts st a held := on

theorem EdgeSource.At.onEdge (on : (wholeEdge R src m prior s f).At acts st a held) :
    OnEdge R src m prior s f acts st a held := on

/-- Acceptance and the reading of the source give it of the whole program. -/
theorem wholeTyping (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) :
    EdgeTyping R src f fn (wholeEdge R src m prior s f) where
  reads := reads
  laws := laws
  fn_ := found
  formed := fun {st acts} mem => transfers_formed R src accepts reads _ st acts mem
  formals := fun origin => EdgeFrom.formals accepts reads laws origin
  typed := fun {st acts pre post} mem split => (coded R src accepts reads laws (List.mem_of_find?_eq_some found)).along
    _ st acts pre post mem (RootTypes.named_fn found).symm split
  listed := fun mem split => transfer_runs accepts reads laws found mem split

end DescribeProof
end Kernel
