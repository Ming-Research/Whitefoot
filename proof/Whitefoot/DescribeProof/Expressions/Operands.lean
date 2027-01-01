module

public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.Evaluated
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.Expressions.Conditions

/-!
# The induction over atoms and places (part L8, #2182)

An atom reads a place, and a place's steps have atoms, so the two are proved
together, by the fuel the row walks them with. What each fuel gives is
`AtomsTo` and `PlacesTo`: of every walk with that fuel or less, by whatever
walks it (`Walking`), its acts are taken (`Evaluated`). The acts are given with
a fuel of their own, since a statement's row and its edges count it apart.

`PlacesStep` is of places, the runs of elements they form and the atoms that
read a place or its measure. `Borrows.lean` proves the step for every other
atom and puts the two together (`operands_taken`). Both may use what
`OperandPremises` has.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}

/-! ## Where the names are -/

/-- The acts of an evaluation place no root, so they leave the names where they
are. -/
theorem NamesPlaced.after {σ : StateSetting} {names : List (String × String)} {act : ActId} {st : State σ}
    {a b : ArrivalAt σ} {held out : SValuation → Prop} {acts : List (Act σ)}
    (placed : NamesPlaced names act st a held) (taken : ActsTaken σ st acts a b held out)
    (rootless : Formed.Rootless acts) : NamesPlaced names act (st.applyAll acts) b out := by
  intro v holds covers x r scope
  obtain ⟨⟨u, before, covered⟩, _, _, place⟩ := FormsProof.acts_back taken ⟨v, holds, covers⟩
  rw [place r (FormsProof.unplaced rootless r)]
  exact placed u before covered x r scope

/-! ## What the induction takes -/

/-- The two modes in which #2199 supplies parameter validity. A handle
can be evaluated while another strand holds the object. -/
def EvaluatingFrame (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Prop :=
  Ready m s f ∨ (m.ended = none ∧ ∃ strand callers o header seen next,
    m.strand? s = some strand ∧ strand.pending = [] ∧ strand.mode = .atomic o header seen next ∧
    strand.frames = f :: callers)

/-- The count at a cut is about the actual store at that cut. -/
def StoreCounts (s : Store) : Prop :=
  ∀ p h, s.get? p = some h → h.counted

/-- What each case may use, whatever walks and whatever edge it walks beside: what the
source and its judgments give of the edges (`EdgeFacts`); that `rd`, with the position `q`
its types are read at and the tree `written` the source has for one of its trees, is a
reading of the statement at the point of the frame `f`; that the walker's edge is one of
them, where the walker stands beside the row; and the key sets a parameter's referent has,
all along it. -/
structure EdgePremises (W : EdgeSource (R.setting src)) (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn)
    (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree) : Prop where
  facts : EdgeFacts R src f fn W
  reads : ∃ tree fuel, (tree, rd, fuel, q, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  edge : ∀ {acts st a held}, K.Edge acts st a held → W.At acts st a held
  inRow : ∀ {acts st a held row acc}, K.Edge acts st a held → K.Stands row acc st a →
    ∃ recorded, W.row recorded acts st a held
  keys : ∀ {st0 a0 inputs pre post a1 out v}, W.begins st0 a0 inputs → W.edge st0 (pre ++ post) →
    ActsTaken (R.setting src) st0 pre a0 a1 inputs out → out v →
    CoversUnder (R.setting src) (st0.applyAll pre) a1 v →
    ∀ r root p h, rd.referent r = some root → a1.place r = some p →
      (R.setting src).refValid a1.history p.root = true → a1.store.get? p = some h →
      ((st0.applyAll pre).rootVer r).isSome = true → formalValid (st0.applyAll pre) a1 root = true →
      h.selectors = rootKeys (st0.applyAll pre) a1 root
  /-- Where the row and the arrival can be at different stores, the row did not
  read a key set with a part missing (`KeySetsWhole`). -/
  sets : ¬ E → ∀ {acc st a}, ¬ K.Stands (.outside "the selecting key set is malformed") acc st a

/-- What each case may use of the whole program, whatever walks: the premises `ExpressionsTakeActs`
has, at the machine `m`, but for what the walker takes itself (`rowWalking`
has the writes); and that `rd`, with the position `q` its types are read at and
the tree `written` the source has for one of its trees, is a reading of the
statement at the point of the frame `f` (`rowReads`). -/
structure OperandPremises (env : Env) (start : EntryStart) (received : start.Formed) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn) (rd : ActReads (R.setting src))
    (q : SPos) (written : Tree → Tree) : Prop where
  premises : ∃ (w : Witness R) (permits : HostPermits), StaticPremises w permits src env start received
  so : DescribedSoFar (R := R) src env start received m prior
  storeCounts : StoreCounts m.store
  covered : StepStaysCovered
  formed : AcceptedCodeFormed
  typed : SourceRootsTyped
  others : OthersAndAtomic
  ways : KeepsWays R src env start m prior
  selects : SelectsReferences R src env start m prior
  referents : TypesReferents R src env start m prior
  led : LeadsAlike R src env start m prior
  keys : KeepsRootKeys R src env start m prior
  fn_ : (R.source src).fn? f.point.fn = some fn
  reads : ∃ tree fuel, (tree, rd, fuel, q, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  /-- What the walker says is next on its edge is so of the frame's point. -/
  active : EvaluatingFrame m s f
  /-- A guard checks the trace at the empty prefix. A row and a handle
  use the events of the walk up to this cut. -/
  inRow : ∀ {acts st a held row acc}, K.Edge acts st a held → K.Stands row acc st a →
    ∃ recorded, InRow R src m prior s f recorded acts st a held
  edge : ∀ {acts st a held}, K.Edge acts st a held → OnEdge R src m prior s f acts st a held
  /-- Where the row and the arrival can be at different stores, the row did not
  read a key set with a part missing (`KeySetsWhole`). -/
  sets : ¬ E → ∀ {acc st a}, ¬ K.Stands (.outside "the selecting key set is malformed") acc st a

/-- A row comes to no key set with a part missing. That stop is a fault of typing
(`stuckOwner`): a value of the type `KeySet` is one `KeySet.ofOwned` reads. -/
def KeySetsWhole (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (_ : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, Ready m s f → m.strand? s = some strand → ∀ u acc,
    ¬ RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.outside "the selecting key set is malformed") u acc

/-- `KeySetsWhole` of every run described so far. -/
def SelectingSetsWhole : Prop := EveryDescribed KeySetsWhole

/-! ## What a fuel gives -/

/-- The last read before the machine walks the selected slots. A missing
extent means the selector stopped before it could form a run. -/
abbrev DescriptorInput := KeyedPlace × Option (Nat × Nat)

def descriptorInputs (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
    (fuel : Nat) (d : DescriptorBorrow) (k : DescriptorInput → Row Q) : Row Q :=
  withPlace prm src act names fuel d.base fun q =>
    let finish := fun idx =>
      match selectorWord idx with
      | none => Row.outside "a subscript offset that is no u64"
      | some i => .read (q.place.below [d.selector.word]) fun v => k (q,d.selector.extent i v)
    match d.index with
    | some a => withAtom prm src act names fuel a finish
    | none => finish (.owned (.int 64 false 0))

def descriptorSlots (d : DescriptorBorrow) (input : DescriptorInput) (k : Held → Row Q) : Row Q :=
  match input.2 with
  | none => .outside "a run past the elements of the run it is taken of"
  | some (lo,hi) => withRun (some d.sub) input.1.borrowed (.owned (.int 64 false lo))
      (.owned (.int 64 false hi)) k

def descriptorRow (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
    (fuel : Nat) (d : DescriptorBorrow) (k : Held → Row Q) : Row Q :=
  descriptorInputs prm src act names fuel d fun input => descriptorSlots d input k

section Motive

variable (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos)
  (written : Tree → Tree)

/-- The walk `W` of the atom `a` from the store `s` forms a reference to a place that
the store it leaves does not have, or to a whole root that holds no owned value there
(`Store.borrowedThere`). The act that forms a reference is taken only where the paths
of the state lead to a place of the store and the version it reads has content, so of
such a borrow the acts say nothing. A row that needs the value of an operand stops at any reference.
Where a reference is used, who uses it knows that the place is there. -/
def BorrowsNothing (W : (Held → Row Q) → Row Q) (a : Tree) (s : Store) : Prop :=
  borrowedOutright (atomExpr a) ≠ none ∧
    ∃ t evs p ks, K.Ends s W (.gives t evs (.ref p ks)) ∧ t.borrowedThere p = false

/-- The atom `a`, walked with the fuel `fuel`: from an arrival the walker stands
beside, its acts, the next of the edge, are taken, and the name they give it
stands for the value found (`StandsFor`), but where it borrows a place that is not
there (`BorrowsNothing`). -/
def AtomTaken (fuel : Nat) (a : Tree) : Prop :=
  ∀ fuel' name acts x, atomActs rd name fuel' a = some (acts, x) →
    ∀ later st b held acc k, K.Edge (acts ++ later) st b held → NamesPlaced rd.names f.readAct st b held →
    K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a k) acc st b →
    BorrowsNothing K (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) a b.store ∨
      Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) k acts
        (fun st _ v h => StandsFor rd st (atomExpr a) x v h) (Alike E) [] acc st b held

/-- Every atom the reading types is taken, walked with the fuel `n` or less. -/
def AtomsTo (n : Nat) : Prop :=
  ∀ fuel ≤ n, ∀ a, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a) → AtomTaken K rd fuel a

/-- What the same fuel gives of places.

- `places`: a place whose steps the reading types is the storage its acts name, or
  the readonly length of selected entries (`PlaceAt.Reads`),
  where the store has one there and the acts `later` still use it, and is found
  with the key sets of the reference it is reached through (`PlaceAt.Keys`).
- `runs`: a run of elements that a typed expression borrows, or that a place
  goes on from (`runsWithin`), is what the name given it stands for.
- `reads`: an atom that is a place reads it, or the measure it ends in. -/
structure PlacesTo (n : Nat) : Prop where
  places : ∀ fuel ≤ n, ∀ p, p.prod = "place" → Walked fn q written p → RowOrigin R src f fn rd q written p →
    ∀ fuel' name acts at_, placeActs rd name fuel' p = some (acts, at_) →
    ∀ later st b held acc k, K.Edge (acts ++ later) st b held → NamesPlaced rd.names f.readAct st b held →
    K.Stands (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc st b →
    Evaluated K (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) k acts
      (fun st c v place =>
        (c.store.placeExists place.place = true → at_.InUse st later → at_.Reads st c v place) ∧
          at_.Keys st v place.keys)
      Eq at_.paths acc st b held
  runs : ∀ fuel ≤ n, ∀ e run, borrowedRun e = some run → (q, written e) ∈ typedExprs fn → RowOrigin R src f fn rd q written e →
    ∀ fuel' name acts made, runActs rd name fuel' run e = some (acts, made) →
    ∀ later st b held acc k, K.Edge (acts ++ later) st b held → NamesPlaced rd.names f.readAct st b held →
    K.Stands (withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run k) acc st b →
    Evaluated K (withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run) k acts
      (fun st _ v h => StandsFor rd st e name v h) (Alike E) [] acc st b held
  descriptors : ∀ fuel ≤ n, ∀ o p d, runBorrow? p = none → entriesBorrow? rd.key p = none →
    rd.descriptorFor p = some d →
    (q, written (atomExpr (.node "atom" [.node "borrow_expr" [o,p]]))) ∈ typedExprs fn →
    RowOrigin R src f fn rd q written p →
    ∀ fuel' name as at_ ty root path base i, placeActs rd name fuel' p = some (as,at_) →
    rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o,p]])) = some ty →
    at_.storageRoot = some (root,path) → d.selector.target path = some (base,i) →
    ∀ later st b held acc k, K.Edge ((as ++ descriptorActs name root base ty d.selector i) ++ later) st b held →
    NamesPlaced rd.names f.readAct st b held →
    K.Stands (descriptorRow (R.params src) (R.source src) f.readAct rd.names fuel d k) acc st b →
    Evaluated K (descriptorRow (R.params src) (R.source src) f.readAct rd.names fuel d) k
      (as ++ descriptorActs name root base ty d.selector i)
      (fun st _ v h => StandsFor rd st (atomExpr (.node "atom" [.node "borrow_expr" [o,p]])) name v h)
      (Alike E) [] acc st b held
  reads : ∀ fuel ≤ n, ∀ p, p.prod = "place" → (q, written (placeExpr p)) ∈ typedExprs fn → RowOrigin R src f fn rd q written p →
    AtomTaken K rd fuel (.node "atom" [p])

end Motive

/-! ## The step for places -/

/-- The step for places (#2200): the atoms inside a place, a run or a measure
are walked with less fuel. -/
def PlacesStep : Prop :=
  ∀ (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (Q : Type) (E : Prop) (K : Walking (R.setting src) Q f.readAct E)
    (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree),
    OperandPremises env start received m prior s f K fn rd q written →
    ∀ n, AtomsTo K fn rd q written n → PlacesTo K fn rd q written (n + 1)

variable {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- A borrow of one place names a place in the store when the walk gives
the reference, and a whole root holds an owned value then. A run has its own formation step. -/
def BorrowPresent {σ : StateSetting} {act : ActId} (K : Walking σ Q act E) (e : Tree)
    (W : (Held → Row Q) → Row Q) (initial : Store) : Prop :=
  borrowedOutright e ≠ none →
    ∀ t events p keys, K.Ends initial W (.gives t events (.ref p keys)) → t.borrowedThere p = true

/-- One atom, with the continuation that will use its value. -/
theorem atom_evaluated (atoms : ∀ n, AtomsTo K fn rd q written n)
    {a : Tree} (is : a.prod = "atom") (typed : (q, written (atomExpr a)) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written a)
    {fuel fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : atomActs rd name fuel' a = some (acts, x))
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a k) acc st b)
    (present : BorrowPresent K (atomExpr a)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) b.store) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) k acts
      (fun st _ v h => StandsFor rd st (atomExpr a) x v h) (Alike E) [] acc st b held := by
  refine (atoms fuel fuel (Nat.le_refl _) a is ⟨typed, origin⟩ fuel' name acts x gives later st b held acc k edge placed
    row).resolve_left ?_
  rintro ⟨borrow, t, events, p, keys, walk, missing⟩
  cases missing.symm.trans (present borrow t events p keys walk)

/-- Without fuel every walk stops, for a reason that is none of an
operation's. -/
theorem placesTo_zero : PlacesTo K fn rd q written 0 := by
  refine ⟨fun fuel le p _ _ _ fuel' name acts at_ _ later st b held acc k _ _ _ => ?_,
    fun fuel le e run _ _ _ fuel' name acts made _ later st b held acc k _ _ _ => ?_,
    fun fuel le _ _ d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ _ => ?_,
    fun fuel le p _ _ _ fuel' name acts x _ later st b held acc k _ _ _ => ?_⟩
  · obtain rfl := Nat.le_zero.mp le
    have walk : (withPlace (R.params src) (R.source src) f.readAct rd.names 0 p : (KeyedPlace → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withPlace]
    rw [walk]
    exact .outside (by decide +kernel)
  · obtain rfl := Nat.le_zero.mp le
    have walk : (withRunOf (R.params src) (R.source src) f.readAct rd.names 0 run : (Held → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withRunOf]
    rw [walk]
    exact .outside (by decide +kernel)
  · obtain rfl := Nat.le_zero.mp le
    have walk : (descriptorRow (R.params src) (R.source src) f.readAct rd.names 0 d : (Held → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      unfold descriptorRow descriptorInputs
      rw [withPlace]
    rw [walk]
    exact .outside (by decide +kernel)
  · obtain rfl := Nat.le_zero.mp le
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names 0 (.node "atom" [p]) :
        (Held → Row Q) → Row Q) = fun _ => .outside "an atom nested deeper than its tokens" := by
      funext k
      rw [withAtom]
    rw [walk]
    exact .inr (.outside (by decide +kernel))

end DescribeProof
end Kernel
