module

public import Whitefoot.RowActsStatements.Writes
public import Whitefoot.DescribeStatements.References
public import Whitefoot.DescribeStatements.Rows

/-!
See `research/investigations/spec-redesign/LEAN-L8/RowEvaluation.md` for evaluation assignments.
-/

@[expose] public section


namespace Kernel

/-! ## Evaluation (#2200, #2182, #2154) -/

/-- Only a direct borrow of a single place needs its target at the end
of this walk: the place exists, and a whole root holds an owned value,
complete or not. A stopped walk or a borrow of a run needs no such evidence. -/
def BorrowAtEnd (e : Tree) (fin : WalkEnd Held) : Prop :=
  borrowedOutright e ≠ none → ∀ t events p keys, fin = .gives t events (.ref p keys) → t.borrowedThere p = true

/-- The value clause separately, so the proof of a call can use it before
all the clauses of `ExpressionsTake` have been assembled. -/
def ValuesTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ e, (q, w e) ∈ typedExprs fn → RowOrigin R src f fn rd q w e → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e = some (acts, x) →
    ∀ st a held acc, InRow R src m prior s f acc acts st a held →
    TypedAfter rd st acts e x ∧
    ((R.code src).preparationNames f.point = none → (∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) s0 acc ∧ KeepsComplete s0 a.store) →
      ∀ fin : WalkEnd Held, Walks (Q := SourcePt) strand.reach a.store
          (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) fin → BorrowAtEnd e fin →
        WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
          (fun _ v h => StandsFor rd (st.applyAll acts) e x v h) [] fin)

/-- The test of the guard at a waiting frame. It can be checked again
at this same point after another strand has changed the object. A guard only
reads, so its acts leave the arrival what it was. -/
def GuardsTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  m.ended = none →
    ∀ s f strand callers o header seen next, m.strand? s = some strand → strand.pending = [] →
    strand.mode = .atomic o header seen next → strand.frames = f :: callers →
    (header.held o).any (fun i => m.strands.any fun y => y.id != strand.id && y.holding.contains i) = false →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ g, atomicGuard? tree = some g → (q, w g) ∈ typedExprs fn → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name g = some (acts, x) →
    ∀ st a held, InRow R src m prior s f [] acts st a held →
    TypedAfter rd st acts g x ∧
    ((∀ r, a.store.root? r = m.store.root? r) → (∀ i, i ∈ a.store.acts ↔ i ∈ m.store.acts) →
      ∀ fin : WalkEnd Held, TestWalks (header.held o) a.store
          (withExpr (R.params src) (R.source src) f.readAct rd.names fuel g) fin →
        WalkTaken st acts a held (fun _ a1 => a1 = a) (fun _ v h => StandsFor rd (st.applyAll acts) g x v h) [] fin)

/-- Resolution of a handle while the strand waits. The object can still
be held by another strand. -/
def HandlesTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  m.ended = none →
    ∀ s f strand callers o header seen next, m.strand? s = some strand → strand.pending = [] →
    strand.mode = .atomic o header seen next → strand.frames = f :: callers →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ x p, (x, p) ∈ atomicTargets tree → Walked fn q w p →
    ∀ name acts at_, placeActs rd name fuel p = some (acts, at_) →
    ∀ later st a held, InRow R src m prior s f [] (acts ++ later) st a held →
    ∀ fin : WalkEnd KeyedPlace, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) fin →
      WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct [] events st a (st.applyAll acts) a1)
        (fun a1 v place => a1.store.placeExists place.place = true → at_.InUse (st.applyAll acts) later →
          at_.Reads (st.applyAll acts) a1 v place) at_.paths fin

/-- A successful handle lookup includes the read at the end of the place
walk. The original row stands at that walk, or the waiting frame repeats
it with no preceding events. Both use the typed place at the outer scope. -/
def HandleValueTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel, (tree, rd, fuel, f.point.pos, id) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    rd.measure = measured? (R.params src) (R.source src) →
    ∀ p, p.prod = "place" → (f.point.pos, placeExpr p) ∈ typedExprs fn →
    ∀ name acts q, placeActs rd name fuel p = some (acts, q) →
    ∀ act : Act (R.setting src), q.reading name = some act →
    ∀ st a held acc, InRow R src m prior s f acc (acts ++ [act]) st a held →
    ((R.code src).preparationNames f.point = none ∧ Ready m s f ∧ ∃ k : Held → Row SourcePt, RowPrefix strand.reach
      (Code.rowAt (R.code src) f.point f.act) m.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z => .read z.place k) a.store acc) ∨
    (acc = [] ∧ m.ended = none ∧ strand.pending = [] ∧ ∃ callers o header seen next x,
      strand.mode = .atomic o header seen next ∧ strand.frames = f :: callers ∧ (x, p) ∈ atomicTargets tree) →
    ∀ t events i, Walks (α := Held) (Q := SourcePt) strand.reach a.store
      (fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z => .read z.place k)
      (.gives t events (.owned (.handle i))) →
    ∃ b out, ActsTaken (R.setting src) st (acts ++ [act]) a b held out ∧ b.store = t ∧
      ValidOn m s f.readAct acc events st a (st.applyAll (acts ++ [act])) b

/-- Each walk takes its acts. A walk of a strand's row is one the row came to
stand before, with the records `acc` (`RowPrefix`), and the complete values the
row can read there are in the arrival's store (`KeepsComplete`). Otherwise the
row could stop at an index whose value in the arrival is another, and the walk
from the arrival go on to a reference the row never reads. After a walk of a
row that gives its result, the arrival has the validity its events leave
(`ValidOn`), as `InRow` asks of the next. The names of a statement are those of
the activation it belongs to, for an overlap member the one that reached the
site.

- `values`: an expression that enters no function, whose value the name
  `exprActs` gives it has, a value of the expression's type (`StandsFor`).
  However the walk ends, the acts give that name a node of the type the reading
  gives the expression (`TypedAfter`), which is what a condition, a scrutinee,
  an argument and an operation are formed by. Only execution asks the
  consumer of a direct borrow for the target's existence (`BorrowAtEnd`).
- `places`: a place, found where the store has one there and the edge still
  uses it (`PlaceAt.InUse`), `later` being acts of the edge after the walk's.
  It is the storage its acts name or, read only, the length of selected
  entries (`PlaceAt.Reads`).
  It is walked with the fuel of the reading or less, as the place inside an
  atom is: the row of a statement that moves a part takes such a place.
- `guards`: `atomicStep` evaluates the guard over all required objects
  (`header.held o`) only when no other strand holds any of them [SHARE-2].
  Even with the target free, the strand waits if another strand holds a
  cancellation object named beside it. The row has already bound each
  handle's reference. The preceding acts must leave a store that agrees
  with the machine's at every root and on which activations are present
  (`Fixtures/RowActsInstances.lean`). This lets the walk use chapter 7's
  facts about guard reads in the live machine (`HeadersMatchTheirStatements`).
  The test takes place outside the row and has no row records.
- `handleValue` includes the final handle read at the original row and on replay.
- `handles`: the place of an atomic statement's handle, found again for a
  strand that waits at the statement, from an arrival with no record of a row
  (`InRow`). The edge into the block finds it before it binds the statement's
  reference, at the machine that tests the guard, where the row that found it
  is over. What it says is what `places` does.
- `calls`: the arguments of a call the row makes or starts (`CallsTake`). -/
structure ExpressionsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  values : ValuesTake R src env start m prior
  places : ∀ s f strand, (R.code src).preparationNames f.point = none → Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ n ≤ fuel, ∀ p, p.prod = "place" → Walked fn q w p → RowOrigin R src f fn rd q w p →
    ∀ name acts at_, placeActs rd name n p = some (acts, at_) →
    ∀ later st a held acc, InRow R src m prior s f acc (acts ++ later) st a held →
    (∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p k) s0 acc ∧ KeepsComplete s0 a.store) →
    ∀ fin : WalkEnd KeyedPlace, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names n p) fin →
      WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
        (fun a1 v place => a1.store.placeExists place.place = true → at_.InUse (st.applyAll acts) later →
          at_.Reads (st.applyAll acts) a1 v place) at_.paths fin
  guards : GuardsTake R src env start m prior
  handles : HandlesTake R src env start m prior
  handleValue : HandleValueTake R src env start m prior
  calls : CallsTake R src env start m prior

/-! ## Where a parameter's referent is led to -/

/-- Below a parameter's referent, each step of the paths the acts `later` go to leads to
a place in its version where it leads to one in the store, the same, and to none where
it leads to none. A state's version of a referent agrees with the store at what the
contract names alone (`formalAgreement`), so a subscript can lead to a slot in the one
and to none in the other (`Fixtures/StoreWays.lean`). With no step a path leads to the
referent itself, which a run has none of. -/
def ledAlike (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (later : List (Act σ)) : Bool :=
  later.all fun act =>
    match act.place? with
    | some ⟨.root r, path⟩ => (st.formal? r).isNone || (List.range path.length).all fun n =>
        placeUnder σ st v r (path.take (n + 1)) ==
          (formalPlace σ st v a r (path.take (n + 1))).filter a.store.placeExists
    | _ => true

theorem ledAlike.place {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {later : List (Act σ)}
    (led : ledAlike σ st v a later = true) {act : Act σ} (mem : act ∈ later) {r : String} {path more : SPath}
    (goes : act.place? = some ⟨.root r, path ++ more⟩) (below : (st.formal? r).isSome = true) (steps : path ≠ []) :
    placeUnder σ st v r path = (formalPlace σ st v a r path).filter a.store.placeExists := by
  have each := List.all_eq_true.1 led act mem
  rw [goes] at each
  dsimp only at each
  have some_ : (st.formal? r).isNone = false := by
    cases h : st.formal? r with
    | none => rw [h] at below; cases below
    | some _ => rfl
  rw [some_, Bool.false_or] at each
  have long : 0 < path.length := List.length_pos_iff.2 steps
  have one := List.all_eq_true.1 each (path.length - 1)
    (List.mem_range.2 (by rw [List.length_append]; omega))
  rw [Nat.sub_add_cancel long, List.take_left] at one
  exact eq_of_beq one

/-- What the version of a parameter's referent `r` is to have for a path below it to be
followed there: the parameter is valid at the arrival, and the version has a content.
For a range, `ReadBase` types each element that is present. -/
def ReferentHeld (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (r : String) : Prop :=
  formalValid st a r = true ∧ ∃ ver ty V, st.rootVer r = some ver ∧ st.tyOf ver = some ty ∧
    contentValue (evalAll σ v st) ver = some V ∧ ReadBase σ ty (some V) (st.projectionOf r).isSome

/-- Each parameter's referent that the acts `later` go below is held (`ReferentHeld`). -/
def ReferentsHeld (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (later : List (Act σ)) : Prop :=
  ∀ act ∈ later, ∀ r path, act.place? = some ⟨.root r, path⟩ → path ≠ [] → (st.formal? r).isSome = true →
    ReferentHeld σ st v a r

/-- Selecting a captured slot needs only the count. Continuing below it
needs its element in the current version. #2199 supplies this at the cut
where the offset has a value and selects a captured element. -/
def ProjectedElementsHeld (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (later : List (Act σ)) : Prop :=
  ∀ act ∈ later, ∀ r i rest, act.place? = some ⟨.root r, .index i :: rest⟩ → rest ≠ [] →
    ∀ d, st.formal? r = some d → d.mode.isSome = true → formalValid st a r = true →
    ∀ b es ks, a.capture d = some (.range b es ks) →
    ∀ z p, contentIndex (evalAll σ v st) (st.canon i) = some z → 0 ≤ z → es[z.toNat]? = some p →
    ∀ ver w, st.rootVer r = some ver → contentValue (evalAll σ v st) ver = some w →
      (w.at? [z.toNat]).isSome = true

/-- Along an edge of an activation, from the state before it and after some of its
acts, the acts still to come are led below a parameter's referent as the store leads
them (`ledAlike`). The version conditions come from #2199. The actual row prefix at the
read gives existence of populated roots (#2122), even after an atomic entry. A
program that is accepted has the bound of each subscript there derived, and a derivation
says nothing of a referent that the contract does not name: where the bound is a
requirement, the row need not read the referent [EFF-2], and what keeps the version's
length and tags is that the call was apart from what the contract reads [EFF-5]. -/
def LeadsAlike (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      ReferentsHeld (R.setting src) (st.applyAll pre) v a1 post →
      ProjectedElementsHeld (R.setting src) (st.applyAll pre) v a1 post →
      (∀ r, (a1.store.root? r).isSome = true → a1.store.rootExists r = true) →
      ledAlike (R.setting src) (st.applyAll pre) v a1 post = true

/-- #2191. It takes from `ReferentsTyped` that the store holds a value of the referent's
type where a parameter leads, and from `ReferentsKnown` that a parameter whose referent
an act names has there what it was passed. -/
def ReferentsLedAlike : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → EveryDescribed LeadsAlike

/-! ## The key sets of a reference whose root the source knows -/

/-- Where the source knows the root a reference binding refers to (`ActReads.referent`), and
the binding is valid, the reference it holds depends on the key sets the root is reached
under and on no others (`rootKeys`): those of what a parameter was passed, and none for a
root no reference leads to. Such a binding refers to the whole of the root, by a chain of
references formed of whole places, none of which the source assigns again
(`referentWithin`), and a reference that a key set chose is of a part [PRE-1, REF-2]. The
acts form a reference below the root without the binding, and the row forms it through
the binding, with the key sets the binding holds.

The prefix ends just before the binding read, where its version is present
and the parameter supplying a formal root is valid. For a target evaluated
after a call in this row, the prefix starts at the continuation (`EdgeFrom.called`)
with the inputs and history left by the call. -/
def KeepsRootKeys (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f st a inputs, EdgeFrom R src m prior s f st a inputs →
    ∀ acts pre post, (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ r root p h, rd.referent r = some root → a1.place r = some p →
      (R.setting src).refValid a1.history p.root = true → a1.store.get? p = some h →
      ((st.applyAll pre).rootVer r).isSome = true → formalValid (st.applyAll pre) a1 root = true →
      h.selectors = rootKeys (st.applyAll pre) a1 root

/-- #2201 proves the equality at both origins using the known referents of #2193. -/
def RootKeysKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsKnown → EveryDescribed KeepsRootKeys

/-- An expression that moves a binding or exchanges two places writes, and one
that reads through a reference reads at its target. A read has the type of its
root's version, which is the source's (`SourceRootsTyped`), and where the code
does not know the root, the type of the reference's referent, which is what the
store has there (`ReferentsTyped`). A subscript below a parameter's referent leads to
one slot in the version and in the store (`ReferentsLedAlike`). A reference formed below
one whose root the source knows has the key sets of that one (`KeepsRootKeys`). -/
def ExpressionsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      OthersAndAtomic → EveryDescribed ExpressionsTake

end Kernel
