module

public import Whitefoot.SyntaxProof.DeliveryBasics
public import Whitefoot.PathStands
public import Whitefoot.DescribeStatements.Common

/-!
# The walks and writes of a row (part L8)

The row and its symbolic edge each walk expressions, places and guards and
make writes. `LEAN-L8/1881.md` compares their orders. The parts distinguish
what a walk or write does from the order in which a statement's form uses it.
A walk reads the expressions and places at the positions where they are typed
(`typedExprs`, `Walked`). `PlaceAt.InUse` identifies a place still in use.
`DescribeProof/Rows.lean` uses the walk and write statements to prove
`RowTakesActs` and combines the two form statements into `FormsTakeActs`.
-/

@[expose] public section


namespace Kernel

/-! ## A walk of a row -/

/-- A guard's test `W`, which goes on with the value it finds, ends as the walk's
end says from the store `s`, as a part of a row does (`Walks`). It writes
nothing [SHARE-3]. -/
def TestWalks {α : Type} (holding : List ObjId) (s : Store) (W : (α → Row Bool) → Row Bool) : WalkEnd α → Prop
  | .gives s' _ x => s' = s ∧
      ∀ k acc, ∃ acc', evalTest holding (rowTest (W k)) s acc = evalTest holding (rowTest (k x)) s acc'
  | .stops why => ∀ k acc, evalTest holding (rowTest (W k)) s acc = .error why

section Taken

variable {σ : StateSetting}

/-- The acts of a walk, from the arrival `a` in the state `st`, are what the
walk's end says. A walk that gives a value takes them all, in the store the
walk left; `leaves` holds of its events and the arrival the acts leave, and
`says` of the value. A walk that stops for a reason of an
operation's takes the acts before a site that is undefined, and asks nothing of
the acts after it; the site is an act of the walk, or the act after the walk
that uses the place it was to find (`target`). -/
def WalkTaken {α : Type} (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (held : SValuation → Prop)
    (leaves : List RowEvent → ArrivalAt σ → Prop) (says : ArrivalAt σ → SValuation → α → Prop)
    (target : List ActPath) : WalkEnd α → Prop
  | .gives store events x => ∃ a1 out, ActsTaken σ st acts a a1 held out ∧ a1.store = store ∧ leaves events a1 ∧
      ∀ v, out v → CoversUnder σ (st.applyAll acts) a1 v → says a1 v x
  | .stops why => stuckOwner why = some .operations →
      (∃ pre rest act post a1 out, acts = pre ++ rest ++ act :: post ∧ ActsTaken σ st pre a a1 held out ∧
        ∀ v, out v → CoversUnder σ (st.applyAll pre) a1 v → UndefinedBefore σ (st.applyAll pre) v pre rest act) ∨
      ∃ pre rest a1 out, acts = pre ++ rest ∧ ActsTaken σ st pre a a1 held out ∧ target ≠ [] ∧
        ∀ v, out v → CoversUnder σ (st.applyAll pre) a1 v →
          ∀ act p, p ∈ target → act.place? = some p →
            UndefinedBefore σ (st.applyAll pre) v pre rest act

/-- The paths by which an act can use a place: below its root, and through the
reference it is reached by. -/
def PlaceAt.paths (q : PlaceAt) : List ActPath :=
  (q.root.map fun r => ⟨.root r, q.path⟩).toList ++ (q.through.map fun ref => ⟨.through ref, q.path⟩).toList

/-- A place as the acts reach it is the storage `p`: the root's path selects
it, and so does the one target the reference has, whichever the code knows. A
place reached through no reference is of a binding of the function's own, and
the reference another is reached through is valid at the arrival and resolves
in its store [REF-2]. The walk that found the place says so of the reference:
it read the binding, or an act of the walk made the value. -/
def PlaceAt.Is (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : Place) : Prop :=
  (∀ r, q.root = some r → placeUnder σ st v r q.path = some p ∧ (q.through = none → referentBinding r = none)) ∧
    ∀ ref, q.through = some ref → (∃ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t q.path = some p) ∧
      referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref

/-- The key sets a place is reached with: those of the reference it is reached
through, and none where no reference leads to it [REF-2]. -/
def PlaceAt.Keys (q : PlaceAt) (st : State σ) (v : SValuation) (keys : List Place) : Prop :=
  match q.through with
  | none => keys = []
  | some ref => (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some keys

/-- The part `path` of the target `t`, which the reference `ref` selects, is
the readonly number `w` of a map [PRE-1, MSR-1]. It is found from the state's
version, by the reference's own source, and from the content the reference has
in the store, and the two agree. Where the version is a whole map, a reference
to the number has a path there too, which leads to the same word. No path that a write could take leads there. -/
structure NumberAt (st : State σ) (v : SValuation) (s : Store) (ref : String)
    (t : RefTarget) (path : SPath) (ver : String) (w : EntriesWord) : Prop where
  marked : t.capture.isRun = true ∨ t.writable = false
  canonical : st.canon (st.canon ref) = st.canon ref
  version : st.rootVer t.root = some ver
  present : ∃ u, contentValue (evalAll σ v st) ver = some u
  physical : ∃ h ty, contentIn (evalAll σ v st) (st.canon ref) = some h ∧
    (st.tyOf (st.canon ref)).bind σ.referent = some ty ∧
    selectedReadPlace σ s (contentIndex (evalAll σ v st)) ty h (path.canonical st.canon) = some w.place ∧
    w.keys = h.selectors
  table : (ownedAt s w.map).any w.inMap = true
  immutable : throughPlace σ st v s ref t path = none
  source :
    let memo := evalAll σ v st
    let src := st.rangeSource t.root (t.capture.source (st.canon ref))
    let below := t.capture.below ++ path.canonical st.canon
    (∀ r, src.address σ (contentIndex memo) (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (contentValue memo ver) below = some r →
        r.1 = w.place ∧ (contentValue memo ver).bind (·.at? r.2) = some w.value) ∧
    src.number σ (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (st.tyOf ver) (contentValue memo ver) below t.path = some w

/-- The number `w` is what `path` below the reference `ref` reads at the
arrival: the one target the reference selects has it, and the reference is
valid and resolves, as `PlaceAt.Is` asks of an ordinary place. -/
structure NumberFound (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) (path : SPath)
    (t : RefTarget) (ver : String) (w : EntriesWord) : Prop where
  one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]
  valid : referenceValid st a v ref = true
  resolves : TemporarySelects σ st v a.store ref
  other : t.capture ≠ .plain
  recorded : t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root
  number : NumberAt st v a.store ref t path ver w

/-- A place reached through a reference to the length of selected entries,
with no step below it, is the number `w`. The code knows no root of such a
reference, whose selection only its holder has. Its target is marked as one that
may be a length (`RefTarget.writable`), also below a cover a header saved. -/
def PlaceAt.IsNumber (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (w : EntriesWord) : Prop :=
  q.root = none ∧ q.path = [] ∧ ∃ ref, q.through = some ref ∧ ∃ t ver,
    t.writable = false ∧ NumberFound st a v ref [] t ver w

/-- A place as the acts read it: the storage their paths lead to
(`PlaceAt.Is`), or the readonly number of selected entries, found with the key
sets of the selection. A write asks for the first
(`PlaceAt.Reads.written`). -/
def PlaceAt.Reads (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : KeyedPlace) : Prop :=
  q.Is st a v p.place ∨ ∃ w : EntriesWord, w.place = p.place ∧ w.keys = p.keys ∧ q.IsNumber st a v w

/-- No act that writes through a reference is formed where the place is the
number, so a place that is written is the storage its paths lead to. -/
theorem PlaceAt.Reads.written {q : PlaceAt} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : KeyedPlace}
    (reads : q.Reads st a v p) {x ver : String} {act : Act σ} (writes : q.writing x ver = some act)
    (formed : act.formedIn st = true) : q.Is st a v p.place := by
  rcases reads with is | ⟨_, _, _, _, _, ref, through, t, _, number, found⟩
  · exact is
  · simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst writes
    simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed
    have mem : t ∈ st.targetsOf st.nodes.length ref :=
      (List.mem_filter.1 (found.one.symm ▸ List.mem_singleton.2 rfl :
        t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
    have ordinary := (formed.1.1.1.2 t mem).2.2
    rw [number] at ordinary
    cases ordinary

/-- The state and the acts still to come on the edge have the place in use. A
place reached through no reference has its root in the state, a place with
steps is one that a later act goes to, or to a part of it, and where the code
does not know the root, every way to the point gives the reference a place.
Without the first, a name whose binding has left the state, as at the end of an
edge that leaves its block, would have to be found there. Without the second, so
would a payload of a value that an act has replaced by one of another variant.
Without the third, so would the referent of a reference that one arm of a
conditional put to a binding of its own, whose targets the state has of the other
arm alone (`copiedUnknown` in `Fixtures/SelectedReferences.lean`). Each act through
a reference asks the third where it is formed. -/
def PlaceAt.InUse (q : PlaceAt) (st : State σ) (later : List (Act σ)) : Prop :=
  (q.through = none → ∀ r, q.root = some r → (st.rootVer r).isSome = true) ∧
    (q.path = [] ∨ ∃ act ∈ later, ∃ p ∈ q.paths, ∃ more, act.place? = some ⟨p.base, p.path ++ more⟩) ∧
      (q.root = none → ∀ ref, q.through = some ref → st.placesKnown ref = true)

/-- The tree of an atomic statement whose expressions a point reads in the scope
of the statement's block: the statement at its entry, where its guard is a test of
the header, and the test of the guard at the point of the guard's call. -/
def guardRead? (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (s : Tree) : Option Tree :=
  if pt.sourcePhase == 0 && s.prod == "atomic_stmt" && !(atomicTargets s).isEmpty then some s
  else if pt.phase == guardCallPhase && s.prod == "atomic_stmt" then (guardCall? prm src f.name s).map guardTest
  else none

theorem sourcePhase_plain {pt : SourcePt} (caller : pt.caller = none) : pt.sourcePhase = pt.phase := by
  unfold SourcePt.sourcePhase
  rw [caller]

theorem sourcePhase_entry {pt : SourcePt} (entry : pt.sourcePhase = 0) : pt.phase = 0 := by
  unfold SourcePt.sourcePhase at entry
  split at entry
  · cases entry
  · exact entry

theorem guardRead_entry {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {s : Tree} (first : pt.sourcePhase = 0)
    (kind : s.prod = "atomic_stmt") (targets : (atomicTargets s).isEmpty = false) :
    guardRead? prm src f pt s = some s := by
  simp [guardRead?, first, kind, targets]

theorem guardRead_call {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {s g : Tree}
    (phase : pt.phase = guardCallPhase) (kind : s.prod = "atomic_stmt") (call : guardCall? prm src f.name s = some g) :
    guardRead? prm src f pt s = some (guardTest g) := by
  have later : (pt.sourcePhase == 0) = false := beq_eq_false_iff_ne.2 fun entry => by
    rw [sourcePhase_entry entry] at phase
    exact absurd phase (by decide)
  simp [guardRead?, later, phase, kind, call]

/-- What the trees of `guardRead?` are read by: the guard at the entry finds the
states just bound, and its call reads as a statement of the block does. -/
def guardedReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt) (s : Tree)
    (rd : ActReads σ) : ActReads σ :=
  { guardReadsAt sp f pt.pos s rd with
    referent := if pt.sourcePhase = 0 then (guardReadsAt sp f pt.pos s rd).referent else referentAt f (pt.pos ++ [0, 0]),
    place := if pt.sourcePhase = 0 then (guardReadsAt sp f pt.pos s rd).place
      else selectedReferent (prm.storage src) f (pt.pos ++ [0, 0]) }

theorem guardedReads_entry {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {rd : ActReads σ} (entry : pt.sourcePhase = 0) :
    guardedReads prm sp src f pt s rd = guardReadsAt sp f pt.pos s rd := by
  simp only [guardedReads, entry, ↓reduceIte]

theorem guardedReads_call {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {rd : ActReads σ} (phase : pt.phase = guardCallPhase) :
    guardedReads prm sp src f pt s rd = guardCallReads (prm.storage src) sp f pt.pos s rd := by
  have later : ¬ pt.sourcePhase = 0 := fun entry => by
    rw [sourcePhase_entry entry] at phase
    exact absurd phase (by decide)
  simp only [guardedReads, later, ↓reduceIte]
  rfl

/-- The point and the tree of a reading in the scope of a statement's block. -/
theorem guardRead_cases {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {s t : Tree}
    (h : guardRead? prm src f pt s = some t) : s.prod = "atomic_stmt" ∧
      (pt.sourcePhase = 0 ∧ t = s ∨ pt.phase = guardCallPhase ∧ ∃ g, guardCall? prm src f.name s = some g ∧ t = guardTest g) := by
  unfold guardRead? at h
  split at h
  · rename_i entry
    have entry := (Bool.and_eq_true_iff.mp entry).1
    cases h
    exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp entry).2, .inl ⟨eq_of_beq (Bool.and_eq_true_iff.mp entry).1, rfl⟩⟩
  · split at h
    · rename_i call
      obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp call).2,
        .inr ⟨eq_of_beq (Bool.and_eq_true_iff.mp call).1, g, found, rfl⟩⟩
    · cases h

/-- The position whose types a point's row reads its call by: the statement's, and for
the guard of an atomic statement the first of the statement's block. -/
def evalPos (pt : SourcePt) : SPos := if pt.phase = guardCallPhase then pt.pos ++ [0, 0] else pt.pos

theorem evalPos_plain {pt : SourcePt} (other : pt.phase ≠ guardCallPhase) : evalPos pt = pt.pos := by
  unfold evalPos
  split
  · contradiction
  · rfl

theorem evalPos_guard {pt : SourcePt} (phase : pt.phase = guardCallPhase) : evalPos pt = pt.pos ++ [0, 0] := by
  unfold evalPos
  split
  · rfl
  · contradiction

/-- What the walks of a statement read names by, as `symEdgesOf` gives it to
the edges: the statement's own trees and the reads of the point; the trees
over held values, where the statement or the expression its stage evaluates
moves a part (`heldMoves`), at the phase the symbolic code has the point at;
and the guard at the entry of an atomic statement, or where it calls a function
at the point of that call, which
reads the bindings of its block before the block can reassign them (`guardRead?`). With each
are the position its types are read at and the tree the source wrote for one of
its trees, by which the reading types it. -/
def rowReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt) :
    List (Tree × ActReads σ × Nat × SPos × (Tree → Tree)) :=
  match stmtAt f.body pt.pos with
  | none => []
  | some s0 =>
    let s := s0.stmt
    let fuel := s.tokens.length * 4 + 8
    let rd : ActReads σ :=
      { names := scopeAt f pt.pos, referent := referentAt f pt.pos, place := selectedReferent (prm.storage src) f pt.pos,
        litTy := sp.litTy, exprTy := sp.exprTy f pt.pos, measure := measured? prm src, key := prm.key src, storage := prm.storage src,
        fixed := knownReference f }
    (s, rd, fuel, pt.pos, id) ::
      ((heldMoves prm src f pt.pos (SPt.of pt).phase).map fun m =>
        (m.stmt, { rd with names := m.names pt.pos ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) },
          fuel, pt.pos, m.written)) ++
      match guardRead? prm src f pt s with
      | some t => [(t, guardedReads prm sp src f pt s rd, fuel, pt.pos ++ [0, 0], id)]
      | none => []

/-- A place that is a binding, or the referent of one, with no step below it.
The rows walk such places that the source does not write: the held value a
destructuring takes apart, and the place an exchange's or an update's operand
refers to where the operand is a reference variable. Its walk reads at most
that reference, so it takes nothing of the reading's types. Any name in scope
is such a place, whether or not the statement mentions it. -/
def barePlace (p : Tree) : Bool :=
  match p.kids with
  | [.node "pbase" [.leaf _]] => true
  | [.node "pbase" [.leaf _], s] => isReferentStep s
  | _ => false

/-- The suffixes of this operand that change when restored come from the
evaluated rewrite of this very row. The tuple keeps the symbolic fuel
independent of the fuel remaining in the operand walk. -/
def StepOrigin (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (fn : SourceFn)
    (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree) (k : Tree) : Prop :=
  k.prod = "psuffix" → written k = k ∨
    ∃ row ∈ heldRows (R.params src) (R.source src) fn f.point.pos,
      (∀ ph, row.1 = some ph → (SPt.of f.point).phase = ph) ∧
      f.point.pos ∈ fnPositions fn ∧ written = row.2.written ∧
      (∃ fuel, (row.2.stmt, rd, fuel, q, written) ∈
        rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) ∧ k ∈ heldSteps row.2

def RowOrigin (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (fn : SourceFn)
    (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree) (e : Tree) : Prop :=
  ∀ k, DeliveryProof.Desc k e → StepOrigin R src f fn rd q written k

namespace RowOrigin

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree} {e u : Tree}

theorem plain : RowOrigin R src f fn rd q id e := fun _ _ _ => .inl rfl

theorem below (o : RowOrigin R src f fn rd q written e) (d : DeliveryProof.Desc u e) :
    RowOrigin R src f fn rd q written u := fun k h => o k (h.trans d)

theorem kid (o : RowOrigin R src f fn rd q written e) (mem : u ∈ e.kids) :
    RowOrigin R src f fn rd q written u := by
  cases e with
  | leaf _ => cases mem
  | node p ks => exact o.below (.kid mem (.refl u))

theorem node {p : String} {ks : List Tree} (other : p ≠ "psuffix")
    (kids : ∀ k ∈ ks, RowOrigin R src f fn rd q written k) :
    RowOrigin R src f fn rd q written (.node p ks) := by
  intro k d is
  rcases d.node_inv with rfl | ⟨t, ht, h⟩
  · exact absurd is other
  · exact kids t ht k h is

theorem leaf {t : Tok} : RowOrigin R src f fn rd q written (.leaf t) := by
  intro k d is
  rw [d.leaf_inv] at is
  simp [Tree.prod] at is

theorem wrap {p : String} (o : RowOrigin R src f fn rd q written e) (other : p ≠ "psuffix") :
    RowOrigin R src f fn rd q written (.node p [e]) :=
  node other fun _ h => by cases List.mem_singleton.mp h; exact o

theorem borrow (o : RowOrigin R src f fn rd q written e) :
    RowOrigin R src f fn rd q written (borrowOf e) := by
  refine wrap (p := "expr") ?_ (by decide)
  refine wrap (p := "atom") ?_ (by decide)
  refine node (p := "borrow_expr") (by decide) ?_
  intro k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact leaf
  · exact o

theorem cell (o : RowOrigin R src f fn rd q written e) (reads : R.Reads src)
    (hf : fn ∈ (R.source src).fns) (mem : u ∈ e.kids) (suffix : u.prod = "psuffix") :
    (R.params src).subscript (R.source src) (written u) = (R.params src).subscript (R.source src) u := by
  rcases o.kid mem u (.refl u) suffix with same | ⟨row, hr, _, pos, back, _, step⟩
  · rw [same]
  · rw [back]
    exact reads.places.heldCells fn hf _ pos row hr u step

end RowOrigin

/-- A place whose steps the reading speaks of at the position `q`, `written`
giving the tree the source wrote: one it types there, one with no steps to
speak of, or the map prefix of a typed selection
[OP-4]. The key set itself is a typed offset of the selection. -/
def Walked (f : SourceFn) (q : SPos) (written : Tree → Tree) (p : Tree) : Prop :=
  (q, written (placeExpr p)) ∈ typedExprs f ∨ barePlace p = true ∨
    ∃ whole step set, (q, written (placeExpr whole)) ∈ typedExprs f ∧
      placedLast? whole = some (p, step, set)

/-- The value named `x` after the acts has the type the reading gives the
expression `e`, where it gives one. -/
def TypedAfter (rd : ActReads σ) (st : State σ) (acts : List (Act σ)) (e : Tree) (x : String) : Prop :=
  ∀ t, rd.exprTy e = some t → (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t

/-- The name `x` stands in the state for `h`, a value of the type the reading
gives the expression `e`, where it gives one. An operation's operands are typed
by it, and so is what a return hands on. -/
def StandsFor (rd : ActReads σ) (st : State σ) (e : Tree) (x : String) (v : SValuation) (h : Held) : Prop :=
  contentIn (evalAll σ v st) (st.canon x) = some h ∧ ∀ t, rd.exprTy e = some t → typedHeld σ h t = true

end Taken

/-! ## Part of the way along an edge -/

/-- From where the acts of an edge of the point of frame `f` are taken: the
state `st0` there, the arrival and the valuations.

- `point`: the frame's point, at the reading of the newest machine.
- `called`: after the call the frame's row makes in place, at the call's
  continuation. The acts that evaluate its arguments lead to `a1`, where the
  call's evaluation leaves the row (`CalledInPlace`), and the arrival after the
  call is that one with the history the evaluation's records leave. The
  operands are all owned, so the call has no reference arguments. The acts
  that follow are the row's own still: it takes the result, and may read more
  places before it writes. -/
inductive EdgeFrom (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) :
    State (R.setting src) → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | point (st0 : State (R.setting src)) (inputs : SValuation → Prop) :
      R.stateAt src (SPt.of f.point) = some st0 →
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      EdgeFrom R src m prior s f st0 (R.reading src m prior s f) inputs
  | called (q : SPt) (before after : List (Act (R.setting src))) (info : CallInfo (R.setting src))
      (st : State (R.setting src)) (inputs args : SValuation → Prop) (a1 : ArrivalAt (R.setting src))
      (targs : List String) (own : List RowEvent) (r : Owned) :
      SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after →
      R.stateAt src (SPt.of f.point) = some st →
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      ActsTaken (R.setting src) st before (R.reading src m prior s f) a1 inputs args →
      CalledInPlace R src m s f info.callee targs a1.store own r → ValidAs m s f.readAct own (st.applyAll before) a1 →
      info.refs = [] →
      EdgeFrom R src m prior s f (callContinuation (R.setting src) (st.applyAll before) info)
        { a1 with history := R.history src (m.afterRow s a1.store own).trace }
        (FromCall (st.applyAll before) info a1 { a1 with history := R.history src (m.afterRow s a1.store own).trace }
          (.owned r) args)

/-- The arrival `a`, in the state `st`, is part of the way along an edge from
the point of frame `f`, `acts` being what the edge does next: the acts before
them are taken from where the edge's acts are (`EdgeFrom`). -/
def OnEdge (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  ∃ st0 a0 before after inputs,
    (SPt.of f.point, some st0, before ++ acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) ∧
      st = st0.applyAll before ∧ EdgeFrom R src m prior s f st0 a0 inputs ∧
      ActsTaken (R.setting src) st0 before a0 a inputs held

/-- Whether each reference of the state's roots that is valid after the trace
`t` is valid at the arrival. -/
def keepsValid {σ : StateSetting} (st : State σ) (act : ActId) (t : Array Event) (a : ArrivalAt σ) : Bool :=
  st.roots.all fun r => !Kernel.refValid t (.binding act r.1) || σ.refValid a.history (.binding act r.1)

/-- Each reference of the state's roots that is valid after the records `acc` of
the strand's row is valid at the arrival. -/
def ValidWith {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc : List RowEvent)
    (st : State σ) (a : ArrivalAt σ) : Prop :=
  keepsValid st act (m.emit s (acc.map RowEvent.toEvKind)).trace a = true

/-- Exact validity, as in `ValidAs`, for the references the state's roots were passed on entry
(`entryName`), where they are reference parameters. Such a binding is no root of
a state, and a function's end reads whether it is valid (`Reader.EndReads`),
also where the function has rebound the parameter [REF-1]. -/
def EntriesValidAs {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc : List RowEvent)
    (st : State σ) (a : ArrivalAt σ) : Prop :=
  ∀ r ∈ st.roots, σ.refValid a.history (.binding act (entryName r.1)) =
    Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act (entryName r.1))

/-- What a part of the row with the events `events`, begun after the records
`acc`, leaves of validity. Its acts lead from the arrival `a` in the state `st`
to `a1` in `st1`. The references valid with its events too are valid at `a1`,
as `InRow` asks of the next part. Where `a` had exactly the references valid
then, so has `a1`: with the first alone, a reference that the part ends could
stay valid, and the moment of the next arrival (`Moment`) would not follow. So
it is with the references passed on entry (`EntriesValidAs`), which the end of
the function reads. -/
def ValidOn {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc events : List RowEvent)
    (st : State σ) (a : ArrivalAt σ) (st1 : State σ) (a1 : ArrivalAt σ) : Prop :=
  ValidWith m s act (acc ++ events) st1 a1 ∧
    (ValidAs m s act acc st a → ValidAs m s act (acc ++ events) st1 a1) ∧
      (EntriesValidAs m s act acc st a → EntriesValidAs m s act (acc ++ events) st1 a1)

/-- The arrival has each root where the reading of the frame has it, but for the
states of objects that atomic statements open on the way: such a root, named for the
binding that refers to the object (`referentBinding`), is at the object's state. An
act that places a root is taken wherever the place is fresh (`FreshPlacement`), and
the row puts a binding at the activation's own. -/
def RootsPlaced (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (a : ArrivalAt (R.setting src)) : Prop :=
  ∀ r, a.place r = (R.reading src m prior s f).place r ∨
    referentBinding r ≠ none ∧ ∃ o, a.place r = some { root := .state o, path := [] }

/-- The strand's row, which made the records `acc` so far, stands at the
arrival `a` on an edge from the point of its frame (`OnEdge`): each reference
of the state's roots that is valid after those records is valid there [REF-2].
Without it the acts may be taken into an arrival under which no reference is
valid, where a walk's reads through one could not be taken. Where the row left
releases of owners the next state still has, which the last acts make, the
records before each of these acts have those before it too (`RowReleases`).

The other direction is not asked. Between the parts of a row it holds as well:
each leaves exactly the references valid that its records do (`ValidOn`), and
an operand is consumed where the edge's acts consume it. Inside one evaluation
the row may have ended a reference that the acts so far have not. Where the run
admits a valuation there, the roots are where the row has them (`RootsPlaced`). -/
def InRow (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acc : List RowEvent) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  OnEdge R src m prior s f acts st a held ∧ ValidWith m s f.readAct acc st a ∧
    ∀ v, held v → CoversUnder (R.setting src) st a v → RootsPlaced R src m prior s f a

/-! ## The complete values of two stores -/

mutual
/-- Whether a value has every part, no part of it consumed. A map's entry that
was consumed has a cell with no payload (`Sparse`), and a mark's copy has
entries that hold no value from the start. -/
def Owned.complete : Owned → Bool
  | .agg _ _ ps => Parts.complete ps
  | .keyed s => Sparse.complete s
  | _ => true

def Parts.complete : Parts → Bool
  | .nil => true
  | .vacant _ => false
  | .full v r => Owned.complete v && Parts.complete r

def Sparse.complete : Sparse → Bool
  | .nil numbers => decide (numbers ≠ .filled .hole)
  | .cell _ ps r => (ps.length != 0 && Parts.complete ps) && Sparse.complete r
end

/-- The same of what a place holds. A reference has no parts. -/
def Held.complete : Held → Bool
  | .owned v => v.complete
  | _ => true

/-- Whether what a place holds has no parts: a scalar, a handle or a
reference. A consumption below a place leaves none there. -/
def Held.isLeaf : Held → Bool
  | .owned (.agg ..) | .owned (.keyed _) => false
  | _ => true

/-- What the store `t` of an arrival has of the store `s` a row reads. The
other direction is not said: `s` may lack what a row has consumed and an act
has not (`DescribeProof/Complete.lean`).

- `kept`: each complete value `s` holds at a place, `t` holds there.
- `references`: each reference `t` holds at a root, `s` holds there. A row takes
  owned values alone, so it leaves the binding of a reference as it was.
- `leaves`: where both hold something at a place and `t` holds a value of no
  parts or a reference, they hold the same. A walk from the arrival goes on by
  the index or the reference it finds in `t`, and the row by what it finds in
  `s`: without this, `s` could hold a value with a part missing where `t` holds
  an index, and the two would go on to different places. -/
structure KeepsComplete (s t : Store) : Prop where
  kept : ∀ p h, s.get? p = some h → h.complete = true → t.get? p = some h
  references : ∀ r h, t.root? r = some h → h.targets.isNone = false → s.root? r = some h
  leaves : ∀ p h h', s.get? p = some h → t.get? p = some h' → h'.isLeaf = true → h = h'

end Kernel

namespace Kernel

namespace DescribeProof

section Tokens

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ} {fn : SourceFn}

/-- The acts and the rows of a statement read alike how a subscript selects of a
map. -/
theorem reading_key {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos}
    {written : Tree → Tree} (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) :
    rd.key = prm.key source := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          rfl
        · cases listed

end Tokens

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The acts of an expression that is an atom are the atom's. -/
theorem exprActs_atom {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name : String} {ak : List Tree} :
    exprActs prm sp source rd truth fuel name (atomExpr (.node "atom" ak)) =
      atomActs rd name fuel (.node "atom" ak) := by
  have kids : (atomExpr (.node "atom" ak)).kids = [.node "atom" ak] := rfl
  unfold exprActs
  rw [kids] <;> rfl

end DescribeProof

end Kernel
