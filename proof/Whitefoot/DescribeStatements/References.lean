module

public import Whitefoot.DescribeStatements.Formed
public import Whitefoot.DescribeStatements.Premises
public import Whitefoot.SourceRootTypes

@[expose] public section


namespace Kernel

variable {R : Reader}

section Live

variable {σ : StateSetting}

/-- What an act taken from the arrival `a` ends of references [REF-2]: the event
of the place it changes, or of the root that leaves. A binding's coming to exist
changes a place nothing referred to. -/
def Act.ends (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Option (InvEv Place Root)
  | .write root place w _ => (placeUnder σ st v root place).map w.event
  | .through ref place w _ =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] => (throughPlace σ st v a.store ref t place).map w.event
    | _ => none
  | .leave root => some (.scopeEnd (a.leaving root))
  | _ => none

/-- Whether an act gives a reference a name before a binding holds it. -/
def Act.givesReference : Act σ → Bool
  | .form .. | .formRange .. | .refPart .. | .slice .. | .entries .. | .atomic .. | .read .. => true
  | _ => false

/-- The acts are taken from the arrival `a` in the state `st` to `b`, and none
of them ends a reference that holds `h`. -/
inductive TakenSparing (h : Held) :
    State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ → (SValuation → Prop) → (SValuation → Prop) → Prop
  | nil (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : TakenSparing h st [] a a prior prior
  | cons (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' b : ArrivalAt σ) (prior mid out : SValuation → Prop) :
      (∀ v, prior v → CoversUnder σ st a v → ∀ ev, act.ends st v a = some ev → h.endedBy ev = false) →
      ActsTaken σ st [act] a a' prior mid → TakenSparing h (st.perform act) acts a' b mid out →
      TakenSparing h st (act :: acts) a b prior out

/-- The reference value `ref` is live after some acts of an edge, which lead from
the arrival `a0` in the state `st` to `a`, under a valuation they admit.

- `held`: a valid binding of the state holds it (`heldReferenceValid`, `State.holdersOf`).
- `made`: one of the acts gave it its name (`Act.givesReference`), and no act
  since ends it. An act that takes a part or a run of a reference takes it of one
  that is live there. That is asked here because `refPart` and `sliceAt` count an
  unheld reference whatever has happened since it was formed (`referenceValid`), and
  `rangeAt` reads its validity of the history alone, which no act constrains for it.

A reference that an act of the edge made and a later one ended is not live: a
block whose last statement puts a reference to its own binding into an outer one
makes it and ends it on one edge. -/
inductive LiveReference (st : State σ) (a0 : ArrivalAt σ) (inputs : SValuation → Prop) :
    List (Act σ) → ArrivalAt σ → (SValuation → Prop) → SValuation → String → Prop
  | held (acts : List (Act σ)) (a : ArrivalAt σ) (out : SValuation → Prop) (v : SValuation) (ref : String) :
      heldReferenceValid (st.applyAll acts) a v ref = true →
      (st.applyAll acts).holdersOf ref ≠ [] → LiveReference st a0 inputs acts a out v ref
  | made (before since : List (Act σ)) (act : Act σ) (b c a : ArrivalAt σ) (there after out : SValuation → Prop)
      (v : SValuation) (ref : String) (h : Held) :
      ActsTaken σ st before a0 b inputs there → ActsTaken σ (st.applyAll before) [act] b c there after →
      act.givesReference = true →
      (st.applyAll before).has ((st.applyAll (before ++ act :: since)).canon ref) = false →
      ((st.applyAll before).perform act).has ((st.applyAll (before ++ act :: since)).canon ref) = true →
      (∀ parent ∈ act.divides, ∀ u, there u → CoversUnder σ (st.applyAll before) b u →
        LiveReference st a0 inputs before b there u parent) →
      contentIn (evalAll σ v (st.applyAll (before ++ act :: since)))
        ((st.applyAll (before ++ act :: since)).canon ref) = some h →
      TakenSparing h ((st.applyAll before).perform act) since c a after out →
      LiveReference st a0 inputs (before ++ act :: since) a out v ref

/-- Whether the part `path` of the reference `ref` is no length of selected entries, and
no target of the reference may name one (`RefTarget.writable`) [MSR-1]. -/
def State.partOrdinary (st : State σ) (ref : String) (path : SPath) : Bool :=
  (st.targetsOf st.nodes.length ref).all fun t =>
    t.writable && !(t.capture.isRun && ((st.tyOf (st.canon ref)).bind σ.referent).any fun ty =>
      σ.entriesLength ty (path.canonical st.canon))

/-- Whether no act of a list refers to a length of selected entries. -/
def State.formsNoLength (st : State σ) : List (Act σ) → Bool
  | [] => true
  | act :: acts =>
    (match act with
      | .refPart _ ref path _ => st.partOrdinary ref path
      | _ => true) && (st.perform act).formsNoLength acts

end Live

/-- No act of the program's code refers to a length of selected entries. The draft lets a
program form such a reference, so this is false of some. The ordinary specialization of the induction
uses it because no steps of types lead to the number. -/
def Reader.NoLengthReferences (R : Reader) (src : SourceProgram) : Prop :=
  ∀ p S acts, (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src) → S.formsNoLength acts = true

/-- An act that reaches entries from a map, as distinct from a run already passed in. -/
def Act.selectsEntries {σ : StateSetting} : Act σ → Bool
  | .entries .. => true
  | _ => false

/-- The held-reference induction uses steps of the map's type to reach each
entry. Until the induction handles the selection act (#2257), it covers
transfers without this formation. This is independent of borrowing a length. -/
def Reader.NoEntrySelections (R : Reader) (src : SourceProgram) : Prop :=
  ∀ p S acts, (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ act ∈ acts, act.selectsEntries = false

/-- What a reference holds refers to values of the type `ty` in the store: the
part of `ReadUse.available` that says nothing of a path below it. -/
def ReferentThere (σ : StateSetting) (s : Store) (ty : σ.Ty) (h : Held) : Prop :=
  ∃ w, captureContents s h = some w ∧
    match h with
    | .ref _ _ => typedHeld σ (.owned w) ty = true
    | .range b es _ => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧ ElementsHeld σ s ty es
    | _ => False

/-- The places an activation begins with are ones that steps of types lead to: with a
type for each root of the store, each parameter's binding has a root to itself, of the
parameter's type, and what is passed for a reference parameter `x` refers to places
that steps lead to from the types of their roots (`PlaceLed`). A write below such a
place is then of no word of a layout. A parameter the row does not write through may
refer to a descriptor word, at a word's type [TYPE-2]. Each element of a run passed lies in a slot
below the place the run is taken of, and so is not that whole place [REF-4]. -/
def ArgumentsLed (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  (∃ T : Root → Option σ.Ty,
    (∀ x ty isRef p, (x, ty, isRef) ∈ sig.params → a.place x = some p → p.path = [] ∧ T p.root = some ty) ∧
    ∀ x tx p h ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some h →
      σ.referent tx = some ty → ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
        (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1 ∧ WordType σ u.2) ∧
  ∀ x tx p b es ks ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some (.range b es ks) →
    σ.referent tx = some ty → ∀ e ∈ es, b.covers e = true ∧ (slotUnder σ ty (e.path.drop b.path.length)).isSome = true

/-- What the acts of an activation leave open of the ways to what its
references select, since the machine did it in another activation.

- `enters`: the references an activation begins with (`ArgumentsLed`).
- `returns`: a call leaves each reference that a binding of the activation holds,
  and that was valid before it and is valid after it, its way: a target that resolved to the place it holds does so still
  (`targetAt`), and where it referred to values of its type it does so still
  (`ReferentThere`). An event that changes a word above such a place ends the
  reference: the rows that move a window's start or remove an element write
  the whole window or consume the slot, and those that keep the references into
  it lower no length below a slot that stays [OP-10]. An in-place update's
  target holds its old value at both arrivals: the acts read it and take
  nothing out, and the callee's row writes no prefix of the target [OP-12]. So a
  reference to a value the target is part of refers to a whole value before the
  call and after it, until the act that writes the result.
  Nor does the call change the tag of a value above a place the reference holds, or
  the number of its parts, for a write of a whole variant or of a whole window ends
  what refers into it. So steps lead still to the place, and to each place above it,
  and a slot of a storage above it is one still.
  The target and the values are said of a version whose places the state knows
  (`State.placesKnown`). Of another the state does not know on every
  path to the point which place it names, so nothing says by which types a target
  of it was reached. The tags and the numbers of parts come from the
  events alone, and are said of every version.
  It asks nothing of the acts after the call. A write through a reference among them
  takes the way the reference has there (`ActTaken`), which this gives.

Between a strand's own rows the state's reads say it: `Untouched` compares the
whole content of each root and of each formal's referent. -/
structure KeepsWays (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s act p sig a, SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a →
    R.BeginsAt src s act (m :: prior) p a → ArgumentsLed (R.setting src) sig a
  returns : ∀ s act p q (a a1 a2 : ArrivalAt (R.setting src)) inputs args,
    R.Traced src s act (m :: prior) p a inputs →
    R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st → ActsTaken (R.setting src) st before a a1 inputs args →
    ∀ params result view, (∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (st.applyAll before) info v params) →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ root ver h, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
      a1.store.get? (.binding act root) = some h → (R.setting src).refValid a1.history (.binding act root) = true →
      (R.setting src).refValid a2.history (.binding act root) = true →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h →
      ((st.applyAll before).placesKnown ver = true →
        ∀ t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ver,
        t.selected v (evalAll (R.setting src) v (st.applyAll before)) = true →
        ∀ ty, targetAt (R.setting src) (st.applyAll before) v a1.store t h ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t h ty = true) ∧
      ((st.applyAll before).placesKnown ver = true →
        ∀ t ty, (st.applyAll before).tyOf ver = some t → (R.setting src).referent t = some ty →
        ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h) ∧
      ∀ p ∈ heldPlaces h, ∀ d : Place, d.covers p = true → d ≠ p →
        (ownedAt a2.store d).map (fun w => (w.tag?, w.partCount)) = (ownedAt a1.store d).map (fun w => (w.tag?, w.partCount))

/-- What a call keeps of the ways, for a return whose acts after the call were taken. -/
theorem KeepsWays.returned_heads {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (keeps : KeepsWays R src env start m prior) :
  ∀ s act p q (a a1 a2 b : ArrivalAt (R.setting src)) inputs args out,
    R.Traced src s act (m :: prior) p a inputs →
    SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 q b out →
    R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ root ver h, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
      a1.store.get? (.binding act root) = some h → (R.setting src).refValid a1.history (.binding act root) = true →
      (R.setting src).refValid a2.history (.binding act root) = true →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h →
      ((st.applyAll before).placesKnown ver = true →
        ∀ t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ver,
        t.selected v (evalAll (R.setting src) v (st.applyAll before)) = true →
        ∀ ty, targetAt (R.setting src) (st.applyAll before) v a1.store t h ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t h ty = true) ∧
      ((st.applyAll before).placesKnown ver = true →
        ∀ t ty, (st.applyAll before).tyOf ver = some t → (R.setting src).referent t = some ty →
        ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h) ∧
      ∀ p ∈ heldPlaces h, ∀ d : Place, d.covers p = true → d ≠ p →
        (ownedAt a2.store d).map (fun w => (w.tag?, w.partCount)) = (ownedAt a1.store d).map (fun w => (w.tag?, w.partCount)) := by
  intro s act p q a a1 a2 b inputs args out traced back ended before info after st into at_
  cases back with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ params result view into' at' taken returned _ _ _ _ =>
    rw [into] at into'
    cases into'
    cases Option.some.inj (at_.symm.trans at')
    exact keeps.returns s act p q a a1 a2 inputs args traced ended _ _ _ _ into at_ taken params result view returned

/-- Values of one tag and one number of parts have one tag. -/
theorem tagAt_of_heads {s t : Store} {d : Place}
    (same : (ownedAt t d).map (fun w => (w.tag?, w.partCount)) = (ownedAt s d).map (fun w => (w.tag?, w.partCount))) :
    tagAt t d = tagAt s d := by
  unfold tagAt
  generalize ownedAt t d = x at same ⊢
  generalize ownedAt s d = y at same ⊢
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some => simp at same
  | some =>
    cases y with
    | none => simp at same
    | some => exact congrArg Prod.fst (Option.some.inj same)

/-- The same with the tags alone above the places the reference holds. The steps of
types read no more of the values there. -/
theorem KeepsWays.returned {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (keeps : KeepsWays R src env start m prior) :
  ∀ s act p q (a a1 a2 b : ArrivalAt (R.setting src)) inputs args out,
    R.Traced src s act (m :: prior) p a inputs →
    SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 q b out →
    R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ root ver h, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
      a1.store.get? (.binding act root) = some h → (R.setting src).refValid a1.history (.binding act root) = true →
      (R.setting src).refValid a2.history (.binding act root) = true →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h →
      ((st.applyAll before).placesKnown ver = true →
        ∀ t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ver,
        t.selected v (evalAll (R.setting src) v (st.applyAll before)) = true →
        ∀ ty, targetAt (R.setting src) (st.applyAll before) v a1.store t h ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t h ty = true) ∧
      ((st.applyAll before).placesKnown ver = true →
        ∀ t ty, (st.applyAll before).tyOf ver = some t → (R.setting src).referent t = some ty →
        ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h) ∧
      ∀ p ∈ heldPlaces h, ∀ d : Place, d.covers p = true → d ≠ p → tagAt a2.store d = tagAt a1.store d := by
  intro s act p q a a1 a2 b inputs args out traced back ended before info after st into at_ v hv covers root ver h mem place holds
    valid1 valid2 content
  obtain ⟨target, there, heads⟩ := keeps.returned_heads s act p q a a1 a2 b inputs args out traced back ended before info after
    st into at_ v hv covers root ver h mem place holds valid1 valid2 content
  exact ⟨target, there, fun z hz d over ne => tagAt_of_heads (heads z hz d over ne)⟩

/-- Each execution keeps the ways to what its valid references select. The proof
(`waysKept_of`, given the table comparisons and `Reader.NoEntrySelections`) is of the machine's own steps, from chapter 7's typing of the store,
and takes no statement of what a row's acts are: those rest on
`ReferencesSelect`, which takes this. -/
def WaysKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays

/-- Each element of the run a reference holds lies in a slot of the storage that
the path of a target the reference selects names below its root, where that
storage has elements. The root says how it is reached (`State.projectionOf`),
including a run taken of another one. -/
def RunInSlots (σ : StateSetting) (st : State σ) (v : SValuation) (ref : String) (h : Held) : Prop :=
  ∀ b es ks, h = .range b es ks →
    ∀ t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)), ∀ q ∈ es,
      { t with projection := st.projectionOf t.root }.inSlot σ (contentIndex (evalAll σ v st)) (v.place t.root)
        ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) ((st.rootVer t.root).bind st.tyOf) q = true

/-- Each subscript on the path of the target that leads to what a reference
holds is a value of `u64` [OP-4]. The key of a map's entry is no such subscript:
a map has no elements (`StateSetting.element`), so no path through a key leads
to a place. -/
def SubscriptsCounted (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (ref : String) (h : Held)
    (ty : σ.Ty) : Prop :=
  ∀ t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)),
    targetAt σ st v s t h ty = true → ∀ x ∈ t.path.subscripts, ∃ z,
      contentIn (evalAll σ v st) x = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true

/-- Along a run of an activation, what `S` says of each live reference whose places
the state knows, at the store and with what the reference holds and its referent's
type: at a point, and after some of the acts of one of its edges. Every path has to give
the reference a known place (`placesKnown`): after a join that only one arm bound a
root before, the state has that arm's target alone, while the run may have come by the
other, and a copy of the root's reference has that target too. Each act and each clause
through a reference asks this of it already.

- The first clause is of a reference value (`LiveReference`).
- The second is of the version a root has there, which no binding holds as a
  value, so `referenceValid` never counts it: where the root's binding is
  valid.
- The third is of such a version that holds a run of slots: each element of the
  run lies in a slot of the storage the selected target's path names, where that
  storage has elements (`RefTarget.inSlot`). The selected target does not say it:
  `targetAt` asks only that each element lies below that place. A loop's header
  that saves the run takes it from here (`SummaryInputs`).
- The fourth is of the subscripts on that target's path: each is a value of
  `u64`. The state gives a subscript no type, and the selected target says only
  that it selects a slot. A header that saves the reference gives its own
  subscripts these values.
- The fifth is of each root of a reference type whose version's places are known, also one whose use
  has ended [REF-2]: it holds a value. A use of a reference copies it, so its
  binding keeps it until its scope ends. A header takes the reference of
  each root it summarizes from here, ended or not.

What the store has at that place is `TypesReferents`'. -/
def SelectsAs (S : ∀ σ : StateSetting, State σ → SValuation → Store → String → Held → σ.Ty → Prop) (R : Reader)
    (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    (∀ ref h t ty, contentIn (evalAll (R.setting src) v (st.applyAll pre)) ((st.applyAll pre).canon ref) = some h →
      (st.applyAll pre).tyOf ((st.applyAll pre).canon ref) = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ref = true →
      LiveReference st a inputs pre a1 out v ref →
      S (R.setting src) (st.applyAll pre) v a1.store ref h ty) ∧
    (∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true →
      S (R.setting src) (st.applyAll pre) v a1.store ver h ty) ∧
    (∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true →
      RunInSlots (R.setting src) (st.applyAll pre) v ver h) ∧
    (∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true →
      SubscriptsCounted (R.setting src) (st.applyAll pre) v a1.store ver h ty) ∧
    ∀ root ver t, (root, ver) ∈ (st.applyAll pre).roots → (st.applyAll pre).tyOf ver = some t →
      ((R.setting src).referent t).isSome = true → (st.applyAll pre).placesKnown ver = true →
      ∃ h, contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h

/-- Along a run of an activation, each live reference whose places the state knows
(`placesKnown`), whether or not the state reads its target (`SelectsAs`), has exactly
one selected target, and it resolves to the place the reference holds (`SelectedSource`). A read through the reference finds that target too
(`TargetKept`). What the store has at that place is `TypesReferents`'. -/
def SelectsReferences : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop :=
  SelectsAs fun σ st v s ref h ty => SelectedSource σ st v s ref h ty ∧ TargetKept σ st v ref

/-- The part of `SelectsReferences` that says where the target is. -/
def SelectsSources : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop :=
  SelectsAs fun σ st v s ref h ty => SelectedSource σ st v s ref h ty

/-- The part of `SelectsReferences` that says that a read finds the target, of every
reference: along a run of an activation, at a point and after some of the acts of one of
its edges, the state's joins record each input that the one selected target of a
reference names (`TargetKept`). It asks neither that the reference is live nor where it
refers to, since the run took each of those inputs and a record never loses one. -/
def KeepsTargets (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    ∀ ref, TargetKept (R.setting src) (st.applyAll pre) v ref

/-- It is of the records of the joins and of the inputs a run takes, and takes nothing
of what a reference holds. Proved in `DescribeProof/ReferencesSelect/InputsKept.lean`
(#2196). -/
def SelectedTargetsKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsTargets

/-- `DescribeProof/HeldReferences/Proved.lean` proves it of a program with
`Reader.NoEntrySelections` and table preservation during calls, from what an act leaves of the history (`historyAfter`) and `DescribePremises.validity`. What other activations leave
of the ways to the targets is `KeepsWays`, which `WaysKept` gives. -/
def ReferencesSelectSources : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → EveryDescribed SelectsSources

/-- What the pieces take of a reference. `referencesSelect_of_halves`
(`DescribeProof/ReferencesSelect/Halves.lean`) proves it from `SelectedTargetsKept` and
`ReferencesSelectSources`. A clause added to `SelectsAs` is a clause of both this
statement and the second. -/
def ReferencesSelect : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → EveryDescribed SelectsReferences

/-- At each arrival the second clause of `SelectsReferences` speaks of, the
store has values of the referent's type where a root's valid reference refers
to (`ReferentThere`). The selected target does not say it: a place a loop's
header saved for a reference is known only to lie below the target
(`targetAt`). It is also of a reference whose paths are not all of one kind,
whose target the state does not read. -/
def TypesReferents (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    ∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true → ReferentThere (R.setting src) a1.store ty h

/-- `DescribeProof/HeldReferences/Proved.lean` proves it of a program with
`Reader.NoEntrySelections` and table preservation during calls, by the run that gives `ReferencesSelect`. That run finds the type of an argument in the entry's own capture, so
the proof uses neither `SourceRootsTyped` nor `ReferencesSelect`, which its users have. -/
def ReferentsTyped : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    EveryDescribed TypesReferents

end Kernel
