import Whitefoot.DescribeProof.Expressions.AfterTaken
import Whitefoot.DescribeProof.Expressions.PlaceReads

/-!
# What the step for places takes from other works (part L8, #2200)

Each structure here is one premise of `places_next`, of the shape its owner concludes.
`research/investigations/spec-redesign/S5-PREMISES/2200.md` names the owners. All speak of
the frame's edge and row alone, at one of two cuts:

- `FoundCut`: where the acts of a place have been taken;
- `GivenCut`: where the reference the place goes through has just been given, before the
  acts of the subscripts after it. One of those may take a binding, which ends what is
  known of a run no binding holds. `GivenCut.left` carries what was found over them.

No premise says that a walk goes on, that a place is found, or that the place found is the
one the acts name.
-/

namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

section Premises

variable (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
  (f : Frame SourcePt) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree)

/-- A cut on the frame's edge where the reference `ref`, that the acts reach the place `p`
through, has just been given; `after` is what is left of the place's acts, and `later` what
the edge does after them. -/
structure GivenCut (p : Tree) (at_ : PlaceAt) (ref : String) (after later : List (Act (R.setting src)))
    (st : State (R.setting src)) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  is : p.prod = "place"
  walked : WalkedOn fn q written p
  through : at_.through = some ref
  acts : ∃ name fuel pre act st0 b held, placeActs rd name fuel p = some ((pre ++ [act]) ++ after, at_) ∧
    mainName act = some ref ∧ OnEdge R src m prior s f ((pre ++ [act]) ++ (after ++ later)) st0 b held ∧
      NamesPlaced rd.names f.readAct st0 b held ∧ ActsTaken (R.setting src) st0 (pre ++ [act]) b c held out ∧
        st = st0.applyAll (pre ++ [act])

/-- A reference a place in use goes through may be used and refers to values of its type,
and where it is given it selects one target, whose input at a join is kept (#2161). -/
structure ReferencesLive : Prop where
  valid : ∀ {p at_ later st c out ref}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = some ref → at_.InUse st later → ∀ v, out v → CoversUnder (R.setting src) st c v →
      referenceValid st c v ref = true
  typed : ∀ {p at_ later st c out ref}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = some ref → at_.InUse st later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty → ReferentThere (R.setting src) c.store ty h
  selected : ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.InUse (st.applyAll after) later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty →
          SelectedSource (R.setting src) st v c.store ref h ty ∧ TargetKept (R.setting src) st v ref

/-- Below a parameter's referent, the way of its version and the way of its capture lead to
one place (#2191): for the acts to come at the referent, for the plain target of a reference
the place goes through, for the run or the saved reference another target is measured from,
and for a root the acts know the place to be below. -/
structure AddressesAlike : Prop where
  led : ∀ {recorded later st c out}, InRow R src m prior s f recorded later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ledAlike (R.setting src) st v c later = true
  through : ∀ {p at_ later st c out ref}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = some ref → at_.InUse st later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
        t.capture = .plain → (st.formal? t.root).isSome = true →
          leadsAlike (R.setting src) st v c t.root (t.path ++ at_.path) = true
  address : ∀ {p at_ later st c out ref}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = some ref → at_.InUse st later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty t p u,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty →
          (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
            t.capture ≠ .plain →
              selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
                  (at_.path.canonical st.canon) = some p → ownedAt c.store p = some u →
                (rangeAddress (R.setting src) st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
                  (t.capture.below ++ at_.path.canonical st.canon)).map Prod.fst = some p
  root : ∀ {p at_ later st c out ref}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = some ref → at_.InUse st later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty r p u,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty → at_.root = some r →
          selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
              (at_.path.canonical st.canon) = some p → ownedAt c.store p = some u →
            placeUnder (R.setting src) st v r at_.path = some p

/-- Each parameter's referent has what the parameter captured at entry (#2195). -/
def CapturesKept : Prop :=
  ∀ {recorded later st c out}, InRow R src m prior s f recorded later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ r k d, (r, k) ∈ st.roots → st.formal? r = some d →
      c.capture d = contentIn (evalAll (R.setting src) v st) d.capture

/-- Where a later act goes to a place by the parameter's referent it is below, the parameter
may be used and the referent's version has a value of its type (#2199). -/
def ParametersHeld : Prop :=
  ∀ {p at_ later st c out r}, FoundCut R src m prior s f fn rd q written p at_ later st c out → at_.root = some r →
    (st.formal? r).isSome = true → (∃ act ∈ later, act.place? = some ⟨.root r, at_.path⟩) →
      ∀ v, out v → CoversUnder (R.setting src) st c v → formalValid st c r = true ∧ VersionTyped st v r

/-- Where a later act goes to a place through a reference, a parameter's referent that the
reference's selected target lies below has a value of its type (#2263). -/
def TargetsTyped : Prop :=
  ∀ {p at_ later st c out ref}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = some ref → (∃ act ∈ later, act.place? = some ⟨.through ref, at_.path⟩) →
      ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ t,
        (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
          (st.formal? t.root).isSome = true → VersionTyped st v t.root

/-- Where a reference is given, what it refers to lies within the places its selected target
names, unless that names the one place itself (#2256). -/
def TargetsWithin : Prop :=
  ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.InUse (st.applyAll after) later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
        t.capture ≠ .plain → heldWithin (R.setting src) st v t (t.capture.source (st.canon ref)) = true

/-- No place goes through a reference to the number of the entries a map's key set selects,
which is read as a length alone (#2229). -/
def TargetsPlaces : Prop :=
  ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.InUse (st.applyAll after) later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
        t.entriesLength = false

end Premises

section Given

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The cut where the reference a found place goes through was given. -/
theorem FoundCut.given {p : Tree} {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out) {ref : String} (through : at_.through = some ref) :
    ∃ after st1 c1 mid, GivenCut R src m prior s f fn rd q written p at_ ref after later st1 c1 mid ∧
      st = st1.applyAll after ∧ ActsTaken (R.setting src) st1 after c1 c mid out := by
  obtain ⟨name, fuel, acts, st0, b, held, found, edge, placed, taken, rfl⟩ := cut.acts
  have parts : ∃ pre act after, acts = (pre ++ [act]) ++ after ∧ mainName act = some ref := by
    cases fuel with
    | zero =>
      unfold placeActs at found
      cases found
    | succ fuel =>
      obtain ⟨x, r, steps, _, _, ⟨_, _, _, none_, _⟩ | ⟨_, _, _, as, _, _, _, is, _, goes, _⟩ |
        ⟨_, _, _, run, as, made, bs, _, _, _, _, ran, _, is, _, goes, _⟩⟩ := place_cases found
      · rw [through] at none_
        cases none_
      · rw [through] at goes
        exact ⟨[], .read (name ++ " reference") r [], as, is, goes.symm⟩
      · rw [through] at goes
        obtain ⟨init, last, split_, main⟩ := run_last ran
        exact ⟨init, last, bs, by rw [is, split_], main.trans goes.symm⟩
  obtain ⟨pre, act, after, rfl, main⟩ := parts
  obtain ⟨c1, mid, first, second⟩ := taken_split (pre ++ [act]) taken
  exact ⟨after, st0.applyAll (pre ++ [act]), c1, mid, ⟨cut.is, cut.walked, through, name, fuel, pre, act, st0, b, held,
    found, main, by rw [← List.append_assoc]; exact edge, placed, first, rfl⟩, State.applyAll_append _ _ _, second⟩

/-- What the acts of the subscripts after a reference leave of the state and the store. -/
theorem GivenCut.left (given : OperandPremises env start received m prior s f K fn rd q written) {p : Tree}
    {at_ : PlaceAt} {ref : String} {after later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c c' : ArrivalAt (R.setting src)} {out out' : SValuation → Prop}
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref after later st c out)
    (taken : ActsTaken (R.setting src) st after c c' out out') :
    Known st ref ∧ ∀ w, out' w → CoversUnder (R.setting src) (st.applyAll after) c' w →
      ∃ v, out v ∧ CoversUnder (R.setting src) st c v ∧
        AfterTaken f.readAct st (st.applyAll after) c.store c'.store v w := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨name, fuel, pre, act, st0, b, held, found, main, edge, placed, first, rfl⟩ := cut.acts
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf1 : (st0.applyAll (pre ++ [act])).WellFormed = true := acts_wellFormed prem.laws wf formed.1
  have formed1 := formed.2
  rw [actsFormed_append, Bool.and_eq_true] at formed1
  have rootless : Formed.Rootless ((pre ++ [act]) ++ after) := (Formed.walks_rootless rd fuel).place _ _ _ found
  have each : EmptiesAll rd.names after := fun x mem =>
    (operands_empty rd fuel).place _ _ _ found x (List.mem_append_right _ mem)
  have rootless0 : Formed.Rootless (pre ++ [act]) := fun x mem => rootless x (List.mem_append_left _ mem)
  refine ⟨Makes.known prem.laws wf formed.1 ⟨act, List.mem_append_right _ (List.mem_singleton_self _), main⟩,
    after_taken prem.laws taken each wf1 formed1.1 (fun pre' post split_ x r scope => ?_)
      (placed.after first rootless0)⟩
  subst split_
  have formed2 := formed1.1
  rw [actsFormed_append, Bool.and_eq_true] at formed2
  rw [← State.applyAll_append, BindingKeys.formal_after prem.laws r wf
    (by rw [actsFormed_append, Bool.and_eq_true]; exact ⟨formed.1, formed2.1⟩)
    (fun x mem => rootless x ((List.mem_append.1 mem).elim (List.mem_append_left _)
      fun mem => List.mem_append_right _ (List.mem_append_left _ mem)))]
  exact (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1

end Given

end DescribeProof
end Kernel
