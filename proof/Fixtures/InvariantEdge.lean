import Fixtures.SecondCasePath
import Whitefoot.SiteStates

/-!
# A local invariant's edge has the evidence a recorded run keeps there

The program of `Fixtures/SecondCaseSource.lean` states no local invariant. This
one does, of a binding the statement before it sets. `invariantTo` takes the
edge into the invariant from a stand before it, checked at the one valuation the
path pins as the other edges are (`Fixtures/PathChecks.lean`), and `reached`
gives the path and the recorded run that end there.
-/

namespace PathInstances
open Kernel StateProof StateProof.Extend EntryReturnInstances StatementInstances

variable {σ : StateSetting}

/-- What a local invariant's relation reads, where each read is of a name that
holds a value. -/
def relationB (T : State σ) (ctx : PlaceCtx σ.toRelSetting) (r : Rel) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  (statedFailure σ.toRelSetting ctx .localInvariant (.rel r)).isNone &&
    (((Stated.rel r).names.all fun x => (T.names.lookup x).all fun y => (a.place y).any fun p =>
        (a.store.get? p).any ownedB) &&
      ((Stated.rel r).rootReads.all (fun t => (T.valueReads (Stated.rel r).names.eraseDups).any (Term.beq t)) &&
        (Stated.rel r).readUses.all fun u => u.selection.isNone &&
          (readHolds σ.toRelSetting (pointFrame σ T v a) (.name u.root) &&
            ((pointFrame σ T v a).lookup u.root).all fun e => ownedB e.held)))

theorem relationB_sound (constants : ∀ x, σ.constant x = none) {T : State σ} {ctx : PlaceCtx σ.toRelSetting} {r : Rel}
    {a : ArrivalAt σ} {v : SValuation} {prior : SValuation → Prop} {row : List RowEntry} {alive : String → Prop}
    (wf : T.WellFormed = true) (pinned : Pinned T a prior v) (ok : relationB T ctx r a v = true) :
    ReadsAvailable σ T a [.rel r] prior ∧ ReadsHeld σ T a (T.readsFor [.rel r]) ∧
      ∀ u, ClauseSelections T (Stated.rel r).names (Stated.rel r).readUses (SelectionTyped row alive T u) := by
  unfold relationB at ok
  simp only [Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨formed, names, roots, uses⟩ := ok
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro s mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨ctx, .localInvariant, formed⟩
  · intro u given cover
    rw [(pinned.alike wf given cover).sources]
    unfold ReadSources
    intro _ x mem
    have mem : x ∈ (Stated.rel r).readUses := by simpa using mem
    obtain ⟨plain, held, owned⟩ := uses x mem
    refine ⟨fun y _ _ known => ?_, ?_, fun _ is => ?_⟩
    · exact absurd known (by rw [show σ.toRelSetting.constant y = none from constants y]; simp)
    · unfold ReadUse.available
      rw [plain]
      dsimp only
      refine ⟨held, fun e found _ => ?_⟩
      rw [found] at owned
      exact ownedB_sound owned
    · rw [plain] at is
      cases is
  · intro u cover
    have reads : frameReads σ (pointFrame σ T u a) (T.valueReads (Stated.rel r).names.eraseDups) = true := by
      refine ClauseReads.names_held wf cover fun x mem y found => ?_
      have one := names x (List.mem_eraseDups.1 mem)
      rw [found, Option.all_some] at one
      obtain ⟨p, at_, one⟩ := any_some one
      obtain ⟨h, held, one⟩ := any_some one
      exact ⟨p, h, at_, held, fun _ _ _ _ _ => ownedB_sound one, fun h => by cases h⟩
    have each := List.all_eq_true.1 reads
    refine List.all_eq_true.2 fun t mem => ?_
    unfold State.readsFor at mem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
    rcases List.mem_append.1 mem with mem | mem
    · exact each t mem
    · obtain ⟨t', mem', eq⟩ := List.any_eq_true.1 (roots t mem)
      rw [rel_term_beq_eq _ _ eq]
      exact each t' mem'
  · intro _ u mem _ _ is
    rw [(uses u mem).1] at is
    cases is

section Edge
variable [DecidableEq σ.Ty]

/-- The arrival at a local invariant from the point before it. -/
def invariantTo {α : Type} (history : HistoryOf σ) (later : SValuation) (c : SrcCode σ)
    (derive : State σ → Obligation → Bool) (body : Body α) (id : ActId) (ctx : PlaceCtx σ.toRelSetting) (z : Stand σ)
    (q : SPt) : Option (ArrivalAt σ) :=
  match SymCode.into c q with
  | .invariant p acts inv _ =>
    if p = z.point then
      (stateAt c derive p).bind fun st => (stateAt c derive q).bind fun _ =>
        (actsFrom history later body id st acts z.arrival z.value).bind fun x =>
          if relationB (st.applyAll acts) ctx inv.rel x.1 x.2 then some x.1 else none
    else none
  | _ => none

theorem invariantTo_sound {α : Type} {history : HistoryOf σ} {later : SValuation} {c : SrcCode σ}
    {derive : State σ → Obligation → Bool} {body : Body α} {id : ActId} {base b : ArrivalAt σ} {z : Stand σ} {q : SPt}
    {ctx : PlaceCtx σ.toRelSetting} (constants : ∀ x, σ.constant x = none) (rules : CodeRules c derive)
    (at_ : Stands c derive body.row id base z) (ok : invariantTo history later c derive body id ctx z q = some b) :
    ∃ prior, StatePath c derive body.row id (fun _ => False) [] q b prior ∧
      SymRun σ c derive (Seen c derive) q b prior := by
  obtain ⟨inside, prior, st, r⟩ := at_
  unfold invariantTo at ok
  split at ok
  case h_2 => cases ok
  case h_1 p acts inv site into =>
    split at ok
    case isFalse => cases ok
    case isTrue here =>
      subst here
      obtain ⟨st', atP, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain rfl := Option.some.inj (r.state.symm.trans atP)
      obtain ⟨t, atQ, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨⟨b, d⟩, run, ok⟩ := Option.bind_eq_some_iff.1 ok
      split at ok
      case isFalse => cases ok
      case isTrue checked =>
        cases ok
        have wf := rules.wellFormed _ _ atP
        have formed := rules.intoFormed atQ
        rw [into] at formed
        simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
        obtain ⟨_, support, out, taken, pinned⟩ :=
          actsFrom_sound constants rules.laws wf formed.1.1 r.pinned r.separate run
        have wf' := (Identities.acts_ok rules.laws acts st wf formed.1.1).2
        obtain ⟨available, held, typed⟩ :=
          relationB_sound (row := body.row) (alive := fun _ => False) constants wf' pinned checked
        have path := StatePath.invariant inside [] z.point q z.arrival b prior out acts st t inv site r.path atP atQ
          taken support into formed.1.2 available held (fun u _ _ => typed u) fun _ no => absurd no List.not_mem_nil
        exact ⟨_, path, .invariant q z.point acts inv site st z.arrival b prior out into atP r.run taken formed.1.2
          available held (path_seen rules path)⟩

end Edge

end PathInstances

namespace InvariantEdge
open Kernel OwnFixture StateProof PathInstances EntryReturnInstances StatementInstances SecondCaseRuns
open SecondCaseRuns.LoweredWalk (historyAt entryOf)

/-- A program that states a local invariant of the binding before it. -/
def lines : List String := secondCaseLines.take 2 ++ [
  "fn main() -> status: ExitStatus pure {",
  "  let count = 4_u64;",
  "  invariant four: count == 4_u64;",
  "  return exit_status(code: 0_u8);",
  "}"]

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))

def source : Source := readSource (.node "program" (CTree.toTreeList items))

def rows : SourceCodeK := { source, params := secondCaseParams }

/-- Its symbolic code, in the second program's setting. -/
def code : SrcCode secondCaseStateSetting :=
  srcCode secondCaseParams
    { secondCaseStateParams source with localInvariant := localRead secondCaseParams source } source

theorem rules : CodeRules code secondCaseDerives := rulesOf {
  shapes := by decide +kernel
  nextShapes := by decide +kernel
  headers := by decide +kernel
  states := by decide +kernel
  sorted := by decide +kernel
  distinct := by decide +kernel
  fed := by decide +kernel
  steps := by decide +kernel }

/-- The point of the invariant, and the one before it. -/
def invariantPoint : Option (SPt × SPt) :=
  code.table.findSome? fun x => match x.2 with
    | .invariant p .. => some (x.1, p)
    | _ => none

def main : Body String := { nodes := [] }

/-- The machine that starts at the program's entry, and the next one. -/
def opening : Machine SourcePt := Machine.start rows
def following : Option (Machine SourcePt) := (nextMachines rows ({} : Env).unordered opening).head?

def entryBase : ArrivalAt secondCaseStateSetting :=
  entryArrival ([], 0) opening.store (ValidityDigest.ofTrace opening.trace)

def later : SValuation := placed ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩ entryBase

/-- The stand before the invariant: at the statement before it, or at the entry. -/
def before (p : SPt) : Option (Stand secondCaseStateSetting) :=
  (entryTo later code secondCaseDerives ([], 0) (entryOf "main") opening.store
    (ValidityDigest.ofTrace opening.trace)).bind fun z =>
      if p = z.point then some z else stepTo (historyAt opening) later code secondCaseDerives main ([], 0) z p

/-- The binding the invariant reads. -/
def context : PlaceCtx secondCaseStateSetting.toRelSetting := { live := [("count", MT.owned (.int 64 false))] }

/-- The arrival at the invariant, whose store is the one the next machine holds. -/
def arrival : Option (SPt × ArrivalAt secondCaseStateSetting) :=
  invariantPoint.bind fun x => following.bind fun m => (before x.2).bind fun z =>
    (invariantTo (historyAt m) later code secondCaseDerives main ([], 0) context z x.1).bind fun a =>
      if sameStore a.store m.store then some (x.1, a) else none

theorem arrives : arrival.isSome = true := by decide +kernel

/-- The path and the recorded run end at the invariant. -/
theorem reached : ∃ q p acts inv site a prior, SymCode.into code q = .invariant p acts inv site ∧
    StatePath code secondCaseDerives main.row ([], 0) (fun _ => False) [] q a prior ∧
    SymRun secondCaseStateSetting code secondCaseDerives (Seen code secondCaseDerives) q a prior := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.1 arrives
  unfold arrival at found
  obtain ⟨x, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨m, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨z, stands, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨b, edge, _⟩ := Option.bind_eq_some_iff.1 found
  have at_ : Stands code secondCaseDerives main.row ([], 0) entryBase z := by
    obtain ⟨y, entered, rest⟩ := Option.bind_eq_some_iff.1 stands
    have entry := entryTo_sound (body := main) (fun _ => rfl) rules entered
    split at rest
    · cases rest
      exact entry
    · exact stepTo_sound (fun _ => rfl) rules (countersOf (by decide +kernel)) entry rest
  obtain ⟨prior, path, run⟩ := invariantTo_sound (fun _ => rfl) rules at_ edge
  have into : ∃ p acts inv site, SymCode.into code x.1 = .invariant p acts inv site := by
    unfold invariantTo at edge
    split at edge
    · exact ⟨_, _, _, _, by assumption⟩
    · cases edge
  obtain ⟨p, acts, inv, site, into⟩ := into
  exact ⟨_, p, acts, inv, site, _, prior, into, path, run⟩

#print axioms reached

end InvariantEdge
