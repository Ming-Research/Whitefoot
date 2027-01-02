module

public import Whitefoot.DescribeProof.Expressions.ExchangeHeld
public import Whitefoot.DescribeProof.Expressions.ExchangeSite
public import Whitefoot.DescribeProof.Expressions.ExchangeUnbound
public import Whitefoot.DescribeProof.Expressions.ExchangeUnheld
public import Whitefoot.DescribeProof.Expressions.RunElements
public import Whitefoot.DescribeProof.Expressions.RunNames

/-!
# The slots of the run an operand is reached through [REF-4, OP-11]

The acts of an operand give a run in two ways. They read it out of a binding, and the
store holds only runs whose elements are slots of one place. Or they form it, from the
slots of a place or from elements of another run that the operand's own acts gave
(`operand_slots`). So the elements are slots of one place whether or not a binding holds
the run (`ExchangeSite.second_slots`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend PassedLive

section Acts

variable {σ : StateSetting}

/-- Every run that a store holds is of slots of one place. -/
def StoredSlots (s : Store) : Prop :=
  ∀ r run es ks, s.root? r = some (.range run es ks) → ExchangeSlots run.toPlace es

/-- Only a target of a run gives a run, and it is the one the valuation has. -/
theorem given_range {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {name : String} {run : RunBase} {es ks : List Place}
    (value : t.given σ v memo tyOf name = some (.range run es ks)) :
    t.capture.isRun = true ∧ v.own name = some (.range run es ks) := by
  unfold RefTarget.given at value
  split at value
  · next isRun =>
    refine ⟨isRun, ?_⟩
    split at value
    · next own =>
      split at value
      · exact own.trans value
      · cases value
    · cases value
  · split at value
    · split at value
      · split at value <;> cases value
      · cases value
    · split at value
      · try dsimp only at value
        split at value
        · cases value
        · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 value
          simp [EntriesWord.held] at eq
      · split at value
        · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 value
          cases eq
        · split at value
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 value
            cases eq
          · cases value

/-- A name that holds a run has a target of a run, and holds what the valuation has. -/
theorem node_range {S : State σ} {v : SValuation} (wf : S.WellFormed = true) {name : String} {ts : List RefTarget}
    {ty : σ.Ty} (node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ S.nodes) {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v S) name = some (.range run es ks)) :
    (∃ t ∈ ts, t.capture.isRun = true) ∧ v.own name = some (.range run es ks) := by
  have value := val_content wf node rfl content
  unfold nodeContent at value
  dsimp only at value
  split at value
  · next t found =>
    obtain ⟨isRun, own⟩ := given_range value
    exact ⟨⟨t, List.mem_of_find?_eq_some found, isRun⟩, own⟩
  · cases value

/-- The run a slice forms is the one its valuation has. -/
private theorem output_own {S : State σ} {act : Act σ} {v w : SValuation} (wf : (S.perform act).WellFormed = true)
    (output : ActOutput S act v w) {name : String} {ts : List RefTarget} {ty : σ.Ty}
    (node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ (S.perform act).nodes) {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ w (S.perform act)) name = some (.range run es ks)) :
    (∃ t ∈ ts, t.capture.isRun = true) ∧ v.own name = some (.range run es ks) :=
  node_range wf node ((output.2 name (isVal_iff.2 ⟨_, _, node?_of_mem (wf_parts wf).1 node, rfl⟩)).trans content)

/-- The elements of a slice are slots of a place, or elements of the run it was taken of. -/
private theorem slice_slots (laws : StateLaws σ) {S : State σ} (w : WF S) {name len ref lo hi : String}
    {mode : RangeMode} {ty : σ.Ty} {e : Term} (one : (Act.slice name len ref mode lo hi ty e : Act σ).formedIn S = true)
    {a c : ArrivalAt σ} {prior : SValuation → Prop} {z : SValuation}
    (from_ : FromAct S (.slice name len ref mode lo hi ty e) a c prior z)
    (parent : ∀ v, prior v → CoversUnder σ S a v → ∀ run es ks,
      contentIn (evalAll σ v S) (S.canon ref) = some (.range run es ks) → ExchangeSlots run.toPlace es)
    {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ z (S.perform (.slice name len ref mode lo hi ty e))) name =
      some (.range run es ks)) :
    ExchangeSlots run.toPlace es := by
  obtain ⟨_, new, _⟩ := form_names (name := name) one (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))))
  obtain ⟨v, batch, holds, covers, fresh, taken, output⟩ := from_
  obtain ⟨_, own⟩ := output_own (RootTypes.perform_wf laws w one).wellFormed output
    (ts := (S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))
    (ty := ty) (formed_reference_node new) content
  rcases exchange_slice laws taken own with ⟨base, _, original, found, rfl, sub⟩ | direct
  · rw [evalAll_supply v S batch fresh] at found
    exact (parent v holds covers base original ks found).subset sub
  · exact .formed direct

/-- So are those of a run formed below a root. -/
private theorem range_slots (laws : StateLaws σ) {S : State σ} (w : WF S) {name len root lo hi : String} {path : SPath}
    {mode : RangeMode} {parent : Option String} {ty : σ.Ty} {e : Term}
    (one : (Act.formRange name len root path ty (.interval mode lo hi parent) e : Act σ).formedIn S = true)
    {a c : ArrivalAt σ} {prior : SValuation → Prop} {z : SValuation}
    (from_ : FromAct S (.formRange name len root path ty (.interval mode lo hi parent) e) a c prior z)
    (above : ∀ ref, parent = some ref → ∀ v, prior v → CoversUnder σ S a v → ∀ run es ks,
      contentIn (evalAll σ v S) (S.canon ref) = some (.range run es ks) → ExchangeSlots run.toPlace es)
    {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ z (S.perform (.formRange name len root path ty (.interval mode lo hi parent) e)))
      name = some (.range run es ks)) : ExchangeSlots run.toPlace es := by
  obtain ⟨_, new, _⟩ := form_names (name := name) one (.inr (.inl ⟨_, _, _, _, _, _, rfl⟩))
  obtain ⟨v, batch, holds, covers, fresh, taken, output⟩ := from_
  obtain ⟨_, ver, _, _, _, _, _, _, hr, _⟩ := rangeAt_parts taken.2.2.1
  have node : (⟨name, .val (.ref [⟨[], root, ver, path.canonical S.canon,
      (Capture.interval mode lo hi parent).canonical S.canon, S.projectionOf root, none, false, false,
      (S.formal? root).isNone⟩]), ty⟩ :
        SNode σ) ∈ (S.perform (.formRange name len root path ty (.interval mode lo hi parent) e)).nodes := by
    show _ ∈ (S.formRange name len root path ty (.interval mode lo hi parent) (S.canonTerm e)).nodes
    unfold State.formRange
    rw [hr]
    exact formed_reference_node new
  obtain ⟨_, own⟩ := output_own (RootTypes.perform_wf laws w one).wellFormed output node content
  cases parent with
  | none =>
    obtain ⟨_, _, base, _, _, _, _, _, _, _, _, _, _, _, _, own', each⟩ := formRange_elements taken
    cases own.symm.trans own'
    exact ⟨σ.toRelSetting.slotsPath base, each⟩
  | some ref =>
    obtain ⟨base, _, original, keys, found, rfl, sub⟩ := exchange_interval laws taken own
    rw [evalAll_supply v S batch fresh] at found
    exact (above ref rfl v holds covers base original keys found).subset sub

/-- A part of what a reference is to holds no run, so a slice of it is of a place. -/
private theorem part_holds_no_run (laws : StateLaws σ) {S : State σ} (w : WF S) {name ref : String} {path : SPath}
    {ty : σ.Ty} (one : (Act.refPart name ref path ty : Act σ).formedIn S = true) {v : SValuation}
    {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v (S.perform (.refPart name ref path ty)))
      ((S.perform (.refPart name ref path ty)).canon name) = some (.range run es ks)) : False := by
  obtain ⟨_, new, _⟩ := form_names (name := name) one (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
  have node : (⟨name, .val (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))), ty⟩ : SNode σ) ∈
        (S.perform (.refPart name ref path ty)).nodes := by
    show _ ∈ (S.addValue name (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))) ty).nodes
    rw [addValue_nodes, addNode_nodes _ _ _ _ new]
    exact List.mem_cons_self
  have wf := (RootTypes.perform_wf laws w one).wellFormed
  rw [canon_of_has wf (has_of_mem node)] at content
  obtain ⟨⟨t, mem, isRun⟩, _⟩ := node_range wf node content
  obtain ⟨old, _, part⟩ := List.mem_filterMap.1 mem
  unfold State.partTarget at part
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 part
  cases cap : old.capture <;> simp [cap, Capture.isRun, Capture.mode?] at isRun

/-- A name that one of an operand's acts made has a value after them. -/
theorem made_has (laws : StateLaws σ) {n : String} : ∀ {acts : List (Act σ)} {S : State σ}, WF S →
    S.actsFormed acts = true → Formed.ArgumentActs acts → ActsMake acts n →
      FormsProof.Known (S.applyAll acts) n ∧ (S.applyAll acts).has ((S.applyAll acts).canon n) = true
  | [], _, _, _, _, made => by
    obtain ⟨_, mem, _⟩ := made
    cases mem
  | act :: rest, S, w, formed, args, ⟨one, mem, main⟩ => by
    obtain ⟨here, more⟩ := RootTypes.formed_cons formed
    have w1 := RootTypes.perform_wf laws w here
    have later : Formed.ArgumentActs rest := fun x inside => args x (List.mem_cons_of_mem _ inside)
    change FormsProof.Known ((S.perform act).applyAll rest) n ∧
      ((S.perform act).applyAll rest).has (((S.perform act).applyAll rest).canon n) = true
    rcases List.mem_cons.1 mem with same | mem
    · rw [same] at main
      obtain ⟨ty, typed⟩ := main_typed laws w.wellFormed main here
      have known := RootTypes.known_of_ty typed
      have has_ : (S.perform act).has ((S.perform act).canon n) = true := has_of_tyOf typed
      obtain ⟨_, _, nodes, canon⟩ := operands_keep laws w1 more later
      refine ⟨(keepsNames_acts laws rest w1.wellFormed more).known known, ?_⟩
      rw [canon n known]
      obtain ⟨m, inside, called⟩ := has_iff.1 has_
      rw [← called]
      exact has_of_mem (nodes m inside)
    · exact made_has laws w1 more later ⟨one, mem, main⟩

/-- The reference an operand is reached through is a value its own acts made. -/
theorem through_makes {rd : ActReads σ} {name : String} {fuel : Nat} {operand : Tree} {as : List (Act σ)} {l : PlaceAt}
    (made : placeActs rd name fuel operand = some (as, l)) {ref : String} (via : l.through = some ref) :
    ActsMake as ref := by
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
  obtain ⟨_, _, _, _, _, form⟩ := place_cases made
  rcases form with ⟨_, _, _, direct, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _, through, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, gives, _, rfl, _, through, _⟩
  · rw [via] at direct
    cases direct
  · obtain rfl := Option.some.inj (via.symm.trans through)
    exact ⟨_, List.mem_cons_self, rfl⟩
  · obtain rfl := Option.some.inj (via.symm.trans through)
    obtain ⟨_, last, rfl, main⟩ := run_last gives
    exact ActsMake.left ⟨last, List.mem_append_right _ List.mem_cons_self, main⟩

/-- The run a run is taken of is the one its base is reached through. -/
theorem source_parent {rd : ActReads σ} {run : RunBorrow} {q : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (source : runSource rd run q ty = some made) {ref : String} (parent : made.parent = some ref) :
    q.through = some ref := by
  unfold runSource at source
  obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
  dsimp only at source
  split at source
  · obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, through, source⟩ := Option.bind_eq_some_iff.1 source
    cases source
    cases parent
    exact through
  · split at source
    · cases source
      cases parent
    · split at source
      · cases source
        cases parent
      · obtain ⟨_, through, source⟩ := Option.bind_eq_some_iff.1 source
        cases source
        cases parent
        exact through

/-- Acts that consume only bindings are followed back to the state they start in, and leave
the names of the scope where they were. -/
theorem emptied_segment (laws : StateLaws σ) {names : List (String × String)} {act : ActId} {acts : List (Act σ)}
    {S : State σ} {a c : ArrivalAt σ} {prior out : SValuation → Prop} (w : WF S) (formed : S.actsFormed acts = true)
    (each : EmptiesAll names acts) (own : ∀ x r, List.lookup x names = some r → S.formal? r = none)
    (placed : NamesPlaced names act S a prior) (taken : ActsTaken σ S acts a c prior out) :
    (∀ z, out z → CoversUnder σ (S.applyAll acts) c z →
      ∃ v, prior v ∧ CoversUnder σ S a v ∧ FormsProof.Carried S (S.applyAll acts) v z) ∧
    NamesPlaced names act (S.applyAll acts) c out ∧
    ∀ x r, List.lookup x names = some r → (S.applyAll acts).formal? r = none := by
  have rootless : Formed.Rootless acts := fun x mem => (each x mem).1
  have back : ∀ z, out z → CoversUnder σ (S.applyAll acts) c z →
      ∃ v, prior v ∧ CoversUnder σ S a v ∧ FormsProof.Carried S (S.applyAll acts) v z := by
    intro z holds covers
    obtain ⟨v, hv, cv, after⟩ := after_taken laws taken each w.wellFormed formed (fun pre post eq x r scope => by
      have part := formed
      rw [eq] at part
      rw [BindingKeys.formal_after laws r w.wellFormed (RootTypes.formed_append part).1 fun x mem =>
        rootless x (by rw [eq]; exact List.mem_append_left _ mem)]
      exact own x r scope) placed z holds covers
    exact ⟨v, hv, cv, after.carried⟩
  refine ⟨back, fun z holds covers x r scope => ?_, fun x r scope =>
    (BindingKeys.formal_after laws r w.wellFormed formed rootless).trans (own x r scope)⟩
  obtain ⟨v, hv, cv, _⟩ := back z holds covers
  exact ((acts_back taken ⟨z, holds, covers⟩).2.2.2 r (FormsProof.unplaced rootless r)).trans (placed v hv cv x r scope)

/-- The run an operand is reached through is of slots of one place, where every run the
store holds is. -/
theorem operand_slots (laws : StateLaws σ) {act : ActId} {rd : ActReads σ} : ∀ (fuel : Nat) {name : String}
    {operand : Tree} {as : List (Act σ)} {l : PlaceAt} {S : State σ} {a c : ArrivalAt σ}
    {prior out : SValuation → Prop},
    placeActs rd name fuel operand = some (as, l) → WF S → S.actsFormed as = true →
    (∀ x r, List.lookup x rd.names = some r → S.formal? r = none) → NamesPlaced rd.names act S a prior →
    ActsTaken σ S as a c prior out → StoredSlots a.store → ∀ z, out z → CoversUnder σ (S.applyAll as) c z →
    ∀ ref, l.through = some ref → ∀ run es ks,
      contentIn (evalAll σ z (S.applyAll as)) ((S.applyAll as).canon ref) = some (.range run es ks) →
      ExchangeSlots run.toPlace es := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
  intro name operand as l S a c prior out made w formed own placed taken stored z holds covers ref via run es ks content
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
  have args := (Formed.argument_walks rd (fuel + 1)).place _ _ _ made
  have each := (operands_empty rd (fuel + 1)).place _ _ _ made
  obtain ⟨x, r, _, _, scope, form⟩ := place_cases made
  rcases form with ⟨_, _, _, direct, _⟩ | ⟨_, _, _, rest, _, _, _, rfl, _, through, _⟩ |
    ⟨_, _, _, borrow, front, made', tail, _, _, _, _, gives, _, rfl, _, through, _⟩
  · rw [via] at direct
    cases direct
  · obtain rfl : ref = name ++ " reference" := Option.some.inj (via.symm.trans through)
    obtain ⟨v, hv, cv, carry⟩ := (emptied_segment laws w formed each own placed taken).1 z holds covers
    obtain ⟨_, _, _, held⟩ := exchange_read_held laws w formed (fun x mem => args x (List.mem_cons_of_mem _ mem))
      (own x.text r scope) (placed v hv cv x.text r scope) cv carry content
    exact stored _ run es ks held
  obtain rfl : ref = name ++ " run" := Option.some.inj (via.symm.trans through)
  obtain ⟨b, mid, one, two⟩ := taken_split front taken
  obtain ⟨first, more⟩ := RootTypes.formed_append formed
  have has_ := (run_temporary laws w gives first).1
  have eachFront := (operands_empty rd fuel).run _ _ _ _ gives
  obtain ⟨_, placed1, own1⟩ := emptied_segment laws w first eachFront own placed one
  have w1 := RootTypes.applyAll_wf laws w first
  rw [State.applyAll_append] at covers content
  obtain ⟨v1, hv1, cv1, carry1⟩ := (emptied_segment laws w1 more
    (fun x mem => each x (List.mem_append_right _ mem)) own1 placed1 two).1 z holds covers
  rw [carry1.self has_, carry1.content has_] at content
  clear carry1 two more covers holds taken formed made each args placed1 own1 w1
  cases fuel with
  | zero => unfold runActs at gives; cases gives
  | succ fuel =>
  obtain ⟨bs, q, ls, lo, us, hi, ty, form, parts, split⟩ := run_cases gives
  have split : front = bs ++ ((ls ++ us) ++ form) := by rw [split]; simp only [List.append_assoc]
  subst split
  obtain ⟨c1, m1, t1, rest⟩ := taken_split bs one
  obtain ⟨c2, m2, t2, t3⟩ := taken_split (ls ++ us) rest
  obtain ⟨fb, frest⟩ := RootTypes.formed_append first
  obtain ⟨fm, flast⟩ := RootTypes.formed_append frest
  have w1 := RootTypes.applyAll_wf laws w fb
  have w2 := RootTypes.applyAll_wf laws w1 fm
  rw [State.applyAll_append, State.applyAll_append] at content
  obtain ⟨_, placed1, own1⟩ := emptied_segment laws w fb ((operands_empty rd fuel).place _ _ _ parts.base) own placed t1
  have back := (emptied_segment laws w1 fm
    (EmptiesAll.append ((operands_empty rd fuel).atom _ _ _ parts.lower)
      ((operands_empty rd fuel).atom _ _ _ parts.upper))
    own1 placed1 t2).1
  have parent : ∀ above, made'.parent = some above → ∀ v, m2 v →
      CoversUnder σ ((S.applyAll bs).applyAll (ls ++ us)) c2 v → ∀ run es ks,
        contentIn (evalAll σ v ((S.applyAll bs).applyAll (ls ++ us)))
          (((S.applyAll bs).applyAll (ls ++ us)).canon above) = some (.range run es ks) →
        ExchangeSlots run.toPlace es := by
    intro above isParent v hv cv run es ks content
    have through := source_parent parts.source isParent
    obtain ⟨u, hu, cu, carry⟩ := back v hv cv
    obtain ⟨known, there⟩ := made_has laws w fb ((Formed.argument_walks rd fuel).place _ _ _ parts.base)
      (through_makes parts.base through)
    rw [carry.names above known, carry.content there] at content
    exact ih fuel (by omega) parts.base w fb own placed t1 stored u hu cu above through run es ks content
  cases parts.forms with
  | known root path place =>
    exact range_slots laws w2 (RootTypes.formed_cons flast).1 (from_one t3 v1 hv1) parent content
  | part above place isParent empty =>
    exact slice_slots laws w2 (RootTypes.formed_cons flast).1 (from_one t3 v1 hv1) (parent above isParent) content
  | below above baseTy place isParent below typed =>
    obtain ⟨part, last⟩ := RootTypes.formed_cons flast
    obtain ⟨_, _, _, t4⟩ := taken_split [_] (ys := [_]) t3
    exact slice_slots laws (RootTypes.perform_wf laws w2 part) (RootTypes.formed_cons last).1 (from_one t4 v1 hv1)
      (fun _ _ _ _ _ _ held => (part_holds_no_run laws w2 part held).elim) content

end Acts

namespace ExchangeSite

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- Each run the store holds where the walk of the second operand begins is of slots of
one place: no act of that walk takes a run away, and the machine's own store at the
reads holds only such runs. -/
theorem stored_slots (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) : StoredSlots u.b.store := by
  obtain ⟨store, prefix_, kept, _⟩ := u.located.stands.stands
  obtain ⟨good, run⟩ := row_runs (h.runsAt free (newest_reached so.execution)) u.ready u.found
  obtain ⟨_, _, _, _, _, point, bodyAt, nodeAt, state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point bodyAt nodeAt state prefix_
  obtain ⟨_, _, _, _, ⟨I⟩, count, _⟩ := EventCut.exchange_boundary part
    (h.tries free).headers h.ownership.named h.ownership.states
    (fun a b more path => h.ownership.exchanges free _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow a b more _ _ path) u.plain rfl
  intro r base es ks got
  exact EventCut.exchange_root_slots I count kept ((u.words h).stays r _ got fun _ eq => by cases eq)

/-- The run the second operand is reached through, after the reads of both places. -/
theorem second_slots (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {out : SValuation → Prop}
    (reads : ActsTaken (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) [u.i, u.j]
      u.endWalk u.endWalk u.out out) {ref : String} (via : u.r.through = some ref) {z : SValuation} (holds : out z)
    (covers : CoversUnder (R.setting src) ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j) u.endWalk z)
    {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll (R.setting src) z ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j))
      ((((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j)).canon ref) = some (.range run es ks)) :
    ExchangeSlots run.toPlace es := by
  have edge := u.located.edge.on
  obtain ⟨wf, acts⟩ := edge.formed h.accepts h.reads h.laws
  have w0 := wellFormed_iff.1 wf
  have front := (RootTypes.formed_append acts).1
  have names := fun x r (scope : List.lookup x u.rd.names = some r) =>
    edge.named h.accepts h.reads h.laws u.lookup u.listed scope
  have placed : NamesPlaced u.rd.names u.f.readAct (u.st.applyAll u.as) u.b u.mid := fun v hv cv x r scope =>
    OwnWriteApart.value_place (u.located.edge.placed v hv cv) (names x r scope).2
  have own : ∀ x r, List.lookup x u.rd.names = some r → (u.st.applyAll u.as).formal? r = none :=
    fun x r scope => (names x r scope).1
  obtain ⟨_, placed1, own1⟩ := emptied_segment h.laws w0 front ((operands_empty u.rd u.fuel).place _ _ _ u.secondActs)
    own placed u.located.second
  obtain ⟨_, last⟩ := u.located.last.on.formed h.accepts h.reads h.laws
  obtain ⟨v, hv, cv, carry⟩ := (emptied_segment h.laws (RootTypes.applyAll_wf h.laws w0 front)
    (RootTypes.formed_append (xs := [u.i, u.j]) (ys := [u.c, u.d, .lit u.name .unit u.ty]) last).1
    (.cons (reading_empties _ _ _ u.ri) (.one (reading_empties _ _ _ u.rj))) own1 placed1 reads).1 z holds covers
  obtain ⟨known, there⟩ := made_has h.laws w0 front ((Formed.argument_walks u.rd u.fuel).place _ _ _ u.secondActs)
    (through_makes u.secondActs via)
  change contentIn (evalAll (R.setting src) z (((u.st.applyAll u.as).applyAll u.bs).applyAll [u.i, u.j]))
    ((((u.st.applyAll u.as).applyAll u.bs).applyAll [u.i, u.j]).canon ref) = _ at content
  rw [carry.names ref known, carry.content there] at content
  exact operand_slots h.laws u.fuel u.secondActs w0 front own placed u.located.second (u.stored_slots h free so)
    v hv cv ref via run es ks content

end ExchangeSite

end Kernel.DescribeProof
