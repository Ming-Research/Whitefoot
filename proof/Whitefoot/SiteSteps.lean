module

public import Whitefoot.DescribeProof.MeasureTransfers
public import Whitefoot.QuotientPublication

/-! # The steps of a source site keep an arrival covered [STATE-1, OP-17]

A site's act is an ordinary act, and at an operation the facts of its row
beside it. The ordinary act moves the arrival. The facts change no value,
root or join, so the same valuation covers the arrival after them once each
is true there. A run of acts is the sequence of these steps, in which every
act is taken at the state the earlier ones really left. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof QuotientProof

variable {src : Source}

/-! ## The ordinary act of a step and the facts recorded beside it -/

/-- A total row that gives no integer has no facts. -/
def silent (op : Op) (rt : Ty) : Bool := !op.isChecked && !(rt matches .int ..)

/-- Whether the domain of a partial row has not been derived here. -/
def undecided (st : SiteState src) (r : String) (args : List String) (occ : Occurrence) : Bool :=
  !occ.op.totalAt [] occ.targs && !(siteRowFaults (siteStateParams src) rowDerives st r args).isEmpty

/-- The ordinary act a step performs. Where the domain is undecided the
result stays a value of its own, with nothing said of the operation. -/
def taken (st : SiteState src) (act : Act (siteStateSetting src)) : Act (siteStateSetting src) :=
  match act with
  | .row name r args ty =>
    match readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args with
    | some occ =>
      match occ.op.select? (Inventory.of []) [] occ.targs occ.tys with
      | some (_, rt) =>
        if (!silent occ.op rt && undecided st r args occ) = true then .own name (.owned rt)
        else .row name r args ty
      | none => .row name r args ty
    | none => .row name r args ty
  | act => act

/-- The clauses a row gives at its occurrence. -/
def rowClauses (st : SiteState src) (args : List String) (occ : Occurrence) (row : ScalarRow) (v : String) :
    List QuotientProof.ResultEntry :=
  (row.stepFacts (allIntervals st args occ).op (allIntervals st args occ).ctx).flatMap
    (resultClauses (allIntervals st args occ) v (args.map st.termOf) [] false)

/-- One fact of a row, of the value that `v` names after the ordinary act. -/
inductive Recorded (st : SiteState src) (name r : String) (args : List String) (occ : Occurrence)
    (row : ScalarRow) (v : String) : Fact → Prop where
  | result {i : Nat} {s : Stated} {route : Option (String × String)} :
      (s, route) ∈ rowClauses st args occ row v →
      Recorded st name r args occ row v ⟨s!"{name}:result{i}", [], s, .row, route⟩
  | application {i : Nat} {c : Cond} {app : Term} :
      (c, app) ∈ resultApplications st r (args.map st.termOf) →
      Recorded st name r args occ row v ⟨s!"{name}:application{i}", c, .rel (rEq (.name v) app), .row, none⟩

/-- A fact a step may record beyond the ordinary act. -/
inductive Records (st : SiteState src) : Act (siteStateSetting src) → Fact → Prop where
  | row {name r : String} {args : List String} {ty : (siteStateSetting src).Ty} {occ : Occurrence}
      {row : ScalarRow} {rt : Ty} {f : Fact} :
      readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) →
      silent occ.op rt = false → undecided st r args occ = false →
      basisContradictory (siteStateSetting src) st = false →
      Recorded st name r args occ row ((st.perform (.row name r args ty)).canon name) f →
      Records st (.row name r args ty) f

private theorem results_added {σ : StateSetting} {P : Fact → Prop} (name : String)
    (xs : List (QuotientProof.ResultEntry × Nat)) (st : State σ)
    (each : ∀ s route i, ((s, route), i) ∈ xs → P ⟨s!"{name}:result{i}", [], s, .row, route⟩) :
    AddsFacts P st (Id.run (forIn xs st (putResult name))) := by
  induction xs generalizing st with
  | nil => exact .refl _
  | cons x xs ih =>
    obtain ⟨⟨s, route⟩, i⟩ := x
    have tail (t : State σ) : AddsFacts P t (Id.run (forIn xs t (putResult name))) :=
      ih t fun s route i mem => each s route i (List.mem_cons_of_mem _ mem)
    rw [List.forIn_cons]
    simp only [putResult]
    split
    · exact (AddsFacts.addFact st _ [] s .row route (each s route i List.mem_cons_self)).trans (tail _)
    · exact tail st

private theorem applications_added {σ : StateSetting} {P : Fact → Prop} (name v : String)
    (xs : List ((Cond × Term) × Nat)) (st : State σ)
    (each : ∀ c app i, ((c, app), i) ∈ xs →
      P ⟨s!"{name}:application{i}", c, .rel (rEq (.name v) app), .row, none⟩) :
    AddsFacts P st (Id.run (forIn xs st (putApplication name v))) := by
  induction xs generalizing st with
  | nil => exact .refl _
  | cons x xs ih =>
    obtain ⟨⟨c, app⟩, i⟩ := x
    have tail (t : State σ) : AddsFacts P t (Id.run (forIn xs t (putApplication name v))) :=
      ih t fun c app i mem => each c app i (List.mem_cons_of_mem _ mem)
    rw [List.forIn_cons]
    exact (AddsFacts.addFact st _ c _ .row none (each c app i List.mem_cons_self)).trans (tail _)

/-- The state an operation leaves, with its four outcomes named. -/
private theorem at_row {st : SiteState src} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty} {occ : Occurrence} {row : ScalarRow} {rt : Ty}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt)) :
    let next := st.perform (.row name r args ty)
    siteAct st (.row name r args ty) =
      if silent occ.op rt = true then next
      else if undecided st r args occ = true then st.perform (.own name (.owned rt))
      else if basisContradictory (siteStateSetting src) st = true then next
      else Id.run (forIn (resultApplications st r (args.map st.termOf)).zipIdx
        (Id.run (forIn (rowClauses st args occ row (next.canon name)).zipIdx next (putResult name)))
        (putApplication name (next.canon name))) := by
  intro next
  simp only [siteAct, read, selected] <;> rfl

private theorem taken_row {st : SiteState src} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty} {occ : Occurrence} {row : ScalarRow} {rt : Ty}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt)) :
    taken st (.row name r args ty) =
      if (!silent occ.op rt && undecided st r args occ) = true then .own name (.owned rt)
      else .row name r args ty := by
  simp only [taken, read, selected]

/-- A step adds to its ordinary act's state facts alone, each a recorded one. -/
theorem siteAct_adds (st : SiteState src) (act : Act (siteStateSetting src)) :
    AddsFacts (Records st act) (st.perform (taken st act)) (siteAct st act) := by
  cases act with
  | row name r args ty =>
    cases read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args with
    | none =>
      have ordinary : taken st (.row name r args ty) = .row name r args ty := by simp only [taken, read]
      have same : siteAct st (.row name r args ty) = st.perform (.row name r args ty) := by
        simp only [siteAct, read] <;> rfl
      rw [ordinary, same]
      exact .refl _
    | some occ =>
      cases selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys with
      | none =>
        have ordinary : taken st (.row name r args ty) = .row name r args ty := by
          simp only [taken, read, selected]
        have same : siteAct st (.row name r args ty) = st.perform (.row name r args ty) := by
          simp only [siteAct, read, selected] <;> rfl
        rw [ordinary, same]
        exact .refl _
      | some found =>
        obtain ⟨row, rt⟩ := found
        rw [at_row read selected, taken_row read selected]
        cases quiet : silent occ.op rt with
        | true => exact .refl _
        | false =>
          cases open_ : undecided st r args occ with
          | true => exact .refl _
          | false =>
            cases empty : basisContradictory (siteStateSetting src) st with
            | true => exact .refl _
            | false =>
              let next := st.perform (.row name r args ty)
              have results := results_added (P := Records st (.row name r args ty)) name
                (rowClauses st args occ row (next.canon name)).zipIdx next fun s route i mem =>
                  .row read selected quiet open_ empty (.result (mem_of_mem_zipIdx mem))
              exact results.trans (applications_added name (next.canon name) _ _ fun c app i mem =>
                .row read selected quiet open_ empty (.application (mem_of_mem_zipIdx mem)))
  | _ => exact .refl _

/-! ## One step -/

/-- The state after a step has the nodes of its ordinary act. -/
theorem siteAct_nodes (st : SiteState src) (act : Act (siteStateSetting src)) :
    (siteAct st act).nodes = (st.perform (taken st act)).nodes := (siteAct_adds st act).nodes

theorem siteAct_wf {st : SiteState src} {act : Act (siteStateSetting src)}
    (wf : (st.perform (taken st act)).WellFormed = true)
    (formed : ∀ f, Records st act f → Extend.FactOk (st.perform (taken st act)) f) :
    (siteAct st act).WellFormed = true := by
  have adds := siteAct_adds st act
  have facts : Extend.Facts (st.perform (taken st act)) (siteAct st act) := by
    obtain ⟨fs, eq⟩ := adds.shape
    have keeps := adds.keeps
    rw [eq] at keeps ⊢
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keeps⟩
  have base := Extend.wellFormed_iff.mp wf
  refine Extend.wellFormed_iff.mpr (facts.wf base fun f mem => ?_)
  rcases adds.new f mem with old | ⟨_, made⟩
  · exact base.facts f old
  · exact formed f made

/-- The recorded facts read the values that the ordinary act left, so the
valuation of its output also covers the arrival after the whole step. -/
theorem siteAct_covered {st : SiteState src} {act : Act (siteStateSetting src)}
    {b : ArrivalAt (siteStateSetting src)} {w : SValuation}
    (cover : CoversUnder _ (st.perform (taken st act)) b w)
    (true_ : ∀ f, Records st act f → Growing.FactTrue (st.perform (taken st act)) b w f) :
    CoversUnder _ (siteAct st act) b w :=
  (siteAct_adds st act).covers cover fun f _ _ made => true_ f made

/-! ## A run of steps -/

/-- What the caller of these steps gives of a run. Each act is formed and
taken at the state the earlier steps left, under every valuation that comes
of them, and the facts recorded beside it are well formed and true at the
values the ordinary act left. -/
inductive StepsTaken : SiteState src → List (Act (siteStateSetting src)) →
    ArrivalAt (siteStateSetting src) → ArrivalAt (siteStateSetting src) →
    (SValuation → Prop) → (SValuation → Prop) → Prop
  | nil (s a) (prior : SValuation → Prop) : StepsTaken s [] a a prior prior
  | cons (s act acts a b c) (prior out : SValuation → Prop) :
      (taken s act).formedIn s = true →
      (∀ v, prior v → CoversUnder _ s a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ s.nodes, batch.lookup n.name = none) ∧ ActTaken _ s (v.supply batch) a b (taken s act)) →
      (∀ f, Records s act f → Extend.FactOk (s.perform (taken s act)) f) →
      (∀ w, FromAct s (taken s act) a b prior w → CoversUnder _ (s.perform (taken s act)) b w →
        ∀ f, Records s act f → Growing.FactTrue (s.perform (taken s act)) b w f) →
      StepsTaken (siteAct s act) acts b c (FromAct s (taken s act) a b prior) out →
      StepsTaken s (act :: acts) a c prior out

/-- The valuations of a run in order, each covering the state that a step
really left, its recorded facts among those of the state. -/
inductive Steps : SiteState src → List (Act (siteStateSetting src)) →
    ArrivalAt (siteStateSetting src) → ArrivalAt (siteStateSetting src) →
    SValuation → SValuation → Prop
  | nil (s a v) : Steps s [] a a v v
  | cons {s act acts a b c} {v u w : SValuation} {batch : List (String × Option Held)} :
      (∀ n ∈ s.nodes, batch.lookup n.name = none) →
      ActTaken _ s (v.supply batch) a b (taken s act) → ActOutput s (taken s act) (v.supply batch) u →
      (siteAct s act).WellFormed = true → CoversUnder _ (siteAct s act) b u →
      Steps (siteAct s act) acts b c u w → Steps s (act :: acts) a c v w

/-- Every step of the acts on an edge keeps the arrival covered. The stores
fold the constants after each act where they did before it. -/
theorem steps_covered (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {acts : List (Act (siteStateSetting src))} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} (run : StepsTaken st acts a b prior out) {v : SValuation}
    (wf : st.WellFormed = true) (input : prior v) (cover : CoversUnder _ st a v) (folds : StoresFold a) :
    ∃ w, out w ∧ KeepsInputs st v w ∧ (siteActs st acts).WellFormed = true ∧
      CoversUnder _ (siteActs st acts) b w ∧ StoresFold b ∧ Steps st acts a b v w := by
  induction run generalizing v with
  | nil s a prior => exact ⟨v, input, fun _ _ => rfl, wf, cover, folds, .nil _ _ _⟩
  | cons s act acts a b c prior out formed one ok holds rest ih =>
    obtain ⟨batch, fresh, act_⟩ := one v input cover
    obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed
      (coversUnder_supply batch fresh cover) act_
    obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
    have from_ : FromAct s (taken s act) a b prior u := ⟨v, batch, input, cover, fresh, act_, output⟩
    have next := siteAct_wf ordinary ok
    have covered := siteAct_covered raw (holds u from_ raw)
    obtain ⟨entry, constants⟩ := act_keepsConstants act_
    obtain ⟨w, done, kept, last, after, folded, steps⟩ :=
      ih next from_ covered (storesFold_kept folds entry constants)
    refine ⟨w, done, ?_, last, after, folded, .cons fresh act_ output next covered steps⟩
    have inside : ∀ n ∈ s.nodes, n ∈ (siteAct s act).nodes := by
      rw [siteAct_nodes]
      exact sub
    intro n hn
    have eq := output.1 n hn
    rw [evalAll_supply v s batch fresh] at eq
    exact eq.trans (Identities.keeps_down wf next inside kept n hn)

#print axioms siteAct_covered
#print axioms steps_covered

end Kernel.SiteSteps
