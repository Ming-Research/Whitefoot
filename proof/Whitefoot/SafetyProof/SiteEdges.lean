module

public import Whitefoot.StateProof.AddedFacts
public import Whitefoot.SafetyProof.MemberJudgments

/-!
# The steps of a site's edges are formed [STATE-1, OP-17]

The site judgment checks that the acts of an edge are formed along the ordinary
steps from the state of the edge's source (`SymCode.formedAt`, `unformedCalls`),
while the site's own walk adds the facts of each operation beside the ordinary
step (`siteActs`). `siteActs_formed` carries the check over: each act is formed
in the state the site's walk really leaves before it, and that state differs
from the ordinary one only in the facts of the operations.

It holds of every edge of the site's setting and takes three things of it. The
acts are formed along the ordinary steps: `edge_formed`, `after_formed` and
`start_formed` give this wherever the judgment checked the point the edge leads
to, or the call the acts evaluate. No operation on it is withheld, which
`rowKept` gives of an edge without a fault. And an operation's name begins with
a program point, and no branch, arm or counted binder names its fact as an
operation's (`Operated`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof

section Checked

variable {σ : StateSetting}

/-- An edge into a point whose transfer is formed has formed acts. -/
theorem into_formed {P : Type} {derives : State σ → Obligation → Bool} {lookup : P → Option (State σ)}
    {nexts : List (State σ)} {into : Into σ P} (formed : into.formedIn derives lookup nexts = true) {p : P}
    {acts : List (Act σ)} {st : State σ} (edge : (p, acts) ∈ into.edges) (at_ : lookup p = some st) :
    st.actsFormed acts = true := by
  cases into with
  | entry sig => cases edge
  | step q taken =>
    simp only [Into.edges, List.mem_singleton, Prod.mk.injEq] at edge
    obtain ⟨rfl, rfl⟩ := edge
    simpa only [Into.formedIn, at_, Option.map_some, Option.getD_some] using formed
  | join j f ins =>
    simp only [Into.formedIn, Bool.and_eq_true] at formed
    have one := List.all_eq_true.1 formed.1 _ edge
    simpa only [at_, Option.map_some, Option.getD_some] using one
  | header q taken h =>
    simp only [Into.edges, List.mem_singleton, Prod.mk.injEq] at edge
    obtain ⟨rfl, rfl⟩ := edge
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    exact formed.1.1.1
  | continuation q before info after =>
    simp only [Into.edges, List.mem_singleton, Prod.mk.injEq] at edge
    obtain ⟨rfl, rfl⟩ := edge
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    exact formed.1.1
  | invariant q taken inv site =>
    simp only [Into.edges, List.mem_singleton, Prod.mk.injEq] at edge
    obtain ⟨rfl, rfl⟩ := edge
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    exact formed.1.1

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool} {lookup : SPt → Option (State σ)}
  {p q : SPt} {st : State σ}

/-- The acts of an edge into a point the judgment found formed, a loop's next
input among them. -/
theorem edge_formed (here : SymCode.formedAt c derives lookup q = true) {acts : List (Act σ)}
    (edge : (p, acts) ∈ (SymCode.into c q : Into σ SPt).edges ++ SymCode.nextInputs c q)
    (at_ : lookup p = some st) : st.actsFormed acts = true := by
  unfold SymCode.formedAt at here
  dsimp only at here
  simp only [Bool.and_eq_true] at here
  rcases List.mem_append.1 edge with edge | edge
  · exact into_formed here.2 edge at_
  · have one := List.all_eq_true.1 here.1.1 _ edge
    simpa only [at_, Option.all_some] using one

/-- After a call the acts start from the state its writes and result leave. -/
theorem after_formed (here : SymCode.formedAt c derives lookup q = true) {before after : List (Act σ)}
    {info : CallInfo σ} (into : (SymCode.into c q : Into σ SPt) = .continuation p before info after)
    (at_ : lookup p = some st) :
    st.actsFormed before = true ∧ info.formedIn (st.applyAll before) = true ∧
      (callContinuation σ (st.applyAll before) info).actsFormed after = true := by
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into] at here
  simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at here
  exact ⟨here.2.1.1, here.2.1.2, here.2.2⟩

/-- A point the judgment does not name as unformed is formed. -/
theorem formed_of_checked {states : List (SPt × State σ)} (inside : q ∈ c.order)
    (checked : q ∉ unformedSteps c derives states) :
    SymCode.formedAt c derives (fun p => states.lookup p) q = true := by
  cases formed : SymCode.formedAt c derives (fun p => states.lookup p) q with
  | true => rfl
  | false =>
    refine absurd (List.mem_filter.2 ⟨inside, ?_⟩) checked
    rw [formed]
    rfl

/-- The acts that evaluate a call's arguments, a started call's among them. -/
theorem start_formed {states : List (SPt × State σ)} {before : List (Act σ)} {info : CallInfo σ}
    (listed : (p, before, info) ∈ c.continuations ++ c.starts)
    (checked : (p, info.callee) ∉ unformedCalls c states) (at_ : states.lookup p = some st) :
    st.actsFormed before = true := by
  cases formed : st.actsFormed before with
  | true => rfl
  | false =>
    refine absurd (List.mem_filterMap.2 ⟨_, listed, ?_⟩) checked
    simp only [at_, Option.any_some, formed, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

end Checked

variable {src : Source}

/-! ## The facts beside an operation -/

private def addResult (name : String) (x : (Stated × Option (String × String)) × Nat) (out : SiteState src) :
    Id (ForInStep (SiteState src)) :=
  let ((f, route), i) := x
  if !out.facts.any (fun g => g.plain && route.isNone && g.stated.same f) then
    pure (.yield (out.addFact s!"{name}:result{i}" [] f .row route))
  else pure (.yield out)

private def addApplication (name v : String) (x : (Cond × Term) × Nat) (out : SiteState src) :
    Id (ForInStep (SiteState src)) :=
  let ((cond, app), i) := x
  pure (.yield (out.addFact s!"{name}:application{i}" cond (.rel (rEq (.name v) app)) .row))

private theorem results_differ {s : SiteState src} {name : String} (point : Pointed name)
    (xs : List ((Stated × Option (String × String)) × Nat)) {t : SiteState src} (h : FactsDiffer s t) :
    FactsDiffer s (Id.run (forIn xs t (addResult name))) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨⟨f, route⟩, i⟩ := x
    rw [List.forIn_cons]
    simp only [addResult]
    split
    · exact ih (h.addRight ((point.append ":result").append (toString i)) (result_id name i) _ _ _ nofun _)
    · exact ih h

private theorem applications_differ {s : SiteState src} {name : String} (point : Pointed name) (v : String)
    (xs : List ((Cond × Term) × Nat)) (own : ∀ x ∈ xs, ∀ a ∈ x.1.1, ∃ g ∈ s.facts, a ∈ g.cond)
    {t : SiteState src} (h : FactsDiffer s t) : FactsDiffer s (Id.run (forIn xs t (addApplication name v))) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨⟨cond, app⟩, i⟩ := x
    rw [List.forIn_cons]
    exact ih (fun x mem => own x (List.mem_cons_of_mem _ mem))
      (h.addRight ((point.append ":application").append (toString i)) (application_id name i) _ _ _
        (own ((cond, app), i) List.mem_cons_self) _)

/-- A choice in the condition of an operand's form is one of a fact's condition. -/
private theorem operands_from {s : SiteState src} {x y : Term} {ops : List String} {c : Cond}
    (mem : (c, y) ∈ Kernel.rowOperands s x ops) : ∀ a ∈ c, ∃ g ∈ s.facts, a ∈ g.cond := by
  unfold Kernel.rowOperands at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
    exact nofun
  · obtain ⟨f, hf, eq⟩ := List.mem_filterMap.1 mem
    split at eq
    · split at eq
      · cases eq
        exact fun a here => ⟨f, hf, here⟩
      · cases eq
    · cases eq

private theorem applications_from {s : SiteState src} {r : String} {terms : List Term} {c : Cond} {app : Term}
    (mem : (c, app) ∈ resultApplications s r terms) : ∀ a ∈ c, ∃ g ∈ s.facts, a ∈ g.cond := by
  unfold resultApplications at mem
  split at mem
  · obtain eq := List.mem_singleton.1 mem
    cases eq
    exact nofun
  · obtain ⟨⟨c', d⟩, there, eq⟩ := List.mem_map.1 mem
    cases eq
    exact operands_from there
  · dsimp only at mem
    obtain ⟨⟨c', u⟩, left, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨⟨d, w⟩, right, eq⟩ := List.mem_filterMap.1 mem
    dsimp only at eq
    split at eq
    · cases eq
    · cases eq
      intro a here
      rcases List.mem_append.1 (List.mem_eraseDups.1 here) with here | here
      · exact operands_from left a here
      · exact operands_from right a here
  · cases mem

/-- The ordinary step of an operation keeps each fact. -/
private theorem row_keeps (s : SiteState src) (name r : String) (args : List String) (ty : (siteStateSetting src).Ty) :
    ∀ f ∈ s.facts, f ∈ (s.perform (.row name r args ty)).facts := by
  intro f mem
  change f ∈ (s.applyRow name r args ty).facts
  unfold State.applyRow
  dsimp only
  split
  · rw [alias_facts]
    exact mem
  · refine foldl_addFact_keeps (fun s x f mem => ?_) _ _ f ?_
    · obtain ⟨g, i⟩ := x
      exact addFact_keeps _ _ _ _ _ f mem
    · unfold State.addValue
      split
      · exact mem
      · unfold State.addTypeFacts
        refine foldl_addFact_keeps (fun s x f mem => ?_) _ _ f ?_
        · obtain ⟨g, i⟩ := x
          exact addFact_keeps _ _ _ _ _ f mem
        · rw [addNode_facts]
          exact mem

/-- A total row that gives no integer has no facts. -/
private def silent (op : Op) (rt : Ty) : Bool := !op.isChecked && !(rt matches .int ..)

/-- The state an operation leaves, with its four outcomes named. -/
private theorem siteAct_eq {st : SiteState src} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty} {occ : Occurrence} {row : ScalarRow} {rt : Ty}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt)) :
    siteAct st (.row name r args ty) =
      if silent occ.op rt = true then st.perform (.row name r args ty)
      else if (!occ.op.totalAt [] occ.targs &&
          !(siteRowFaults (siteStateParams src) rowDerives st r args).isEmpty) = true then
        st.perform (.own name (.owned rt))
      else if basisContradictory (siteStateSetting src) st = true then st.perform (.row name r args ty)
      else Id.run (forIn (resultApplications st r (args.map st.termOf)).zipIdx
        (Id.run (forIn ((row.stepFacts (allIntervals st args occ).op (allIntervals st args occ).ctx).flatMap
            (resultClauses (allIntervals st args occ) ((st.perform (.row name r args ty)).canon name)
              (args.map st.termOf) [] false)).zipIdx
          (st.perform (.row name r args ty)) (addResult name)))
        (addApplication name ((st.perform (.row name r args ty)).canon name))) := by
  simp only [siteAct, read, selected] <;> rfl

/-- An operation whose domain is shown leaves the ordinary state with its
facts. -/
theorem siteAct_row {st : SiteState src} {name r : String} {args : List String} {ty : (siteStateSetting src).Ty}
    (kept : siteRowFaults (siteStateParams src) rowDerives st r args = []) (point : Pointed name) :
    FactsDiffer (st.perform (.row name r args ty)) (siteAct st (.row name r args ty)) := by
  cases read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args with
  | none =>
    have same : siteAct st (.row name r args ty) = st.perform (.row name r args ty) := by
      simp only [siteAct, read] <;> rfl
    rw [same]
    exact .refl _
  | some occ =>
    cases selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys with
    | none =>
      have same : siteAct st (.row name r args ty) = st.perform (.row name r args ty) := by
        simp only [siteAct, read, selected] <;> rfl
      rw [same]
      exact .refl _
    | some found =>
      obtain ⟨row, rt⟩ := found
      rw [siteAct_eq read selected, kept]
      split
      · exact .refl _
      · split
        · next withheld => simp at withheld
        · split
          · exact .refl _
          · refine applications_differ point _ _ (fun x mem a here => ?_) (results_differ point _ (.refl _))
            obtain ⟨⟨c, app⟩, i⟩ := x
            obtain ⟨g, among, there⟩ := applications_from (List.fst_mem_of_mem_zipIdx mem) a here
            exact ⟨g, row_keeps _ _ _ _ _ g among, there⟩

theorem siteAct_differ {st : SiteState src} {act : Act (siteStateSetting src)}
    (kept : ∀ name r args ty, act = .row name r args ty →
      siteRowFaults (siteStateParams src) rowDerives st r args = [])
    (named : Operated act) :
    FactsDiffer (st.perform act) (siteAct st act) := by
  cases act with
  | row name r args ty => exact siteAct_row (kept _ _ _ _ rfl) named
  | _ => exact .refl _

/-! ## An edge -/

/-- An operation of an edge without a fault is not withheld. -/
theorem rowKept {prm : RowParams} {c : SrcCode (siteStateSetting src)} {st : SiteState src}
    {acts before after : List (Act (siteStateSetting src))} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty}
    (clean : siteFaults (siteStateParams src prm) (siteDerivationFor src c) (some st) acts = [])
    (at_ : acts = before ++ .row name r args ty :: after) :
    siteRowFaults (siteStateParams src) rowDerives (siteActs st before) r args = [] := by
  subst at_
  have h := SoloMember.rowFaultsAt clean
  unfold siteRowFaults judgeRowAct at h ⊢
  exact h

/-- **Each act of a site's edge is formed where the site takes it.** `s` is a
state the acts are formed from along the ordinary steps, and `t` the state the
site's walk starts the edge from. -/
theorem siteActs_formed {acts : List (Act (siteStateSetting src))} {s t : SiteState src}
    (start : FactsDiffer s t) (formed : s.actsFormed acts = true)
    (kept : ∀ before name r args ty after, acts = before ++ .row name r args ty :: after →
      siteRowFaults (siteStateParams src) rowDerives (siteActs t before) r args = [])
    (named : ∀ act ∈ acts, Operated act) :
    (∀ before act after, acts = before ++ act :: after →
      act.formedIn (siteActs t before) = true ∧ FactsDiffer (s.applyAll before) (siteActs t before)) ∧
      FactsDiffer (s.applyAll acts) (siteActs t acts) := by
  induction acts generalizing s t with
  | nil => exact ⟨fun before act after eq => (by cases before <;> cases eq), start⟩
  | cons act acts ih =>
    unfold State.actsFormed at formed
    rw [Bool.and_eq_true] at formed
    have step : FactsDiffer (s.perform act) (siteAct t act) := (start.perform act (named act List.mem_cons_self)).trans
      (siteAct_differ (fun name r args ty eq => kept [] name r args ty acts (by rw [eq]; rfl))
        (named act List.mem_cons_self))
    obtain ⟨each, last⟩ := ih step formed.2
      (fun before name r args ty after eq => kept (act :: before) name r args ty after (by rw [eq]; rfl))
      (fun a mem => named a (List.mem_cons_of_mem _ mem))
    refine ⟨fun before act' after eq => ?_, last⟩
    cases before with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨(start.formedIn act).trans formed.1, start⟩
    | cons b before =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact each before act' after tail

#print axioms siteActs_formed
#print axioms edge_formed
#print axioms after_formed
#print axioms start_formed

end Kernel.SiteEdges
