module

public import Whitefoot.RowTransfers
public import Whitefoot.SiteLaunch

/-!
# A quotient recorded before a launch, used at a member's access [OP-17, DER-1, PAR-1]

A question at an access picks instances of the quotient families of the state
there. A family is recorded where its operation is taken, and every later state
of the code keeps the clause. So an instance picked at a point of the member
comes of a family that the member's own points recorded, or of one that was in
the state the member's code is entered from (`carried_from`).

An instance picked is true at the access: the valuation that covers the arrival
makes the family true, and the instance is the family at one index
(`instance_true`). Along a run that valuation is the one the members of the
launch share, and keeps its values (`instance_traced`).
-/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof QuotientProof

variable {src : Source} {c : SrcCode (siteStateSetting src)} {derive : SiteState src → Obligation → Bool}

/-! ## Where the family of an instance was recorded -/

/-- The points `H` are entered from the point `e` alone. -/
def EnteredFrom (c : SrcCode (siteStateSetting src)) (H : SPt → Prop) (e : SPt) : Prop :=
  ∀ q, H q → ∀ d ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).deps, H d ∨ d = e

/-- The transfer into `q` records this row: no state it is made from has it. -/
def RecordedAt (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool) (q : SPt)
    (fact : Fact) : Prop :=
  ∃ pre rest raw, c.order = pre ++ q :: rest ∧
    siteTransferRule derive (fun d => (SoloTable.prefixTable c derive pre).lookup d) (SymCode.into c q) = some raw ∧
    fact ∈ raw.facts ∧ ¬ EarlierRow c derive pre q fact

/-- The table made over the first points has the final state of each. -/
theorem prefix_final (once : c.order.Nodup) {pre rest : List SPt} (order : c.order = pre ++ rest) {d : SPt}
    (mem : d ∈ pre) : (SoloTable.prefixTable c derive pre).lookup d = siteAt c derive d := by
  have unique := once
  rw [order, List.nodup_append] at unique
  have whole : siteStatesOf c derive = rest.foldl (SoloTable.add c derive) (SoloTable.prefixTable c derive pre) := by
    change c.order.foldl (SoloTable.add c derive) [] = _
    simp only [order, List.foldl_append, SoloTable.prefixTable]
  change _ = (siteStatesOf c derive).lookup d
  rw [whole]
  exact (SoloTable.untouched c derive rest _ d fun h => unique.2.2 d mem d h rfl).symm

/-- **A row at a point of `H` was recorded at one, or was in the state `H` is
entered from**, with the same clause and a shorter condition. -/
theorem carried_from (once : c.order.Nodup) {H : SPt → Prop} {e : SPt} (entered : EnteredFrom c H e)
    {pre : List SPt} {p : SPt} {s : SiteState src} {f original : Fact} {extra : Cond}
    (path : QuotientProof.RowPath c derive pre p s f original extra) :
    H p → (∃ q, H q ∧ RecordedAt c derive q original) ∨
      ∃ before old more, siteAt c derive e = some before ∧ old ∈ before.facts ∧
        f = { old with cond := more ++ old.cond } := by
  induction path with
  | @first pre point rest raw g order made source mem fresh =>
    exact fun here => .inl ⟨point, here, pre, rest, raw, order, made, mem, fresh⟩
  | @link pre point d rest raw s old g original suffix extra order made mem dep found present same prior ih =>
    intro here
    rcases entered point here d dep with inner | outer
    · rcases ih inner with own | ⟨before, older, more, look, was, eq⟩
      · exact .inl own
      · exact .inr ⟨before, older, extra ++ more, look, was, by rw [same, eq, List.append_assoc]⟩
    · have early : d ∈ pre := Classical.byContradiction fun out => by
        have none_ : (SoloTable.prefixTable c derive pre).lookup d = none :=
          SoloTable.untouched c derive pre [] d out
        rw [none_] at found
        cases found
      rw [← outer]
      exact .inr ⟨s, old, extra, (prefix_final once order early).symm.trans found, present, same⟩
  | keep prior unchanged ih => exact ih

/-! ## Its truth at the access -/

/-- The frame of a covered arrival in the names of the state's values. -/
abbrev valueFrame (s : SiteState src) (a : ArrivalAt (siteStateSetting src)) (v : SValuation) :
    RelFrame (siteStateSetting src).toRelSetting :=
  frameOf _ s (evalAll _ v s) a.entry a.store a.history

/-- **An instance a question picks in a view of a covered state is true in the
state**, where its branch is taken and its operation succeeded. The view may
bind names of its own, such as those of the operands. -/
theorem instance_true {s view picked : SiteState src} {o : Obligation} {g : Fact}
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} (published : Published s.facts) (rows : RowsFrom s view)
    (problem : rowProblem view o = some picked) (mem : g ∈ picked.facts) (new : g ∉ view.facts)
    (cover : CoversUnder _ s a v) :
    ∃ f ∈ s.facts, ∃ clause x q j, rowFamily f = some (clause, x, q) ∧ j < 2 ^ 64 ∧
      g = quotientInstance f clause x j ∧
      (v.holds g.cond = true → g.Selected (valueFrame s a v) →
        Holds (siteStateSetting src).toRelSetting (valueFrame s a v) g.stated) := by
  rcases origin problem mem with old | ⟨f, hf, clause, x, q, j, found, lt, rfl⟩
  · exact absurd old new
  have inside : f ∈ s.facts := rows f hf (recognized found).1
  refine ⟨f, inside, clause, x, q, j, found, lt, rfl, fun active selected => ?_⟩
  obtain ⟨bounds, ok⟩ := published f inside clause x q found
  have family := (cover.2.2.2.2 f inside active).1 selected
  rw [(recognized found).2] at family
  exact instance_holds (f := f) bounds ok lt family

/-- One frame and valuation for every question at the point, including
questions in views that bind operands. The dependency path is structural.
Truth of a new instance still requires its condition and result route. -/
structure SelectionsAt (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (p : SPt) (s : SiteState src) (a : ArrivalAt (siteStateSetting src)) (v : SValuation) : Prop where
  published : Published s.facts
  holds : ∀ o picked, rowProblem s o = some picked →
    FactsHold (siteStateSetting src) picked v a.entry a.store a.history
  traced : ∀ view o picked g, RowsFrom s view → rowProblem view o = some picked →
    g ∈ picked.facts → g ∉ view.facts →
    ∃ f ∈ s.facts, ∃ clause x q j, rowFamily f = some (clause, x, q) ∧ j < 2 ^ 64 ∧
      g = quotientInstance f clause x j ∧
      (v.holds g.cond = true → g.Selected (valueFrame s a v) →
        Holds (siteStateSetting src).toRelSetting (valueFrame s a v) g.stated) ∧
      ∃ original extra, FirstRow c derive original ∧
        QuotientProof.RowPath c derive c.order p s f original extra ∧
        rowFamily original = some (clause, x, q) ∧
        f = { original with cond := extra ++ original.cond } ∧
        g.cond = extra ++ original.cond ∧ g.route = original.route

theorem selections_at {p : SPt} {s : SiteState src} {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    (look : siteAt c derive p = some s) (published : Published s.facts) (cover : CoversUnder _ s a v) :
    SelectionsAt c derive p s a v := by
  refine ⟨published, fun _ _ picked => selected_hold picked published cover.2.2.2.2, ?_⟩
  intro view o picked g rows problem mem new
  obtain ⟨f, inside, clause, x, q, j, family, lt, eq, holds⟩ := instance_true published rows problem mem new cover
  refine ⟨f, inside, clause, x, q, j, family, lt, eq, holds, ?_⟩
  obtain ⟨original, extra, path, first, same⟩ := table_path c derive look inside (recognized family).1
  subst g
  subst f
  exact ⟨original, extra, first, path, family, rfl, rfl, rfl⟩

#print axioms selections_at

/-- **Each instance picked at an arrival of a member is true there, and its
family is traced**: to a point of the member, or to the state the member's code
is entered from. The valuation is one for all of them, and gives what the member
was launched with the contents it had. -/
theorem instance_traced (rules : SiteRules src) (once : c.order.Nodup)
    (checks : RunChecks c derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {m : Entered src} (look : siteAt c derive m.point = some m.state)
    (enters : SitePoint row alive m.state m.at_ m.prior m.value) {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom c derive row alive id (some m) p a prior loops) {H : SPt → Prop} {e : SPt}
    (entered : EnteredFrom c H e) (here : H p)
    {s : SiteState src} (stated : siteAt c derive p = some s) (published : Published s.facts) :
    ∃ v, CoversUnder _ s a v ∧ KeepsInputs m.state m.value v ∧
      ∀ view o picked g, RowsFrom s view → rowProblem view o = some picked → g ∈ picked.facts → g ∉ view.facts →
        ∃ f ∈ s.facts, ∃ clause x q j, rowFamily f = some (clause, x, q) ∧ j < 2 ^ 64 ∧
          g = quotientInstance f clause x j ∧
          (v.holds g.cond = true → g.Selected (valueFrame s a v) →
            Holds (siteStateSetting src).toRelSetting (valueFrame s a v) g.stated) ∧
          ((∃ point original, H point ∧ RecordedAt c derive point original ∧
              rowFamily original = some (clause, x, q)) ∨
            ∃ before old more, siteAt c derive e = some before ∧ old ∈ before.facts ∧
              rowFamily old = some (clause, x, q) ∧ f = { old with cond := more ++ old.cond }) := by
  obtain ⟨v, point, _, keeps⟩ := member_covered rules once checks look enters run stated
  refine ⟨v, point.measured.covered, keeps, fun view o picked g rows problem mem new => ?_⟩
  obtain ⟨f, inside, clause, x, q, j, family, lt, eq, holds, original, extra, _, path, same, _⟩ :=
    (selections_at stated published point.measured.covered).traced view o picked g rows problem mem new
  refine ⟨f, inside, clause, x, q, j, family, lt, eq, holds, ?_⟩
  rcases carried_from once entered path here with ⟨q', own, recorded⟩ | ⟨before, old, more, at_, was, rfl⟩
  · exact .inl ⟨q', original, own, recorded, same⟩
  · exact .inr ⟨before, old, more, at_, was, family, rfl⟩

/-! ## A member with no operation -/

/-- An act that is no operation. -/
def calm : Act (siteStateSetting src) → Bool
  | .row .. => false
  | _ => true

/-- The transfer is over edges with no operation, and is none of a call. -/
def calmInto : Into (siteStateSetting src) SPt → Bool
  | .step _ acts | .header _ acts _ | .invariant _ acts _ _ => acts.all calm
  | .join _ _ inputs => inputs.all fun x => x.2.all calm
  | _ => false

/-- Acts with no operation record no row. -/
theorem calm_rows {acts : List (Act (siteStateSetting src))} :
    ∀ {st : SiteState src}, acts.all calm = true → RowsFrom st (siteActs st acts) := by
  induction acts with
  | nil => exact fun {st} _ => .refl st
  | cons act acts ih =>
    intro st quiet
    rw [List.all_cons, Bool.and_eq_true] at quiet
    have other : ∀ name r args ty, act ≠ .row name r args ty := by
      rintro name r args ty rfl
      cases quiet.1
    have same : siteAct st act = st.perform act := by
      cases act with
      | row name r args ty => exact absurd rfl (other name r args ty)
      | _ => rfl
    have first : RowsFrom st (siteAct st act) := by
      rw [same]
      exact RowsFrom.perform st act other
    exact first.trans (ih quiet.2)

/-- So no family is recorded over such a transfer. -/
theorem calm_unrecorded {q : SPt} (quiet : calmInto (SymCode.into c q) = true) {f : Fact} (row : f.source = .row) :
    ¬ RecordedAt c derive q f := by
  rintro ⟨pre, _, raw, _, made, mem, fresh⟩
  apply fresh
  unfold EarlierRow
  generalize (SymCode.into c q : Into (siteStateSetting src) SPt) = into at quiet made ⊢
  cases into with
  | entry sig => cases quiet
  | continuation p before info after => cases quiet
  | step p acts =>
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.mp
      (show ((SoloTable.prefixTable c derive pre).lookup p).map (fun s => siteActs s acts) = some raw from made)
    exact ⟨p, List.mem_cons_self, s, at_, f, calm_rows quiet f mem row, [], rfl⟩
  | header p acts info =>
    obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.mp
      (show (((SoloTable.prefixTable c derive pre).lookup p).map fun s => siteActs s acts).map
        (fun s => header _ derive s info) = some raw from made)
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨p, List.mem_cons_self, s, at_, f,
      calm_rows quiet f (RowsFrom.header derive _ info f mem row) row, [], rfl⟩
  | invariant p acts inv site =>
    obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.mp
      (show (((SoloTable.prefixTable c derive pre).lookup p).map fun s => siteActs s acts).map
        (fun s => State.localInvariant derive s inv site) = some raw from made)
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨p, List.mem_cons_self, s, at_, f,
      calm_rows quiet f (RowsFrom.localInvariant derive _ inv site f mem row) row, [], rfl⟩
  | join j fork inputs =>
    obtain ⟨base, atFork, rest⟩ := Option.bind_eq_some_iff.mp
      (show (((SoloTable.prefixTable c derive pre).lookup fork).bind fun base => (inputs.mapM fun x =>
        ((SoloTable.prefixTable c derive pre).lookup x.1).map fun s => siteActs s x.2).bind fun states =>
          some (join _ j base states)) = some raw from made)
    obtain ⟨states, built, is⟩ := Option.bind_eq_some_iff.mp rest
    cases is
    rcases joined_origin j base states mem row with ⟨_, old⟩ | ⟨i, t, _, atInput, g, present, copy⟩
    · exact ⟨fork, List.mem_cons_self, base, atFork, f, old, [], rfl⟩
    obtain ⟨⟨p, acts⟩, atEdge, applied⟩ := Kernel.mapM_get built atInput
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.mp
      (show ((SoloTable.prefixTable c derive pre).lookup p).map (fun s => siteActs s acts) = some t from applied)
    have inside := List.mem_of_getElem? atEdge
    have still := List.all_eq_true.mp quiet (p, acts) inside
    have source : g.source = .row := by
      rcases copy with rfl | rfl <;> exact row
    refine ⟨p, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, inside, rfl⟩), s, at_, g,
      calm_rows still g present source, ?_⟩
    rcases copy with same | guarded
    · exact ⟨[], same⟩
    · exact ⟨[{ join := j, input := i }], guarded⟩

/-- **In a member with no operation of its own, each instance picked comes of a
quotient recorded before the launch.** -/
theorem instance_before (once : c.order.Nodup) {H : SPt → Prop} {e : SPt} (entered : EnteredFrom c H e)
    (quiet : ∀ q, H q → calmInto (SymCode.into c q) = true) {p : SPt} (here : H p) {s : SiteState src}
    (look : siteAt c derive p = some s) {f : Fact} (mem : f ∈ s.facts) {clause : RangeClause} {x : String} {q : Term}
    (family : rowFamily f = some (clause, x, q)) :
    ∃ before old more, siteAt c derive e = some before ∧ old ∈ before.facts ∧
      rowFamily old = some (clause, x, q) ∧ f = { old with cond := more ++ old.cond } := by
  obtain ⟨original, extra, path, same⟩ := family_path c derive look (.refl s) mem family
  rcases carried_from once entered path here with ⟨q', own, recorded⟩ | ⟨before, old, more, at_, was, rfl⟩
  · exact absurd recorded (calm_unrecorded (quiet q' own) (recognized same).1)
  · exact ⟨before, old, more, at_, was, family, rfl⟩

#print axioms carried_from
#print axioms instance_true
#print axioms instance_traced
#print axioms instance_before

end Kernel.SiteSteps

namespace Kernel.SiteSteps
open StateProof QuotientProof

/-- A scalar division by a literal published without a condition or
payload route. Identify the entire clause, including the dividend. -/
def literalDivision (label dividend result : String) (d : Nat) : Fact :=
  ⟨label, [], .range (clause (.name dividend) (.lit 64 false d) (.name result)), .row, none⟩

def literalInstance (label dividend result : String) (d j : Nat) : Fact :=
  quotientInstance (literalDivision label dividend result d)
    (clause (.name dividend) (.lit 64 false d) (.name result)) idx j

variable {src : Source}

/-- Check a fixed index in the actual selection. The same family must
occur at launch, at the access and after binding the question's names. -/
def inheritedDivision (entry access view : SiteState src) (o : Obligation)
    (label dividend result : String) (d j : Nat) : Bool :=
  let old := literalDivision label dividend result d
  let given := literalInstance label dividend result d j
  decide (j < 2^64) && entry.facts.any (Fact.same old) && access.facts.any (Fact.same old) &&
    view.facts.any (Fact.same old) && !view.facts.any (Fact.same given) &&
    (rowProblem view o).any fun picked => picked.facts.any (Fact.same given)

theorem inheritedDivision_sound {entry access view : SiteState src} {o : Obligation}
    {label dividend result : String} {d j : Nat}
    (checked : inheritedDivision entry access view o label dividend result d j = true)
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} (cover : CoversUnder _ access a v) :
    let old := literalDivision label dividend result d
    let given := literalInstance label dividend result d j
    old ∈ entry.facts ∧ old ∈ access.facts ∧ old ∈ view.facts ∧
    (∃ picked, rowProblem view o = some picked ∧ given ∈ picked.facts) ∧
    Holds (siteStateSetting src).toRelSetting (valueFrame access a v) given.stated := by
  simp only [inheritedDivision, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨lt, first⟩, here⟩, bound⟩, _⟩, selected⟩ := checked
  have mem := JoinStages.mem_same_fact here
  refine ⟨JoinStages.mem_same_fact first, mem, JoinStages.mem_same_fact bound, ?_, ?_⟩
  · cases problem : rowProblem view o with
    | none => rw [problem] at selected; cases selected
    | some picked =>
      rw [problem] at selected
      exact ⟨picked, rfl, JoinStages.mem_same_fact selected⟩
  · have truth := (cover.2.2.2.2 _ mem rfl).1 trivial
    exact instance_holds (f := literalDivision label dividend result d)
      (c := clause (.name dividend) (.lit 64 false d) (.name result)) (x := idx)
      rfl (clause_positions trivial trivial trivial) lt truth

#print axioms inheritedDivision_sound
end Kernel.SiteSteps
