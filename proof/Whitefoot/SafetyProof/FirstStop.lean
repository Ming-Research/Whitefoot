module

public import Whitefoot.SafetyProof.FirstOperands
public import Whitefoot.SafetyProof.MemberAttempt
public import Whitefoot.SafetyProof.MemberCut

/-! # A member's first turn that stops at an operation

The stopped turn is moved back to the member's birth on its own history and
judged there by the member's own obligations. Nothing here takes that the
first row succeeds, `SoloRow`, `FirstInputs` or `CutOperands`. -/

@[expose] public section

namespace Kernel.MemberEntry

section
open DescribeProof

/-- A subscript or an interval the member's own transfer judges, with the
acts before it. A row of the operation table is an `OperationInput`. -/
structure ActInput (ctx : MemberCtx) where
  point : SPt
  mine : ctx.member.holds ctx.f.name point = true
  start : SiteState ctx.src
  pre : List (Act (siteStateSetting ctx.src))
  rest : List (Act (siteStateSetting ctx.src))
  post : List (Act (siteStateSetting ctx.src))
  act : Act (siteStateSetting ctx.src)
  edge : let c := soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])
         (point, some start, (pre ++ rest) ++ act :: post) ∈ siteEdges c (siteStatesOf c (siteDerivationFor ctx.src c))
  notRow : ∀ name r args ty, act ≠ .row name r args ty
  suffix : ∃ pos n, (pos, n) ∈ ctx.nodes ∧ n.prod = "psuffix"

/-- The interpretation at the cut, and the facts of just the views in which
this act's queries are asked. -/
def ActInput.LocalModel {ctx : MemberCtx} (d : ActInput ctx) (v : SValuation) : Prop :=
  let σ := siteStateSetting ctx.src
  let s : SiteState ctx.src := siteActs d.start d.pre
  StateLaws σ ∧ (∀ t, SoloMember.Asked s d.act t → SoloMember.Instances t) ∧
  s.WellFormed = true ∧ ∃ a, CoversUnder σ s a v ∧ StoresFold a

/-- The syntactic shortcut never grants a member that writes a suffix, so
its own derivation judged this act. -/
theorem ActInput.defined {ctx : MemberCtx} (d : ActInput ctx) {v : SValuation}
    (model : d.LocalModel v) (ok : ctx.proved = true) :
    ¬ UndefinedBefore (siteStateSetting ctx.src) (siteActs d.start d.pre) v d.pre d.rest d.act := by
  have owed : ctx.owesNothing = false := by
    obtain ⟨_, _, node, suffix⟩ := d.suffix
    exact Bool.eq_false_iff.mpr fun free => MemberCtx.noSuffix free node suffix
  simp only [MemberCtx.proved, owed, Bool.and_false, Bool.false_or, Bool.and_eq_true] at ok
  obtain ⟨laws, views, wf, a, cover, fold⟩ := model
  exact SoloMember.cutDefined laws (fun name r args ty eq => (d.notRow name r args ty eq).elim)
    ok.2 d.mine d.edge wf cover fold views

#print axioms ActInput.defined
end

open CallProof

section
variable {P C : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p j : Nat}
  {st : Strand P} {g : Frame P} {es : List (P × List (String × Held))} {cs : List Cell} {q : P}
  {y : StrandId} {k : MemberKey}

/-- The launch of a listed member is the only one of its site. -/
theorem launchUnlisted (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g es cs q y k) :
    (y, k) ∉ (ms j).members := by
  intro old
  obtain ⟨i, _, _, _, _, _, M⟩ :=
    member_launched (run.before (Nat.le_of_lt L.begins.lt)) old L.begins.taken
  have eq := (launched_together run (M.within (Nat.lt_trans M.begins.lt L.begins.lt)) L rfl rfl).1
  have lt := M.begins.lt
  omega

end

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {m b : Machine SourcePt}
  {p j : Nat} {y : StrandId} {k : MemberKey}

theorem launchEdge {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (past : PrefixInduction.Before (R.started src start received) env
      (fun v => ¬ Race v.trace ∧ Prior v) (ms p))
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) :
    Edge (R.started src start received) env (R.judges src) (R.views src) (ms p) (ms j) (ms (j+1)) st.id y k := by
  have reach := run.started (Nat.le_of_lt L.begins.lt)
  have step : stepBy (R.started src start received) env (ms j) st.id = some (ms (j+1)) := L.begins.begins.step
  have rest := run.reaches (i := j+1) (j := p) L.begins.lt (Nat.le_refl _)
  have fresh := launchUnlisted run L
  exact sourceEdge (permittedLaunches_started (received := received) base.choice) names past reach step rest fresh
    (entry ⟨ms j, st.id, reach, step, rest, fresh, L.begins.listed, L.begins.taken⟩)

/-- The stopped first turn as a cut of the installed row. The cut keeps the
run and the launch. Only its accesses must agree back to the birth. -/
theorem stoppedCut {w : Witness R} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {why : String}
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (layers : Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y)
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) (ms p) (ms j) (ms (j+1)) st.id y k)
    (values : BirthValues w src start received run L)
    (answer : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) (ms p) k.origin k.site).member k.index) = .proved)
    (zero : ((ms p).strand? y).map (·.steps) = some 0)
    (stop : stepStrand (R.started src start received) env (ms p) y = .stop (.stuck why))
    (owner : stuckOwner why = some .operations)
    (keep : ∀ child f, (ms (j+1)).strand? y = some child → child.frames = [f] → ∀ out events,
      RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
        (ms p).store (.outside why) out events →
      ∀ a ∈ RowEvent.accesses events, ∀ i, j+1 ≤ i → i < p →
        StorePut.Agrees (ms i).store (ms (i+1)).store a.place) :
    ∃ c : FirstCut w src start received env (ms p) (ms (j+1)) y k (.outside why), c.ms = ms ∧ c.p = p ∧ c.j = j := by
  obtain ⟨out, events, path, back⟩ := firstCut run L values zero stop owner
  obtain ⟨u, moved⟩ := back (keep _ _ values.child rfl out events path)
  let d := ((ms j).counts g.origin).started + k.index
  let e := es[k.index]'L.index
  exact ⟨{ ms := ms, p := p, j := j, run := run, last := rfl, post := rfl, st := st, g := g, es := es, cs := cs, q := q,
           launch := L, batch := batch, layers := layers, edge := edge, values := values, answer := answer,
           child := Launch.childStrand st.id g.origin cs st.reach d e, f := Launch.childFrame g.origin d e,
           lookup := values.child, frames := rfl, t := u, events := events, path := moved }, rfl, rfl, rfl⟩

/-- What the correspondence with the source has to say of a failed cut: a
row of the table at its evaluated operands, or a judged act of the selected
statement with its interpretation there. -/
def StopReading (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey)
    (val : CutValuation w src start received env m b y k) : Prop :=
  ∀ why, ∀ c : FirstCut w src start received env m b y k (.outside why), stuckOwner why = some .operations →
    ∀ s fn member, c.Judged s fn member →
      (∃ d : OperationInput (context (R.code src) s fn member), c.argumentsAt val d ∧
        (R.params src).operation (rowKeyParts d.r).1 (rowKeyParts d.r).2 d.ws = .error why) ∨
      ∃ d : ActInput (context (R.code src) s fn member),
        d.point.fn = c.f.point.fn ∧ d.point.pos = c.f.point.pos ∧ d.LocalModel (val _ c d.point) ∧
        UndefinedBefore (siteStateSetting (context (R.code src) s fn member).src)
          (siteActs d.start d.pre) (val _ c d.point) d.pre d.rest d.act

/-- The formation of a run as an act judged at once. -/
def RangeInput.toAct {ctx : MemberCtx} (d : RangeInput ctx) : ActInput ctx where
  point := d.point
  mine := d.mine
  start := d.start
  pre := d.before
  rest := []
  post := d.after
  act := d.act
  edge := by
    intro c
    rw [List.append_nil]
    exact d.edge
  notRow := by
    intro name r args ty eq
    have asks := d.asks
    rw [eq] at asks
    cases asks
  suffix := ⟨_, _, d.listed, d.suffix⟩

/-- Where a cut that stops at an operation stops, with no bound taken as
known: at a row of the table, at a run whose operands are evaluated, or at a
subscript, which forms no run. -/
def OutsideStop (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey)
    (val : CutValuation w src start received env m b y k) : Prop :=
  ∀ why, ∀ c : FirstCut w src start received env m b y k (.outside why), stuckOwner why = some .operations →
    ∀ s fn member, c.Judged s fn member →
      (∃ name targs ws, c.operationAt (context (R.code src) s fn member) name targs ws ∧
        (R.params src).operation name targs ws = .error why) ∨
      (∃ form node ws, (c.f.point.pos, node) ∈ (context (R.code src) s fn member).nodes ∧
        c.formsRange (context (R.code src) s fn member) form node ws ∧
        ∀ d : RangeInput (context (R.code src) s fn member), c.rangeAt val d form → d.node = node → d.ws = ws →
          d.toAct.LocalModel (val _ c d.point) ∧
          SiteUndefined (siteStateSetting (context (R.code src) s fn member).src) d.here (val _ c d.point) d.act) ∨
      ∃ d : ActInput (context (R.code src) s fn member),
        d.point.fn = c.f.point.fn ∧ d.point.pos = c.f.point.pos ∧ d.LocalModel (val _ c d.point) ∧
        UndefinedBefore (siteStateSetting (context (R.code src) s fn member).src)
          (siteActs d.start d.pre) (val _ c d.point) d.pre d.rest d.act

/-- `OutsideOperation` admits the first case only. A proof of it already
excludes the other two. -/
theorem outsideStop {w : Witness R} {val : CutValuation w src start received env m b y k}
    (outside : OutsideOperation w src start received env m b y k) :
    OutsideStop w src start received env m b y k val := by
  intro why c _ s fn member judged
  obtain ⟨name, targs, ws, here, failed, _⟩ := outside why c s fn member judged
  exact .inl ⟨name, targs, ws, here, failed⟩

theorem stopReading {w : Witness R} {val : CutValuation w src start received env m b y k}
    (operations : OperationReading w src start received env m b y k val)
    (ranges : RangeReading w src start received env m b y k val)
    (outside : OutsideStop w src start received env m b y k val) :
    StopReading w src start received env m b y k val := by
  intro why c owner s fn member judged
  rcases outside why c owner s fn member judged with
    ⟨name, targs, ws, here, failed⟩ | ⟨form, node, ws, listed, here, undefined⟩ | subscript
  · obtain ⟨d, args, key, values⟩ := operations _ c s fn member judged name targs ws here
    refine .inl ⟨d, args, ?_⟩
    rw [key, values]
    exact failed
  · obtain ⟨d, atRange, sameNode, sameValues⟩ := ranges _ c s fn member judged form node ws listed here
    obtain ⟨model, bad⟩ := undefined d atRange sameNode sameValues
    exact .inr ⟨d.toAct, atRange.2.1, atRange.2.2.1, model, Or.inl ⟨rfl, bad⟩⟩
  · exact .inr subscript

/-- The member's own judgment excludes the cut, whichever of the four
operation failures it is. -/
theorem stopExcluded {w : Witness R}
    {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel given src = .ok r) (complete : r.unread = [])
    (same : R.code src = r.code)
    (permission : ∀ pt, (R.views src pt).permits (R.judges src) = true →
      (r.views pt).permits r.judges = true)
    (formed : SitesFormed (R.code src))
    {val : CutValuation w src start received env m b y k}
    (reading : StopReading w src start received env m b y k val)
    (models : OperandModels w src start received env m b y k val) {why : String}
    (c : FirstCut w src start received env m b y k (.outside why))
    (owner : stuckOwner why = some .operations) : False := by
  obtain ⟨s, fn, member, judged⟩ := c.judged read complete same (permission _) formed (fun _ h => by cases h)
  rcases reading why c owner s fn member judged with ⟨d, atArgs, failed⟩ | ⟨d, _, _, model, undefined⟩
  · have table : (R.params src).operation = tableOperation := by
      letI : DecidableEq Ty := Ty.decEq
      obtain ⟨tc, eq⟩ := ReadProgram.Laws.releases read
      change (R.code src).base.params.operation = _
      rw [same, eq]
      rfl
    rw [table] at failed
    obtain ⟨spelled, types, _⟩ := readOccurrence_spec d.read
    exact d.localDomain (models _ c s fn member judged d atArgs) atArgs.1 judged.proved
      (DescribeProof.table_undefined failed owner _ _ spelled types)
  · exact d.defined model judged.proved undefined

/-- No taken member of this history stops at an operation on its first turn,
however many turns the other strands took since its launch. The premises
name what the source correspondence and the access proofs still owe. -/
theorem firstStopExcluded (w : Witness R) (accepted : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (past : PrefixInduction.Before (R.started src start received) env
      (fun v => ¬ Race v.trace ∧ Prior v) (ms p))
    (listed : (y, k) ∈ (ms p).members) (taken : k.taken = true)
    (inputs : ∀ i st g es cs q,
      ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y →
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q →
      LaunchInputs w src start received run L)
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel given src = .ok r) (complete : r.unread = [])
    (same : R.code src = r.code)
    (permission : ∀ pt, (R.views src pt).permits (R.judges src) = true →
      (r.views pt).permits r.judges = true)
    (formed : SitesFormed (R.code src))
    (evidence : ∀ b, ∃ val : CutValuation w src start received env (ms p) b y k,
      StopReading w src start received env (ms p) b y k val ∧
      OperandModels w src start received env (ms p) b y k val)
    {why : String}
    (keep : ∀ i child f, (y, k) ∉ (ms i).members → (ms (i+1)).strand? y = some child → child.frames = [f] →
      ∀ out events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
        (ms p).store (.outside why) out events →
      ∀ a ∈ RowEvent.accesses events, ∀ n, i+1 ≤ n → n < p →
        StorePut.Agrees (ms n).store (ms (n+1)).store a.place)
    (zero : ((ms p).strand? y).map (·.steps) = some 0)
    (stop : stepStrand (R.started src start received) env (ms p) y = .stop (.stuck why))
    (owner : stuckOwner why = some .operations) : False := by
  obtain ⟨i, st, g, es, cs, q, L, _, layers, batch, values⟩ :=
    selectedLaunch w accepted base names run past listed taken inputs
  have answer := (layerJudgment run layers L.begins.lt L (Nat.le_refl _) (List.prefix_refl y) formed members).2
  obtain ⟨c, _⟩ := stoppedCut run L batch layers (launchEdge base names run past L) values answer zero stop owner
    (fun child f => keep i child f (launchUnlisted run L))
  obtain ⟨val, reading, models⟩ := evidence (ms (i+1))
  exact stopExcluded read complete same permission formed reading models c owner

#print axioms launchUnlisted
#print axioms launchEdge
#print axioms stoppedCut
#print axioms outsideStop
#print axioms stopReading
#print axioms stopExcluded
#print axioms firstStopExcluded

end Kernel.MemberEntry
