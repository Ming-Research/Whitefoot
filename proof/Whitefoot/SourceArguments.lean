module

public import Whitefoot.SourceRowsProof.Operands

/-!
# A site's argument evaluations and those of the source [PAR-1]

The launch gives each member its statement and private references to
bindings of the caller. Both ways of launching preserve the list of
statements. At the member's step we compare its actual row with that
statement's row in the source without sites, in the store at this step.
The comparison includes failed evaluations and needs no premise about
permission, intervening writes or whether any call returns.
-/

@[expose] public section


namespace Kernel

/-- The same failure, or the same ordered events, store, callee and
bindings. The member resumes at its own return point and receives no result,
where the statement may receive the results it releases (`RowParams.discarded`). -/
inductive CallAgreement (ret : SourcePt) : RowResult SourcePt → RowResult SourcePt → Prop
  | stuck (why : String) : CallAgreement ret (.stuck why) (.stuck why)
  | call (s : Store) (events : List RowEvent) (entry : SourcePt) (args : List (String × Held))
      (dests : List Place) (next : SourcePt) :
      CallAgreement ret (.ok s events (.call entry args dests next))
        (.ok s events (.call entry args [] ret))

def SameOperands (ret : SourcePt) (plain member : Row SourcePt) : Prop :=
  ∀ (r : StrandReach) (s : Store) (acc : List RowEvent),
    CallAgreement ret (execRow r plain s acc) (execRow r member s acc)

private theorem operandSteps (ret : SourcePt) : OperandRelation (SameOperands ret) where
  outside := by
    intro why r s acc
    exact .stuck why
  read := by
    intro p k l h r s acc
    simp only [execRow]
    split
    · exact h _ _ _ _
    · exact .stuck _
  consume := by
    intro p k l mark h r s acc
    simp only [execRow]
    split
    · exact h _ _ _ _
    · exact .stuck _

set_option maxHeartbeats 1000000 in
/-- The source's expression statement uses the common call evaluator and
resumes in the caller on the statement's normal edge, or where the statement
releases the results it received, where it moves no part of a binding. -/
private theorem statementCall {prm : RowParams} {src : Source} {fn : String} {pos : SPos}
    {f g : SourceFn} {pi : PosInfo} {call : Tree} {rest : List Tree} {args : List (String × Tree)}
    (info : PosLookup) (caller : ActId)
    (hf : src.fn? fn = some f) (hi : info f pos = some pi)
    (kind : pi.stmt.prod = "expr_stmt") (kids : pi.stmt.kids = call :: rest)
    (moves : partMove? pi.scope pi.stmt = none)
    (hc : callOf prm src (.node "expr" [call]) = some (g, args)) :
    ∃ (dests : List Place) (resume : Arrival → SourcePt), sourceRowOf prm src info { fn, pos } caller =
      callRow (fun q _ => q) prm src caller pi.scope pi.fuel g args dests (pi.next.map resume) := by
  have ordinary : stagedList? prm src fn pi.stmt = none := by
    unfold stagedList?
    rw [kind]
    rfl
  have stage : listStage? prm src fn pi.stmt 0 = none := by
    rw [listStage?, ordinary]
    rfl
  have move : statementMove? prm src fn pi.scope pi.stmt = none := by
    rw [statementMove?, ordinary]
    exact moves
  simp only [sourceRowOf, sourceRowWith, hf, hi, stage, move]
  simp only [stmtRow, kind, kids, hc, show ¬ leavePhase 0 ≤ 0 from by decide, ↓reduceIte]
  generalize prm.discarded { fn := fn, pos := pos, phase := 0, caller := none } g = walks
  cases walks <;> exact ⟨_, _, rfl⟩

/-- The point the member's call resumes at returns from that member.
Its entry row selects the caller's bindings even though the machine
executes it under the member's own activation. -/
def MemberAgrees (c : SiteCode) (s : SourceSite) (caller : ActId) (p : SPos) : Prop :=
  ∃ g : SourceFn, let ret := memberReturn c.base.params g s.fn p caller
  ∀ act, Code.rowAt c ret act = .finish (.ret []) ∧
    SameOperands ret (Code.rowAt c.base { fn := s.fn, pos := p } caller)
      (Code.rowAt c (s.entry caller p) act)

/-- Each row of a member that is not a call launched outside every member, but
at the launch of a site inside it, is the source's row at the same point, its
names moved to the activations they belong to. -/
def MemberRuns (c : SiteCode) (w : MemberAt) : Prop :=
  ∀ (q : SourcePt) (own : ActId), c.siteAt q = none → q.caller = some (.member w) → q.phase ≠ memberReturnPhase →
    Code.rowAt c q own = w.row own (c.marking.plainRow { q with caller := none } own)

namespace SiteCode

variable {c : SiteCode} {s : SourceSite} {f : SourceFn} {caller : ActId} {p : SPos}

private theorem held (hs : s ∈ c.sites) (form : s.form = .run) (hp : p ∈ s.positions) : c.inRun s.fn p = true :=
  List.any_eq_true.mpr ⟨s, hs, by simp [form, hp]⟩

/-- No site is launched at a point of a member that is a call. -/
theorem no_launch (c : SiteCode) (fn : String) (pos : SPos) (phase : Nat) (a : ActId) :
    c.siteAt { fn, pos, phase, caller := some (.call a) } = none := by
  unfold siteAt
  rw [List.find?_eq_none]
  intro s _
  cases s.form <;> simp

private theorem dispatch (hs : s ∈ c.sites) (form : s.form = .run) (hp : p ∈ s.positions) (g : SourceFn)
    (act : ActId) :
    c.rowAt (memberReturn c.base.params g s.fn p caller) act = .finish (.ret []) ∧
    c.rowAt (s.entry caller p) act =
      memberCallRow c.base.params c.base.source (s.entry caller p) caller := by
  have run := held hs form hp
  constructor
  · have returns := memberReturn_returns c.base.params g s.fn p caller
    unfold memberReturn at returns ⊢
    unfold rowAt
    rw [no_launch]
    simp only [run, returns, ↓reduceIte]
  · unfold rowAt SourceSite.entry
    rw [no_launch]
    simp [run, SourcePt.returnsMember, memberReturnPhase, discardPhase]

private theorem agrees (hs : s ∈ c.sites) (form : s.form = .run) (hp : p ∈ s.positions)
    (hf : c.base.source.fn? s.fn = some f) {pi : PosInfo} (hi : posInfo f p = some pi)
    {call : Tree} {rest : List Tree} {g : SourceFn} {args : List (String × Tree)}
    (kind : pi.stmt.prod = "expr_stmt") (kids : pi.stmt.kids = call :: rest)
    (moves : partMove? pi.scope pi.stmt = none)
    (hc : callOf c.base.params c.base.source (.node "expr" [call]) = some (g, args)) :
    MemberAgrees c s caller p := by
  have member : memberCallRow c.base.params c.base.source (s.entry caller p) caller =
      callRow (fun q _ => q) c.base.params c.base.source caller pi.scope pi.fuel g args []
        (pi.next.map fun _ => memberReturn c.base.params g s.fn p caller) := by
    simp [memberCallRow, SourceSite.entry, hf, hi, kind, kids, moves, hc]
  dsimp only [MemberAgrees]
  refine ⟨g, ?_⟩
  intro act
  obtain ⟨returns, entry⟩ := dispatch (caller := caller) hs form hp g act
  refine ⟨returns, ?_⟩
  change SameOperands _ (sourceRowOf c.base.params c.base.source posInfo
    { fn := s.fn, pos := p } caller) (c.rowAt (s.entry caller p) act)
  obtain ⟨dests, resume, plain⟩ := statementCall posInfo caller hf hi kind kids moves hc
  rw [entry, plain, member]
  simp only [callRow]
  apply (operandSteps _).args
  intro vs r store acc
  cases hn : pi.next with
  | none => exact .stuck _
  | some q => exact .call _ _ _ _ _ _

theorem member_runs (hs : s ∈ c.sites) (form : s.form = .run) (hp : p ∈ s.positions) {w : MemberAt}
    (fn : w.fn = s.fn) (region : w.region = p) : MemberRuns c w := by
  intro q own site role phase
  have member : c.hasMember w = true := by
    unfold hasMember
    rw [fn, region, held hs form hp, Bool.true_or]
  have other : (q.phase == memberReturnPhase) = false := by simpa using phase
  show c.rowAt q own = _
  simp only [rowAt, site, role, member, other, Bool.false_eq_true, ↓reduceIte]

/-- What a site gives the statement at `p`, launched by activation `act` at a
point inside `inside`. A call launched outside every member evaluates its
operands as the source's call does; every other statement runs its own rows.
Its inputs are references to bindings of the launching activation, or of those
its member names, and the references `refs` that the launching point holds. -/
structure Entered (c : SiteCode) (s : SourceSite) (f : SourceFn) (inside : Option MemberAt) (act : ActId)
    (refs : List (String × Held)) (p : SPos) (e : SourcePt × List (String × Held)) : Prop where
  statement : ∃ pi, posInfo f p = some pi
  member : (inside = none ∧ e.1 = s.entry act p ∧ MemberAgrees c s act p) ∨
    ∃ pi, posInfo f p = some pi ∧ e.1 = (runMember s.fn f inside act p pi (refs.map (·.1))).next { fn := s.fn, pos := p } ∧
      MemberRuns c (runMember s.fn f inside act p pi (refs.map (·.1)))
  inputs : ∀ b ∈ e.2, b ∈ refs ∨
    ∃ n, b = ("%arg." ++ n, Held.ref (Place.binding ((inside.map fun w => w.home act n).getD act) n))

private theorem oneMember {inside : Option MemberAt} {refs : List (String × Held)} (hs : s ∈ c.sites) (form : s.form = .run) (hp : p ∈ s.positions)
    (hf : c.base.source.fn? s.fn = some f) {e : SourcePt × List (String × Held)}
    (ok : siteMember c.base.params c.base.source s f inside caller refs p = .ok e) :
    Entered c s f inside caller refs p e := by
  unfold siteMember at ok
  split at ok
  · cases ok
  rename_i pi hi
  split at ok
  · cases ok
  rename_i moves
  split at ok
  · cases ok
  split at ok
  · rename_i cond
    cases ok
    obtain ⟨outside, called⟩ := Bool.and_eq_true_iff.mp cond
    have outside : inside = none := by simpa using outside
    subst outside
    unfold callStatement at called
    obtain ⟨kind, resolved⟩ := Bool.and_eq_true_iff.mp called
    refine ⟨⟨pi, hi⟩, .inl ⟨rfl, rfl, ?_⟩, ?_⟩
    · cases kids : pi.stmt.kids with
      | nil => simp [kids] at resolved
      | cons call rest =>
        obtain ⟨⟨g, args⟩, hc⟩ := Option.isSome_iff_exists.mp (by simpa [kids] using resolved)
        exact agrees hs form hp hf hi (beq_iff_eq.mp kind) kids moves hc
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      rotate_left
      · exact .inl hb
      change b ∈ memberBindings caller pi at hb
      unfold memberBindings at hb
      obtain ⟨n, _, eq⟩ := List.mem_map.mp hb
      exact .inr ⟨n, eq.symm⟩
  · cases ok
    refine ⟨⟨pi, hi⟩, .inr ⟨pi, hi, rfl, member_runs hs form hp rfl rfl⟩, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
      exact .inr ⟨n, rfl⟩
    · exact .inl hb

theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem allMembers {inside : Option MemberAt} {refs : List (String × Held)} (hs : s ∈ c.sites) (form : s.form = .run)
    (hf : c.base.source.fn? s.fn = some f)
    {ps : List SPos} {ms : List (SourcePt × List (String × Held))} (sub : ps ⊆ s.positions)
    (ok : ps.mapM (siteMember c.base.params c.base.source s f inside caller refs) = .ok ms) :
    ms.length = ps.length ∧ ∀ (k : Nat) (h : k < ms.length) (h' : k < ps.length),
      Entered c s f inside caller refs ps[k] ms[k] := by
  induction ps generalizing ms with
  | nil =>
    simp only [List.mapM_nil] at ok
    cases ok
    exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨e, he, ok⟩ := bind_ok ok
    obtain ⟨es, hes, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨length, rest⟩ := ih (fun q h => sub (List.mem_cons_of_mem _ h)) hes
    refine ⟨by rw [List.length_cons, List.length_cons, length], fun k h h' => ?_⟩
    cases k with
    | zero => exact oneMember hs form (sub List.mem_cons_self) hf he
    | succ k => exact rest k (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

/-- The statement of the member at `pt` calls the function `g`. -/
def MemberCallee (c : SiteCode) (pt : SourcePt) (g : SourceFn) : Prop :=
  ∃ f s call rest args, c.base.source.fn? pt.fn = some f ∧ stmtAt f.body pt.pos = some s ∧
    s.stmt.kids = call :: rest ∧ callOf c.base.params c.base.source (.node "expr" [call]) = some (g, args)

/-- At a member's entry the row is that of the member's statement, run in the
caller's activation: the same failure, or the same events, store and call, but
for the point the call resumes at and the places it gives its results, since a
member receives none (`CallAgreement`). Otherwise the point is no member's of a site
of the code, and its row is outside the model. It holds at every point that
names a caller, so a proof about an execution takes it at the frame it is at,
and no fact of how the frame was launched. -/
theorem member_row (c : SiteCode) {pt : SourcePt} {caller : ActId} (member : pt.caller = some (.call caller))
    (entry : pt.phase = 0) (act : ActId) :
    (∃ why, Code.rowAt c pt act = .outside why) ∨
      ∃ g : SourceFn, c.MemberCallee pt g ∧ SameOperands (memberReturn c.base.params g pt.fn pt.pos caller)
        (Code.rowAt c.base (PointReading.statement pt) caller) (Code.rowAt c pt act) := by
  obtain ⟨fn, pos, phase, who⟩ := pt
  dsimp only at member entry
  subst member
  subst entry
  change (∃ why, c.rowAt _ act = .outside why) ∨ ∃ g : SourceFn,
    c.MemberCallee { fn, pos, phase := 0, caller := some (.call caller) } g ∧
      SameOperands (memberReturn c.base.params g fn pos caller) (sourceRowOf c.base.params c.base.source posInfo { fn, pos } caller) (c.rowAt _ act)
  have site := no_launch c fn pos 0 caller
  cases run : c.inRun fn pos with
  | false =>
    exact .inl ⟨"a member entry without its site", by simp [rowAt, site, run, sourceRowOf, sourceRowWith]⟩
  | true =>
    have row : c.rowAt { fn, pos, phase := 0, caller := some (.call caller) } act =
        memberCallRow c.base.params c.base.source { fn, pos, phase := 0, caller := some (.call caller) } caller := by
      simp [rowAt, site, run, SourcePt.returnsMember, memberReturnPhase, discardPhase]
    rw [row]
    cases hf : c.base.source.fn? fn with
    | none => exact .inl ⟨whyNormalExit, by simp [memberCallRow, hf]⟩
    | some f =>
      cases hi : posInfo f pos with
      | none => exact .inl ⟨whyNormalExit, by simp [memberCallRow, hf, hi]⟩
      | some pi =>
        by_cases kind : pi.stmt.prod = "expr_stmt"
        · cases moves : partMove? pi.scope pi.stmt with
          | some m => exact .inl ⟨"a member that moves a part of a binding", by simp [memberCallRow, hf, hi, kind, moves]⟩
          | none =>
            cases kids : pi.stmt.kids with
            | nil =>
              exact .inl ⟨"a member with no call of a function of the source", by
                simp [memberCallRow, hf, hi, kind, moves, kids]⟩
            | cons call rest =>
              cases hc : callOf c.base.params c.base.source (.node "expr" [call]) with
              | none =>
                exact .inl ⟨"a member with no call of a function of the source", by
                  simp [memberCallRow, hf, hi, kind, moves, kids, hc]⟩
              | some found =>
                obtain ⟨g, args⟩ := found
                obtain ⟨s0, at_, eq⟩ := Option.map_eq_some_iff.1 hi
                have own : s0.stmt.kids = call :: rest := by
                  rw [← eq] at kids
                  exact kids
                refine .inr ⟨g, ⟨f, s0, call, rest, args, hf, at_, own, hc⟩, ?_⟩
                have called : memberCallRow c.base.params c.base.source { fn, pos, phase := 0, caller := some (.call caller) }
                    caller = callRow (fun q _ => q) c.base.params c.base.source caller pi.scope pi.fuel g args []
                      (pi.next.map fun _ => memberReturn c.base.params g fn pos caller) := by
                  simp [memberCallRow, hf, hi, kind, kids, moves, hc]
                obtain ⟨dests, resume, plain⟩ := statementCall posInfo caller hf hi kind kids moves hc
                rw [plain, called]
                simp only [callRow]
                apply (operandSteps _).args
                intro vs r store acc
                cases hn : pi.next with
                | none => exact .stuck _
                | some q => exact .call _ _ _ _ _ _
        · exact .inl ⟨"a member that is no expression statement", by simp [memberCallRow, hf, hi, kind]⟩

/-- A member's row that ends well is its statement's, with the call that the
statement's row makes, resumed at the member's return point with no place for
its results. -/
theorem member_execRow (c : SiteCode) {pt : SourcePt} {caller : ActId} (member : pt.caller = some (.call caller))
    (entry : pt.phase = 0) {act : ActId} {r : StrandReach} {before after : Store} {acc events : List RowEvent}
    {ctl : Control SourcePt} (run : execRow r (Code.rowAt c pt act) before acc = .ok after events ctl) :
    ∃ g to_ args dests next, ctl = .call to_ args [] (memberReturn c.base.params g pt.fn pt.pos caller) ∧
      c.MemberCallee pt g ∧ execRow r (Code.rowAt c.base (PointReading.statement pt) caller) before acc =
        .ok after events (.call to_ args dests next) := by
  rcases c.member_row member entry act with ⟨why, outside⟩ | ⟨g, callee, same⟩
  · rw [outside] at run
    cases run
  · have agrees := same r before acc
    rw [run] at agrees
    generalize execRow r (Code.rowAt c.base (PointReading.statement pt) caller) before acc = result at agrees ⊢
    cases agrees with
    | call _ _ to_ args dests next => exact ⟨g, to_, args, dests, next, rfl, callee, rfl⟩

end SiteCode

/-! ## The frames built by the two branches of the machine -/

private theorem orderedPoints {P : Type} (m : Machine P) (o : StrandId) (site k : Nat)
    (es : List (P × List (String × Held))) :
    (inOrderMembers m o site k es).2.map Frame.point = es.map Prod.fst := by
  induction es generalizing m k with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    simp only [inOrderMembers, List.map_cons, ih]

private theorem startedPoints {P : Type} (m : Machine P) (st o : StrandId) (site : Nat)
    (cells : List Cell) (r : StrandReach) (k : Nat) (es : List (P × List (String × Held))) :
    (startMembers m st o site cells r k es).1.strands.map (fun t => t.frames.map Frame.point) =
      m.strands.map (fun t => t.frames.map Frame.point) ++ (es.map Prod.fst).map (fun pt => [pt]) := by
  induction es generalizing m k with
  | nil => simp [startMembers]
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    simp only [startMembers, ih]
    unfold Machine.emit
    split <;> simp [Machine.setCounts, Machine.noteBindings, List.append_assoc]

/-- Every successful launch of a run is a single finish with no operand
accesses. The declined choice puts the first statement on top of the stack. The
taken choice adds one strand per statement in the same order. Each entry is of
its statement (`SiteCode.Entered`): it agrees with the source's call in every
current store, or runs the statement's own rows. -/
def SourceSiteArguments : Prop :=
  ∀ (c : SiteCode) (pt : SourcePt) (s : SourceSite) (caller : ActId) (r : StrandReach)
      (before after : Store) (acc events : List RowEvent) ms cells next,
    c.siteAt pt = some s → s.form = .run →
    execRow r (Code.rowAt c pt caller) before acc = .ok after events (.overlap ms cells next) →
    Code.rowAt c pt caller = .finish (.overlap ms cells next) ∧
    after = before ∧ events = acc ∧ cells = s.launchCells c.base.params c.base.source pt caller ∧
    (∃ f, c.base.source.fn? s.fn = some f ∧ ms.length = s.positions.length ∧
      ∀ (k : Nat) (h : k < ms.length) (h' : k < s.positions.length),
        SiteCode.Entered c s f pt.inside caller pt.refs s.positions[k] ms[k]) ∧
    ∀ (m : Machine SourcePt) (st o : StrandId) (site : Nat),
      (inOrderMembers m o site 0 ms).2.map Frame.point = ms.map Prod.fst ∧
      (startMembers m st o site cells r 0 ms).1.strands.map (fun t => t.frames.map Frame.point) =
        m.strands.map (fun t => t.frames.map Frame.point) ++ (ms.map Prod.fst).map (fun q => [q])

theorem sourceSiteArguments : SourceSiteArguments := by
  intro c pt s caller r before after acc events ms cells next atSite form run
  have row : Code.rowAt c pt caller = siteRow c.base.params c.base.source s pt caller := by
    change c.rowAt pt caller = _
    simp only [SiteCode.rowAt, atSite]
  have mem : s ∈ c.sites := List.mem_of_find?_eq_some atSite
  rw [row] at run ⊢
  unfold siteRow at run ⊢
  split at run
  · cases run
  rename_i f hf
  simp only [form] at run ⊢
  split at run
  rotate_left
  · exact (own_execRow_finishes (Q := fun ctl => ∀ ms cells next, ctl ≠ .overlap ms cells next) r
      (readRefs_finishes _ (fun _ => .finish _ (by intro _ _ _ no; cases no)) _ _) run _ _ _ rfl).elim
  rename_i ready
  rw [ite_eq_left ready]
  split at run
  · cases run
  rename_i entries ok
  split at run
  · cases run
  cases run
  refine ⟨rfl, rfl, rfl, rfl, ⟨f, hf, SiteCode.allMembers mem form hf (fun _ h => h) ok⟩, ?_⟩
  intro m st o site
  exact ⟨orderedPoints m o site 0 _, startedPoints m st o site _ r 0 _⟩

end Kernel
