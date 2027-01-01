module

public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.OwnProofs.NamedAnswers
public import Whitefoot.OwnProofs.NamedFrame
public import Whitefoot.OwnProofs.NamedGrounds

/-! # Ownership consumers at one turn of the original execution

Use the incoming history and the answer for this turn. No execution of
a sequence of renamed machines is required. A continuation after a return
uses the new running list, even if the history contains earlier members.
-/

@[expose] public section


namespace Kernel.MemberOwnership

open PrefixInduction MemberSelections

abbrev State := Machine SourcePt

def source (code : Started SiteCode) (m : State) := (m.asStatements code.code).store

/-- The home of each binding is established anew at the current frame. -/
def Homes (m : State) (f : Frame SourcePt) : Prop :=
  ∀ x, viewNames m.running (.binding (homeIn f.point.inside f.act x) x) = .binding f.readAct x

theorem member {m : State} {f : Frame SourcePt} {w : MemberAt} {xs ys : List (ActId × MemberAt)}
    (inside : f.point.inside = some w) (read : f.readAct = w.base)
    (running : m.running = xs ++ (f.act, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom f.act y) :
    Homes m f := by
  intro x
  rw [inside, read]
  exact memberRoots running apart x

theorem callee {m : State} {f : Frame SourcePt} (plain : f.point.inside = none)
    (read : f.readAct = f.act)
    (fixed : ∀ x, viewNames m.running (.binding f.act x) = .binding f.act x) : Homes m f := by
  intro x
  rw [plain, read]
  exact fixed x

theorem resumed {m : State} {f : Frame SourcePt} (plain : f.point.inside = none)
    (read : f.readAct = f.act) (done : m.running = []) : Homes m f :=
  callee plain read fun _ => by rw [done]; rfl

variable {code : Started SiteCode} {env : Env} {ms : Nat → State} {n : Nat}
  {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
  {T : Type} [DecidableEq T] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
  {nodes : NodeMap SourcePt T} {val : State → Frame SourcePt → Valuation}
  {fn j : Nat} {ok : Held → Prop} {D : String → Control SourcePt → Prop} {C : Control SourcePt → Control SourcePt → Prop} {u : Row SourcePt}

structure Turn (code : Started SiteCode) (env : Env) (ms : Nat → State) (n : Nat)
    (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) : Prop where
  run : RunTo code env ms n
  here : OrderedFrame code env (ms n) s st f
  homes : Homes (ms n) f

abbrev Rows (code : Started SiteCode) (m : State) (st : Strand SourcePt) (f : Frame SourcePt)
    (ok : Held → Prop) (D : String → Control SourcePt → Prop)
    (C : Control SourcePt → Control SourcePt → Prop) (u : Row SourcePt) :=
  NamedRows (viewNames m.running) ok D C st.reach m.store (source code m)
    (Code.rowAt code f.point f.act) u

theorem Turn.answer (turn : Turn code env ms n s st f)
    (answers : Execution code env (ms n :: prior ms n) → NoneTaken (ms n) →
      AnswersIn code env tc pr nodes val (ms n) (source code (ms n)))
    (node : nodes f.point = some (fn, j)) {v : Valuation} (keys : KeyVals (val (ms n) f) v)
    {q : Query T} (yes : pr fn j q = true)
    (pair : Rows code (ms n) st f ok D C u) {p : RPlace T} {actual : Sel}
    (hit : concretize tc v (ms n).store (rootAct (homeIn f.point.inside f.act) f.readAct p.root) p = some actual) :
    q.answerHolds tc v (source code (ms n)) f.readAct = true ∧
    ∃ viewed, concretize tc v (source code (ms n)) f.readAct p = some viewed ∧
      viewed.capture [] = (actual.capture []).renamed (viewNames (ms n).running) :=
  ⟨InOrder.answerAt (answers (PrefixInduction.actual turn.run) turn.here.2) turn.here.1 node keys yes,
   MemberSelections.selectionAt pair.seen pair.names pair.inj turn.homes hit⟩

theorem Turn.grounds {K : Type} [TypeSys T] [ContractReads K]
    {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}
    (turn : Turn code env ms n s st f)
    (agree : ViewsAgree tc pr bodies prog states vm) (alone : RowAloneSeparates prog states)
    (node : nodes f.point = some (fn, j)) {p q : RPlace T} (yes : pr fn j (.apart p q) = true)
    (covers : Execution code env (ms n :: prior ms n) → OrderedFrame code env (ms n) s st f →
      nodes f.point = some (fn, j) → ∃ c input nd, nodeAt? tc bodies pr fn j = some (c, input, nd) ∧
        EntryPairs tc (pr fn j) c.body (val (ms n) f) (source code (ms n)) f.readAct p q ∧
        ((∃ k, p.root = .constant k) →
          EntryPairs tc (pr fn j) c.body (val (ms n) f) (source code (ms n)) f.readAct q p)) :
    ∃ b, bodies[fn]? = some b ∧
      apartGround tc (pr fn j) b (val (ms n) f) (source code (ms n)) f.readAct p q = true := by
  obtain ⟨_, _, _, found, pairs, reverse⟩ := covers (PrefixInduction.actual turn.run) turn.here node
  exact ground agree alone found yes pairs reverse

/-- Local machine conditions for one source instruction. In particular
a failed claim needs its old value but no write. -/
def Available (R : StrandReach) (t : Store) : Row SourcePt → Prop
  | .read p _ =>
    let a : Access := { kind := .read, place := p.redirectBy R.redirect }
    a.defined t R.holding = true ∧ ∃ v, t.get? a.place = some v
  | .consume p _ mark =>
    let a : Access := { kind := .consume, place := p.redirectBy R.redirect, updateTarget := mark }
    a.defined t R.writeHolding = true ∧ ∃ v next, t.get? a.place = some v ∧ t.put a.place none = some next
  | .write p v _ =>
    let a : Access := { kind := .write, place := p.redirectBy R.redirect }
    a.defined t R.writeHolding = true ∧ ∃ next, t.put a.place (some v) = some next
  | .claim p update _ =>
    let a : Access := { kind := .write, place := p.redirectBy R.redirect, claim := true }
    a.defined t R.writeHolding = true ∧ ∃ v, t.get? a.place = some v ∧
      ∀ w, update v = some w → ∃ next, t.put a.place (some w) = some next
  | .outside why => stuckOwner why ≠ some .ownership
  | .finish _ => True

theorem Available.starts {R t row} (h : Available R t row) : row.StartsDefined R t := by
  cases row with
  | read =>
    obtain ⟨defined, _, get⟩ := h
    exact ⟨_, _, _, .read rfl defined get⟩
  | consume =>
    obtain ⟨defined, _, _, get, put⟩ := h
    exact ⟨_, _, _, .consume rfl defined get put⟩
  | write =>
    obtain ⟨defined, _, put⟩ := h
    exact ⟨_, _, _, .write rfl defined put⟩
  | claim p update k =>
    obtain ⟨defined, v, get, put⟩ := h
    cases e : update v with
    | none => exact ⟨_, _, _, .claim rfl defined get e rfl⟩
    | some w =>
      obtain ⟨_, did⟩ := put w e
      exact ⟨_, _, _, .claim rfl defined get e did⟩
  | _ => exact h

theorem Turn.progress (turn : Turn code env ms n s st f)
    (pair : Rows code (ms n) st f ok D C u)
    (refusal : ∀ why ctl, D why ctl → stuckOwner why ≠ some .ownership)
    (access : Execution code env (ms n :: prior ms n) → OrderedFrame code env (ms n) s st f →
      ∀ row now es, RowPrefix st.reach u (source code (ms n)) row now es → Available st.reach now row)
    {why} (stop : execRow st.reach (Code.rowAt code f.point f.act) (ms n).store [] = .stuck why) :
    stuckOwner why ≠ some .ownership :=
  pair.not_stuck refusal (fun row now es pre =>
    (access (PrefixInduction.actual turn.run) turn.here row now es pre).starts) stop


theorem Turn.frame (turn : Turn code env ms n s st f)
    (pair : Rows code (ms n) st f ok D C u)
    {prog : OwnProgram T} {c : Ctx T} {input : AState T} {node : Node T}
    {rest : List (Frame SourcePt)} (stack : st.frames = f :: rest)
    (point : nodes f.point = some (fn, j))
    (at_ : nodeAt? tc prog pr fn j = some (c, input, node))
    {final es ctl} (ran : execRow st.reach (Code.rowAt code f.point f.act) (ms n).store [] = .ok final es ctl)
    (count : (RowEvent.accesses es).length =
      (nodeAccesses (keyWidths (val (ms n) f)) c input node.evs).length)
    {result : Store} {raw control : Control SourcePt}
    (sourceRun : execRow st.reach u (source code (ms n)) [] =
      .ok result (es.map (RowEvent.renamed (viewNames (ms n).running))) raw)
    (read : MemberControl.read result c.body fn nodes f rest ((ms n).counts f.origin).started node raw = some control)
    (each : Execution code env (ms n :: prior ms n) → OrderedFrame code env (ms n) s st f →
      nodes f.point = some (fn, j) → ∀ {row now past a added next after},
      RowPrefix st.reach (Code.rowAt code f.point f.act) (ms n).store row now past →
      RowAdvance st.reach row now a added next after →
      execRow st.reach next after (past ++ added) = .ok final es ctl →
      NamedRows.Checks.input ⟨c, val (ms n) f, source code (ms n), u.storeBefore st.reach f.point (source code (ms n)),
        stackRootTy prog nodes (readFrames nodes st.frames), f.readAct, control.pendingDest,
        nodeAccesses (keyWidths (val (ms n) f)) c input node.evs⟩ (viewNames (ms n).running) ok
        (homeIn f.point.inside f.act) (ms n).store now past a)
    (crossings : completedCrossings c (val (ms n) f) (source code (ms n))
      (u.storeBefore st.reach f.point (source code (ms n))) f.readAct
      (RowEvent.accesses (es.map (RowEvent.renamed (viewNames (ms n).running))))
      (nodeAccesses (keyWidths (val (ms n) f)) c input node.evs) none = true)
    (claims : ((es.map (RowEvent.renamed (viewNames (ms n).running))).all fun
      | .access a value => !a.claim || ((value.bind Held.targets).isNone &&
          !node.evs.any (fun e => e.boundRefs.any fun x => a.place == Place.binding f.readAct x))
      | .refBind .. => true) = true)
    (matchesCtl : controlMatches c fn prog nodes (val (ms n) f) input node.evs result f.readAct control = true)
    (leaves : stepLeaves c prog (val (ms n) f) (source code (ms n)) f.readAct
      (u.storeBefore st.reach f.point (source code (ms n))) input node result
      (es.map (RowEvent.renamed (viewNames (ms n).running))) control = true)
    (sources : rowSources c prog (val (ms n) f) (source code (ms n)) (stackRootTy prog nodes (readFrames nodes st.frames))
      f.readAct (u.storeBefore st.reach f.point (source code (ms n))) ⟨input, 0, 0, []⟩ node.evs = true) :
    frameRealizes tc (val (ms n) f) prog nodes pr fn j (source code (ms n))
      (u.storeBefore st.reach f.point (source code (ms n))) f rest ((ms n).counts f.origin).started
      (execRow st.reach u (source code (ms n)) []) = true := by
  rw [stack] at each sources
  exact NamedRows.frame pair turn.homes at_ ran count sourceRun read
    (each (PrefixInduction.actual turn.run) turn.here point) crossings claims matchesCtl leaves sources

open DescribeProof.Loop

/-- Start at the last occurrence of the returned name. The remaining
writes preserve this destination. The next frame supplies its new homes
and the retirement step must preserve the receiver's binding. -/
theorem Turn.returned (turn : Turn code env ms n s st f)
    (pair : Rows code (ms n) st f ok D C u)
    {w : MemberAt} {own : ActId} {x : String} {names later : List String} {before after : Store}
    (outer : w.outer = outerNames f.point.inside f.act names) (mem : x ∈ names)
    (hand : Handed w own (x :: later) before after) (last : x ∉ later)
    (kept : (ms n).store.root? (.binding (w.owner own x) x) = after.root? (.binding (w.owner own x) x)) :
    ∃ h, before.get? (Place.binding own x) = some h ∧
      (source code (ms n)).root? (.binding f.readAct x) =
        (if departing own h then before.root? (.binding (w.owner own x) x) else some h).map
          (Held.renamed (viewNames (ms n).running)) := by
  have other : ∀ y ∈ later, Root.binding (w.owner own x) x ≠ .binding (w.owner own y) y := by
    intro y hy same
    exact last ((Root.binding.inj same).2.symm ▸ hy)
  have current := pair.seen.root (.binding (w.owner own x) x)
  rw [kept] at current
  have rename : viewNames (ms n).running (.binding (w.owner own x) x) = .binding f.readAct x := by
    rw [outer_owner outer mem]
    exact turn.homes x
  rw [rename] at current
  cases hand with
  | skip get gone tail =>
    refine ⟨_, get, ?_⟩
    rw [current, tail.keeps _ other, gone]
    rfl
  | put get stays tail =>
    refine ⟨_, get, ?_⟩
    rw [current, tail.keeps _ other, Store.root?_setRoot_self, stays]
    rfl

#print axioms Turn.returned
#print axioms Turn.frame
#print axioms Turn.answer
#print axioms Turn.grounds
#print axioms Turn.progress

end Kernel.MemberOwnership
