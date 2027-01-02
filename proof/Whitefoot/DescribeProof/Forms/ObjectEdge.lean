module

public import Whitefoot.DescribeProof.Forms.Carrying
public import Whitefoot.DescribeProof.Forms.Closing
public import Whitefoot.DescribeProof.Forms.Completed
public import Whitefoot.DescribeProof.Forms.EdgeEnd
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.HeldObjects
public import Whitefoot.DescribeProof.Forms.Inside
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.Plain

/-!
# The edges that end with an object's event (part L8, #2123)

A row that makes an object, shares a handle or completes an atomic statement ends
with an event of the machine, and its edge's acts lead to an arrival that agrees
with the machine after the step (`ObjectTaken`). After them only the bindings leave
scope that hold what a moved part's first row took, and no valid reference selects a
place of one, so that is all `Reader.EdgeTaken` asks (`object_edge`). A completion's
acceptance gives the point it goes to a state and an edge (`Here.goes_on`), so the
statement there is one whose row takes no value a statement kept (`unread_row`),
and the hidden slots the point asks for are those the completion's own point had
(`slots_after`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof

/-- A row of this group cannot return. Where it passes no call, a step that goes
on took its edge. The implication about a stop applies even to a join. -/
def SharingRow (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt) : Prop :=
  Does strand.reach (fun t events c =>
    ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    (∀ rs, c ≠ .ret rs) ∧
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 →
      m1.strand? s = some st1 → st1.goesOn = some g →
      match c with
      | .scopeExit names rel _ =>
        let gone := names.map (Root.binding f.act)
        R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach t events gone rel) gone
      | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view [])
    (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store []

/-- Gathering references can only go on at a launch point. Such a step
would give a running frame with a caller, contradicting realization. -/
theorem sharing_prepares {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
    {received : entryStart.Formed} {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
    {inputs : SValuation → Prop} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (prep : Prepares f.point (Code.rowAt (R.code src) f.point f.act)) :
    SharingRow R src env m prior s f strand := by
  have does := prep strand.reach m.store
  refine ⟨?_, fun why ran owner => (does.2 why ran owner).elim⟩
  intro t events c ran _
  obtain ⟨refs, rfl⟩ := does.1 _ _ _ ran
  refine ⟨(fun _ eq => by cases eq), ?_⟩
  intro m1 st1 g step _ _
  cases H.ordinary (Others.plainReady (h.runsAt free (reach.tail (s := .strand s) (by
      exact (stepBy_started (R.started src entryStart received) env m s).trans step))))
    ((stepBy_started (R.started src entryStart received) env m s).trans step) ran

/-! ## The edge -/

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs out : SValuation → Prop}
  {strand : Strand SourcePt} {e : SymEdge (R.setting src)} {t : Store} {events : List RowEvent} {c : Control SourcePt}
  {a : ArrivalAt (R.setting src)} {n : SourcePt} {fn : SourceFn}

/-- What the slots are to hold is the same once bindings have left scope. -/
theorem slots_leave {σ : StateSetting} {gone : List (Act σ)} (all : Formed.AllLeave gone) (S : State σ) (v : SValuation)
    (b : ArrivalAt σ) (act : ActId) (xs : List (String × String × Option (Nat × Nat))) :
    slotsAgree σ (S.applyAll gone) v b act xs = slotsAgree σ S v b act xs := by
  obtain ⟨nodes, aliases⟩ := Formed.leaves_state all S
  have canon : (S.applyAll gone).canon = S.canon := by
    funext x
    unfold State.canon
    rw [aliases]
  unfold slotsAgree
  rw [evalAll_of_nodes v nodes, canon]

/-- So are the values a start is given. -/
theorem gives_leave {S : State (R.setting src)} {gone : List (Act (R.setting src))} (all : Formed.AllLeave gone)
    (gives : R.StartGives src m s f S out) : R.StartGives src m s f (S.applyAll gone) out := by
  intro strand store events entry args dest next rel found ran acts info mem y x h value given v holds
  rw [Formed.leaves_content all]
  exact gives strand store events entry args dest next rel found ran acts info mem y x h value given v holds

theorem names_leave (gone : List String) : Formed.AllLeave (gone.map (Act.leave (σ := R.setting src))) := by
  intro x mem
  obtain ⟨root, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨root, rfl⟩

/-- A row whose edge's acts lead to the machine after the step, but for the
bindings `gone` that then leave scope, took that edge. -/
theorem object_edge {made : List (Act (R.setting src))} {gone : List String} (acts : e.acts = made ++ gone.map .leave)
    (taken : ObjectTaken R src m prior s f st0 inputs m1 n made a out)
    (refs : gone ≠ [] → RefsLast (st0.applyAll made) f.readAct m1.trace a)
    (left : ∀ x ∈ gone, a.place x = some (.binding f.readAct x) ∧ (st0.applyAll made).formal? x = none ∧
      Unselected m1.trace (.binding f.readAct x))
    (validity : ReadsTrace (R.setting src) (R.history src))
    (gives : R.StartGives src m s f (st0.applyAll made) out)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (noCall : e.call = none) (noExit : e.exit = none) (noState : e.opens = [])
    (started : R.StartedHold src (m :: prior) s f inputs)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos)
    (follows : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
      versionsFollow (R.setting src) (st0.applyAll made) v a = true)
    (dst : e.dst = n) (near : ({ f with point := n } : Frame SourcePt).readAct = f.readAct)
    (slots : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
      slotsAgree (R.setting src) (st0.applyAll made) v { a with store := m1.store } f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) n f.act) n
        f.readAct) = true)
    {st1 : Strand SourcePt} (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨st2, callers, kids, found', mode, owes, frames⟩ := taken.strand
  obtain rfl : st1 = st2 := Option.some.inj (found.symm.trans found')
  have is : g = { f with point := n, children := kids } := by
    unfold Strand.goesOn at on
    rw [mode, frames] at on
    exact (Option.some.inj on).symm
  subst is
  have near : ({ f with point := n, children := kids } : Frame SourcePt).readAct = f.readAct := near
  have emptied : m1.store.emptied st1.owedPlaces = m1.store := by
    rw [owes]
    rfl
  unfold Reader.EdgeTaken Reader.EdgeTakenBy
  rw [near]
  have eq : st0.applyAll e.acts = (st0.applyAll made).applyAll (gone.map Act.leave) := by
    rw [acts, State.applyAll_append]
  have all := names_leave (R := R) (src := src) gone
  refine ⟨inputs, fn, e, st0, made, gone.map .leave, a, out, fn_, edge_, dst, noCall, noExit, taken.along.state,
    taken.along.walk, started, by rw [eq]; exact gives_leave all gives, acts, taken.along.taken, early,
    fun root mem o at_ => ?_, taken.holds, fun gone' perm => ?_,
    fun _ _ _ _ mem => absurd mem List.not_mem_nil, fun r _ => taken.places r, fun r mem => ?_, ?_,
    fun v holds covers => ?_⟩
  · obtain ⟨x, there, same⟩ := List.mem_map.1 mem
    cases same
    rw [(left _ there).1] at at_
    cases (show Root.binding f.readAct root = .state o from congrArg Place.root (Option.some.inj at_))
  · cases gone with
    | nil =>
      obtain rfl := List.perm_nil.1 perm
      exact ⟨a, .nil _ _ taken.valid⟩
    | cons x xs =>
      refine leaves_chain validity gone' taken.valid (refs (List.cons_ne_nil x xs)) fun y mem => ?_
      obtain ⟨root, there, rfl⟩ := List.mem_map.1 (perm.mem_iff.1 mem)
      exact ⟨root, rfl, (left root there).1, .inr (left root there).2.2⟩
  · rw [noState] at mem
    cases mem
  · rw [emptied, eq]
    exact taken.same gone
  · dsimp only
    rw [emptied, eq, slots_leave all]
    exact ⟨taken.follows gone v covers (follows v holds covers) fun x mem => (left x mem).2.1, slots v holds covers⟩

end Edge

/-! ## A root of the function's own leaves -/

section Leave

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}

/-- The reference parameters are the same after a root of another kind left. -/
theorem leave_formals {root : String} (own : S.formal? root = none) : KeepsFormals S (S.leave root) := by
  refine ⟨fun _ mem => mem, fun r => ?_, fun r ver some_ => ?_⟩
  · by_cases same : r = root
    · rw [same, own]
      exact leave_own own
    · exact leave_formal? same
  · have other : r ≠ root := by
      rintro rfl
      rw [own] at some_
      cases some_
    show (r, ver) ∈ S.roots.filter (·.1 != root) ↔ _
    rw [List.mem_filter]
    exact ⟨And.left, fun mem => ⟨mem, bne_iff_ne.2 other⟩⟩

/-- They are the same after several such roots left. -/
theorem leaves_formals {α : Type} {name : α → String} : ∀ (xs : List α) {S : State σ},
    (∀ x ∈ xs, S.formal? (name x) = none) → KeepsFormals S (S.applyAll (xs.map fun x => .leave (name x)))
  | [], _, _ => ⟨fun _ mem => mem, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
  | x :: xs, _, own =>
    have one := leave_formals (own x List.mem_cons_self)
    one.trans (leaves_formals xs fun y mem => (one.formal _).trans (own y (List.mem_cons_of_mem _ mem)))

/-- In a state with the same nodes, under a valuation with the same inputs, each
name has the content it had. -/
theorem content_same (hS : S.WellFormed = true) (hT : T.WellFormed = true) (nodes : T.nodes = S.nodes)
    (keeps : KeepsInputs S v w) (y : String) : contentIn (evalAll σ w T) y = contentIn (evalAll σ v S) y := by
  by_cases known : ∃ n ∈ S.nodes, n.name = y
  · obtain ⟨n, mem, rfl⟩ := known
    rw [content_sub w hS hT (fun _ mem => nodes ▸ mem) n mem, keeps n mem]
  · have none_ : ∀ {U : State σ} {u : SValuation}, U.nodes = S.nodes → contentIn (evalAll σ u U) y = none := by
      intro U u same
      cases content : contentIn (evalAll σ u U) y with
      | none => rfl
      | some _ =>
        obtain ⟨n, mem, eq⟩ := node_of_content content
        exact absurd ⟨n, same ▸ mem, eq⟩ known
    rw [none_ nodes, none_ rfl]

/-- Slots that hold what they are to hold still do, where neither the store nor a
name's content changed. -/
theorem slots_kept (hS : S.WellFormed = true) (hT : T.WellFormed = true) (nodes : T.nodes = S.nodes)
    (aliases : T.aliases = S.aliases) (keeps : KeepsInputs S v w) (store : b.store = a.store) {act : ActId}
    {xs ys : List (String × String × Option (Nat × Nat))} (fewer : ∀ q ∈ ys, q ∈ xs)
    (agree : slotsAgree σ S v a act xs = true) : slotsAgree σ T w b act ys = true := by
  have content := content_same hS hT nodes keeps
  have canon : ∀ x, T.canon x = S.canon x := fun x => by
    unfold State.canon
    rw [aliases]
  have value : ∀ x, contentValue (evalAll σ w T) x = contentValue (evalAll σ v S) x := fun x => by
    unfold contentValue
    rw [content]
  unfold slotsAgree at agree ⊢
  rw [List.all_eq_true] at agree ⊢
  rintro ⟨slot, x, part⟩ mem
  have one := agree _ (fewer _ mem)
  dsimp only at one ⊢
  rw [store]
  have same : slotContent (evalAll σ w T) (T.canon x) part =
      slotContent (evalAll σ v S) (S.canon x) part := by
    rw [canon]
    cases part with
    | none => exact content _
    | some pair =>
      obtain ⟨i, n⟩ := pair
      rw [slotContent, slotContent, value]
  rw [same]
  exact one

end Leave

/-! ## The point an edge goes to -/

section Next

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

open DescribeProof.Formed in
/-- An edge from where a strand stands that ends no activation is among the
function's. -/
theorem Here.lives (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) {e : SymEdge (R.setting src)}
    (he : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (exit : e.exit = none) :
    e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn := by
  obtain ⟨g, hg, named, t0, stands, e0, he0, at_⟩ := point_edge accepts reads h.caller h.state
  have same : g = fn := same_of_nodup_map reads.functionKeys g hg fn h.mem (named.symm.trans h.named)
  subst same
  have same : t0 = s0 := Option.some.inj (stands.symm.trans h.stands)
  subst same
  obtain ⟨mem, live⟩ : e0 ∈ (fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) ∧
      (reachable (entryOf g) (fnEdges (R.params src) (R.stateParams src) (R.source src) g).2).contains e0.src := by
    rcases he0 with h | h <;>
    · obtain ⟨mem, live⟩ := List.mem_filter.1 h
      rw [fnEdges_eq] at mem
      exact ⟨(List.mem_filter.1 mem).1, live⟩
  obtain ⟨pt, hpt, here⟩ := List.mem_flatMap.1 mem
  have own : e0.src = pt := ((symEdges_fine _ _ _).2.1 e0 here).1
  have from_ : e.src = f.point := ((symEdges_fine _ _ _).2.1 e he).1
  have all : e ∈ (fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) :=
    List.mem_flatMap.2 ⟨pt, hpt, by rw [← own, at_]; exact he⟩
  refine List.mem_filter.2 ⟨?_, by rw [from_, ← at_]; exact live⟩
  rw [fnEdges_eq]
  exact List.mem_filter.2 ⟨all, by simp [exit]⟩

open DescribeProof.Formed in
/-- The point an edge goes to from where a strand stands has a state. -/
theorem Here.goes_on (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) {e : SymEdge (R.setting src)}
    (he : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (exit : e.exit = none) :
    ∃ T, R.stateAt src (SPt.of e.dst) = some T := by
  have lives := h.lives accepts reads he exit
  obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads fn h.mem
  obtain ⟨x, hx, eq⟩ := buildFn_arrivals _ _ _ fn settled entry e lives
  exact entered_stated R src accepts (m := e.dst) (.inr (List.mem_map.2 ⟨x, by
    rw [symbolic_arrivals]
    exact List.mem_flatMap.2 ⟨fn, h.mem, arrivals ▸ hx⟩, by rw [eq]⟩))

open DescribeProof.Formed in
/-- A point with a state has an edge. -/
theorem stated_edges (accepts : R.Accepts src) (reads : R.Reads src) (mem : fn ∈ (R.source src).fns) {p : SourcePt}
    (caller : p.caller = none) (named : p.fn = fn.name) (stands : stmtAt fn.body p.pos = some s0)
    {T : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some T) :
    symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn p ≠ [] := by
  obtain ⟨g, hg, named', t0, _, e, he, at_⟩ := point_edge accepts reads caller state
  have same : g = fn := same_of_nodup_map reads.functionKeys g hg fn mem (named'.symm.trans named)
  subst same
  have all : e ∈ (fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) := by
    rcases he with he | he <;>
    · have mem := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at mem
      exact (List.mem_filter.1 mem).1
  have own := (edge_at _ _ _ g all).1
  rw [at_] at own
  exact List.ne_nil_of_mem own

end Next

/-! ## Rows that begin by taking no value -/

/-- The row does not begin by reading or consuming a place. -/
def Unread {P : Type} : Row P → Prop
  | .read .. | .consume .. => False
  | _ => True

theorem unread_edge {Q : Type} {mk : SourcePt → List Passed → Q} {prm : RowParams} {info : PosLookup} {fn : SourceFn}
    {act : ActId} {pos : SPos} {phase : Nat} {established own : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} :
    Unread (edge mk prm info fn act pos phase established target first own) := by
  unfold edge
  split
  · exact True.intro
  · dsimp only
    split <;> exact True.intro

section After

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 : Tree}

theorem early7 : (leavePhase 0 ≤ 7) = False := eq_false (by decide)

theorem early12 : (leavePhase 0 ≤ 12) = False := eq_false (by decide)

/-- At the phases about a completion the row and the edges are those of one
statement, the point's own or, where that moves a part, the one over what its
first row holds. -/
theorem late_stands (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0)
    (late : pt.phase = 7 ∨ pt.phase = 8 ∨ pt.phase = 12 ∨ pt.phase = 13) :
    ∃ (pi : PosInfo) (rd : ActReads σ) (fuel : Nat), (s0.stmt.prod = "atomic_stmt" → pi.stmt = s0.stmt) ∧
      symEdgesOf prm sp src fn pt = stmtEdges prm sp src fn pt pi.stmt rd fuel ∧
      ∀ act, sourceRowOf prm src posInfo pt act = stmtRow (fun q _ => q) prm src posInfo pt act fn pi := by
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  have listed : ∀ name, listStage? prm src name s0.stmt pt.phase = none := by
    intro name
    rcases late with h | h | h | h <;> simp [listStage?, h]
  have first : ¬ pt.phase = 0 := by omega
  have second : ¬ pt.phase = afterPartMove := by
    show ¬ pt.phase = 11
    omega
  have named : pt.fn = fn.name := (by simpa using List.find?_some fn_ : fn.name = pt.fn).symm
  cases moved : statementMove? prm src fn.name (scopeAt fn pt.pos) s0.stmt with
  | none =>
    have srcMove := moved
    rw [← named] at srcMove
    refine ⟨pi, actReads prm sp src fn pt, s0.stmt.tokens.length * 4 + 8, fun _ => stmt, ?_, fun act => ?_⟩
    · unfold symEdgesOf
      simp only [stands, listed, moved, stmt]
      rfl
    · unfold sourceRowOf sourceRowWith
      simp only [caller, fn_, info, stmt, scope, listed, srcMove]
  | some mv =>
    have srcMove := moved
    rw [← named] at srcMove
    have zero : (pt.phase == 0) = false := beq_eq_false_iff_ne.2 first
    have after : (pt.phase == afterPartMove) = false := beq_eq_false_iff_ne.2 second
    refine ⟨{ pi with stmt := mv.stmt, scope := mv.names pt.pos ++ pi.scope },
      { actReads prm sp src fn pt with
        names := mv.names pt.pos ++ scopeAt fn pt.pos
        exprTy := fun e => sp.exprTy fn pt.pos (mv.written e) },
      s0.stmt.tokens.length * 4 + 8, fun atomic => ?_, ?_, fun act => ?_⟩
    · rw [statementMove_none (Opening.whole_atomic atomic)] at moved
      cases moved
    · unfold symEdgesOf
      simp only [stands, listed, moved, zero, after, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold sourceRowOf sourceRowWith
      simp only [caller, fn_, info, stmt, scope, listed, srcMove, first, second, ↓reduceIte]
      have plain : ({ fn := pt.fn, pos := pt.pos, phase := pt.phase } : SourcePt) = pt := by
        cases pt with
        | mk name pos phase from_ =>
          obtain rfl : from_ = none := caller
          rfl
      rw [plain]

/-- The statements that go on once an atomic statement they leave completed. -/
def Resumes (s : Tree) : Prop :=
  s.prod = "return_stmt" ∨ s.prod = "let_stmt" ∨ s.prod = "give_stmt" ∨ s.prod = "break_stmt" ∨ s.prod = "continue_stmt"

/-- A statement read by its test, where it has one, is of the kind it is read as
where that is no test's. -/
theorem tested_kind {s : Tree} {k : String} (noIf : k ≠ "if_stmt") (noMatch : k ≠ "match_stmt")
    (eq : (testKind? s).getD s.prod = k) : s.prod = k := by
  cases test : testKind? s with
  | none =>
    rw [test] at eq
    exact eq
  | some t =>
    rw [test] at eq
    have eq : t = k := eq
    have tests : t = "if_stmt" ∨ t = "match_stmt" := by
      unfold testKind? at test
      split at test <;> cases test <;> simp
    rcases tests with is | is
    · exact absurd (eq.symm.trans is) noIf
    · exact absurd (eq.symm.trans is) noMatch

/-- Only these have an edge at the phase after the completion. -/
theorem resumes_of_edge {s : Tree} {rd : ActReads σ} {fuel : Nat} (phase : pt.phase = 13)
    (some_ : stmtEdges prm sp src fn pt s rd fuel ≠ []) : Resumes s := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase
  have early : (leavePhase 0 ≤ ph) = False := by
    rw [phase]
    exact DescribeProof.Formed.early13
  simp only [stmtEdges, early, ↓reduceIte] at some_
  split at some_ <;> first
    | (exact absurd phase (by decide))
    | (exact absurd rfl some_)
    | (exact .inl (tested_kind (by decide) (by decide) (by assumption)))
    | (exact .inr (.inl (tested_kind (by decide) (by decide) (by assumption))))
    | (exact .inr (.inr (.inl (tested_kind (by decide) (by decide) (by assumption)))))
    | (exact .inr (.inr (.inr (.inl (tested_kind (by decide) (by decide) (by assumption))))))
    | (exact .inr (.inr (.inr (.inr (tested_kind (by decide) (by decide) (by assumption))))))

/-- Their rows there take no value the statement kept. -/
theorem resumes_unread {pi : PosInfo} {act : ActId} (phase : pt.phase = 13) (kind : Resumes pi.stmt) :
    Unread (stmtRow (fun q _ => q) prm src posInfo pt act fn pi) := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 13 := phase
  rcases kind with kind | kind | kind | kind | kind <;>
      simp only [stmtRow, DescribeProof.Formed.early13, kind, ↓reduceIte] <;>
    (repeat' split) <;> first
      | exact True.intro
      | exact unread_edge
      | (exact absurd rfl (by assumption))

/-- The row at the point a completion goes to takes no value a statement kept. -/
theorem unread_row {act : ActId} (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 13)
    (some_ : symEdgesOf prm sp src fn pt ≠ []) : Unread (sourceRowOf prm src posInfo pt act) := by
  obtain ⟨pi, rd, fuel, _, edges, row⟩ := late_stands (prm := prm) (sp := sp) caller fn_ stands
    (.inr (.inr (.inr phase)))
  rw [edges] at some_
  rw [row act]
  exact resumes_unread phase (resumes_of_edge phase some_)

/-- So the hidden slots it asks for are those of the point of the completion. -/
theorem slots_after {c : SrcCode σ} {row : Row SourcePt} {ctl : Control SourcePt} {act : ActId} (unread : Unread row)
    {name : String} {pos : SPos} {caller : Option SiteCaller} :
    hiddenSlots prm sp src c row ⟨name, pos, 13, caller⟩ act =
      hiddenSlots prm sp src c (.finish ctl) ⟨name, pos, 12, caller⟩ act := by
  cases row <;> first
    | exact unread.elim
    | rfl

/-- The point after a block's end asks for none. -/
theorem slots_past {c : SrcCode σ} {row : Row SourcePt} {act : ActId} (unread : Unread row)
    (fn_ : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (kind : s0.stmt.prod = "atomic_stmt") (phase : pt.phase = 8) : hiddenSlots prm sp src c row pt act = [] := by
  cases row <;> first
    | exact unread.elim
    | simp [hiddenSlots, fn_, stands, kind, phase]

end After

/-- Away from run entries, loop headers and run exits the source's first
access is also the first access in the code. -/
theorem unread_coded {R : Reader} {src : SourceProgram} {pt : SourcePt} {act : ActId} (caller : pt.caller = none)
    (phase : pt.phase ≠ 0 ∧ pt.phase ≠ 2 ∧ pt.phase ≠ runLeavePhase ∧ pt.phase ≠ loopLaunchPhase)
    (row : Unread (sourceRowOf (R.params src) (R.source src) posInfo pt act)) :
    Unread (Code.rowAt (R.code src) pt act) := by
  show Unread ((R.code src).rowAt pt act)
  cases site : (R.code src).siteAt pt with
  | none =>
    simp only [SiteCode.rowAt, site, caller]
    unfold SiteCode.plainRow
    split
    · exact row
    · have head : (pt.phase == 2) = false := beq_eq_false_iff_ne.2 phase.2.1
      have leave : (pt.phase == runLeavePhase) = false := beq_eq_false_iff_ne.2 phase.2.2.1
      have resume : (pt.phase == loopLaunchPhase) = false := beq_eq_false_iff_ne.2 phase.2.2.2
      simp only [head, leave, resume, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact row
  | some z =>
    have form : z.form = .run := by
      have at_ := List.find?_some site
      cases kind : z.form <;> simp [kind, caller] at at_ ⊢
    exact absurd (SiteCode.siteAt_run site form) phase.1

/-! ## The edges of a completion -/

section Made

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s0 : Tree}

/-- The one edge of a completion, to the phase `next` of its statement. -/
def completing (name : String) (pos : SPos) (phase next : Nat) (caller : Option SiteCaller) (acts : List (Act σ)) :
    SymEdge σ :=
  { src := ⟨name, pos, phase, caller⟩, k := 0, dst := { fn := name, pos, phase := next }, passed := [], acts,
    owns := [] }

theorem mkEdge_completing {phase next : Nat} {acts : List (Act σ)} (stands : stmtAt fn.body pos = some s0)
    (quiet : leavingRootsBy posInfo fn pos phase pos next [] = []) :
    mkEdge (σ := σ) fn ⟨name, pos, phase, caller⟩ [] 0 (some ((pos, next), [])) acts none [] =
      [completing name pos phase next caller acts] := by
  have stays : throughCompletion fn.body pos phase ((pos, next), []) = ((pos, next), []) := by
    simp [throughCompletion, DescribeProof.Formed.own_stays stands next]
  unfold mkEdge completing
  simp only [Option.map_some, stays, Option.toList_some, List.map_cons, List.map_nil, quiet, List.append_nil]

theorem quiet_leaving : leavingRootsBy posInfo fn pos 12 pos 13 [] = [] := by
  simp [leavingRootsBy]

theorem quiet_ending (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "atomic_stmt") :
    leavingRootsBy posInfo fn pos 7 pos 8 [] = [] := by
  obtain ⟨pi, info, stmt, _⟩ := position_info (pt := ⟨fn.name, pos, 7, none⟩) stands
  have info : posInfo fn pos = some pi := info
  have scope7 : pointScopeBy posInfo fn pos 7 = pi.header := by simp [pointScopeBy, info, leavePhase]
  have scope8 : pointScopeBy posInfo fn pos 8 = pi.header := by simp [pointScopeBy, info, leavePhase]
  simp [leavingRootsBy, info, scope7, scope8, leavePhase, stmt, valueForm?, kind]

/-- What the edge of a statement that leaves a block is, where it has one: the roots
of the statement it leaves go out of scope. -/
theorem leaving_edges {s : Tree} {rd : ActReads σ} {fuel : Nat} (stands : stmtAt fn.body pos = some s0)
    (some_ : stmtEdges prm sp src fn ⟨name, pos, 12, caller⟩ s rd fuel ≠ []) :
    ∃ c t, atomicAround fn.body pos = some c ∧ stmtAt fn.body c = some t ∧
      stmtEdges prm sp src fn ⟨name, pos, 12, caller⟩ s rd fuel =
        [completing name pos 12 13 caller ((atomicBindings t.stmt c).map fun b => .leave (referentName b.2))] := by
  cases around : atomicAround fn.body pos with
  | none => simp [stmtEdges, early12, around] at some_
  | some c =>
    cases at_ : stmtAt fn.body c with
    | none => simp [stmtEdges, early12, around, at_] at some_
    | some t =>
      refine ⟨c, t, rfl, at_, ?_⟩
      revert some_
      simp only [stmtEdges, early12, ↓reduceIte, around, Option.bind_some, at_, Option.map_some]
      cases atomicBindings t.stmt c with
      | nil => exact fun some_ => absurd rfl some_
      | cons b bs => exact fun _ => mkEdge_completing stands quiet_leaving

/-- What the edge of a block's end is for the bindings its first row opened. -/
theorem ending_edges {s : Tree} {rd : ActReads σ} {fuel : Nat} (stands : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "atomic_stmt") (same : s = s0.stmt)
    (some_ : stmtEdges prm sp src fn ⟨name, pos, 7, caller⟩ s rd fuel ≠ []) :
    stmtEdges prm sp src fn ⟨name, pos, 7, caller⟩ s rd fuel =
      [completing name pos 7 8 caller ((atomicBindings s0.stmt pos).map fun b => .leave (referentName b.2))] := by
  subst same
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  revert some_
  simp only [stmtEdges, early7, test, kind, Option.getD_none, ↓reduceIte]
  cases atomicBindings s0.stmt pos with
  | nil => exact fun some_ => absurd rfl some_
  | cons b bs => exact fun _ => mkEdge_completing stands (quiet_ending stands kind)

/-- The acts of that edge, by the roots they let leave. -/
theorem leaves_named {s : Tree} {bs : List (String × ObjId)}
    (names : bs.map (·.1) = (atomicTargets s).map fun z => referentName (binderName z.1 (pos ++ [0]))) :
    ((atomicBindings s pos).map fun b => Act.leave (σ := σ) (referentName b.2)) = bs.map fun b => .leave b.1 := by
  have both := congrArg (List.map (Act.leave (σ := σ))) names
  rw [List.map_map, List.map_map] at both
  unfold atomicBindings
  rw [List.map_map]
  exact both.symm

end Made

/-! ## The completion -/

section Completion

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand st1 : Strand SourcePt} {e : SymEdge (R.setting src)} {fn : SourceFn} {s0 : Tree} {n : SourcePt}

/-- A strand that completes the statement on the objects whose states the roots of
`bs` stand for took the edge by which those roots leave. `formal` says that no such
root is a reference parameter's referent. -/
theorem completed_edge {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (validity : ReadsTrace (R.setting src) (R.history src)) (others : OthersKeep R src env m prior)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    {bs : List (String × ObjId)} (some_ : bs ≠ []) (formal : ∀ b ∈ bs, st0.formal? b.1 = none)
    (refers : ∀ b ∈ bs, ∃ x, b.1 = referentName x) (named : ∀ i, i ∈ strand.holding ↔ i ∈ bs.map (·.2))
    (place : ∀ b ∈ bs, (R.reading src m prior s f).place b.1 = some ⟨.state b.2, []⟩)
    (row : Code.rowAt (R.code src) f.point f.act = .finish (.atomicEnd n))
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (acts : e.acts = bs.map fun b => .leave b.1) (dst : e.dst = n) (passed : e.passed = []) (noCall : e.call = none)
    (noExit : e.exit = none) (caller : n.caller = none)
    (slots : ∀ q ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) n f.act) n f.readAct, q ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  have noState : e.opens = [] := by
    unfold SymEdge.opens
    rw [acts, List.filterMap_eq_nil_iff]
    intro a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl
  obtain ⟨run, callers, frames⟩ := ready_running reach H.ready H.at_
  have mine : f.readAct.1 = s := by
    rw [H.own]
    exact (ExitHistory.frame_ids (h.runsAt free reach).source run.2.1 (List.mem_of_find?_eq_some H.at_) f
      (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id H.at_)
  obtain ⟨acts', begins, _, transfer⟩ := (H.listed h.accepts h.reads).2.1 e edge_
  obtain ⟨after, prefixEq⟩ := begins.2 passed
  rw [prefixEq, acts] at transfer
  have formed := H.formed _ transfer
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok m.store [] (.atomicEnd n) := by
    rw [row]
    rfl
  have logged := row_logged (h.runsAt free reach) H.ready H.at_ ran
  have refs : RefsLast st0 f.readAct (m.emit s (([] : List RowEvent).map RowEvent.toEvKind)).trace
      (R.reading src m prior s f) := by
    intro r mem q at_ held there refers
    obtain rfl := others.placed s f H.ready st0 H.state r mem q at_ (.inr ⟨held, there, refers⟩)
    refine ⟨rfl, fun _ => ?_⟩
    have there : m.store.get? (.binding f.readAct r.1) = some held := there
    have look : m.store.root? (.binding f.readAct r.1) = some held := by
      simpa [Store.get?, Place.binding] using there
    cases targets : held.targets with
    | none =>
      rw [targets] at refers
      cases refers
    | some ts =>
      obtain ⟨i, _, last, _⟩ := logged _ held ts look targets
      rw [afterRow_events] at last
      exact ⟨i, last⟩
  have valid := (Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) validity).valid
  obtain ⟨a1, out, taken, stored, after, keeps⟩ := completed_taken h free reach validity H.ready H.at_ H.along
    (fun _ => rfl) valid refs mine named place ran step
  have taken : ObjectTaken R src m prior s f st0 inputs m1 n (bs.map fun b => .leave b.1) a1 out := taken
  have wf : (st0.applyAll (bs.map fun b => .leave b.1)).WellFormed = true :=
    acts_wellFormed h.laws H.wellFormed formed.1
  have keeps : ∀ v, out v → ∃ v0, inputs v0 ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v0 ∧
      KeepsInputs st0 v0 v := fun v admitted => (keeps v admitted).resolve_left fun no => some_ no.1
  obtain ⟨nodes, aliases⟩ := Formed.leaves_state (gone := bs.map fun b => .leave b.1) (fun x mem => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨b.1, rfl⟩) st0
  refine object_edge (gone := []) (List.append_nil _).symm (by rw [acts]; exact taken) (fun some_ => absurd rfl some_)
    (fun _ mem => absurd mem List.not_mem_nil) validity
    (no_start H.at_ ran (fun _ _ _ _ _ is => nomatch is) _) H.fn_ edge_ noCall noExit
    noState H.started (fun root mem pos there => ?_) (fun v admitted covers => ?_) dst
    (((SourcePt.reading_plain caller).1 f.act).trans H.own.symm) (fun v admitted _ => ?_) found on
  · rw [acts] at mem
    obtain ⟨b, inside, eq⟩ := List.mem_map.1 mem
    obtain rfl := Act.leave.inj eq
    have own := rootsBefore_own (params_own h.reads H.mem) pos _ there
    obtain ⟨x, eq⟩ := refers b inside
    rw [eq] at own
    exact nomatch (referentBinding_referentName _).symm.trans own.1
  · rw [acts] at covers ⊢
    obtain ⟨v0, holds0, covers0, same⟩ := keeps v admitted
    exact follows_kept H.wellFormed wf (leaves_formals bs formal) same stored (H.follows st0 H.state v0 holds0 covers0)
      covers
  · rw [acts]
    obtain ⟨v0, holds0, covers0, same⟩ := keeps v admitted
    exact slots_kept H.wellFormed wf nodes aliases same after slots (H.slots st0 H.state v0 holds0 covers0)

open Began AtomicInside in
/-- A block's end, and the completion on an edge that leaves a block, took the
edge of their point. -/
theorem completion_goes {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src entryStart received) env)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (_described : R.Described src env entryStart (m :: prior)) (others : OthersKeep R src env m prior)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (phase : (f.point.phase = 7 ∧ s0.stmt.prod = "atomic_stmt") ∨ f.point.phase = 12) {t : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∃ n, c = .atomicEnd n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  have reach := newest_reached so.execution
  have code : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act := by
    exact H.later (by omega) (by omega)
  have some_ := (H.listed h.accepts h.reads).1
  obtain ⟨pi, rd, fuel, whole, edges, row⟩ := late_stands (prm := R.params src) (sp := R.stateParams src) H.caller
    H.fn_ H.stands (by rcases phase with ⟨h, _⟩ | h <;> simp [h])
  have row := code.trans (row f.act)
  have ends : ∀ {n}, Code.rowAt (R.code src) f.point f.act = .finish (.atomicEnd n) → ∃ n, c = .atomicEnd n := by
    intro n eq
    rw [eq] at ran
    exact ⟨n, (RowResult.ok.inj ran).2.2.symm⟩
  rcases phase with ⟨phase, kind⟩ | phase
  · obtain ⟨name, pos, eq⟩ : ∃ name pos, f.point = ⟨name, pos, 7, none⟩ := ⟨f.point.fn, f.point.pos, by
      rw [← phase, ← H.caller]⟩
    have stands : stmtAt fn.body pos = some s0 := by simpa [eq] using H.stands
    have fn_ : (R.source src).fn? name = some fn := by simpa [eq] using H.fn_
    have named : name = fn.name := by simpa [eq] using H.named
    rw [edges, eq] at some_
    have one := ending_edges stands kind (whole kind) some_
    have atomic : DescribeProof.AtomicPoints.AtomicAt fn.body f.point.pos := by
      unfold DescribeProof.AtomicPoints.AtomicAt DescribeProof.Formed.prodAt
      rw [H.stands, Option.map_some, kind]
    obtain ⟨bs, nonempty, names, refers, held, place⟩ := held_named h covered free so H.ready H.at_ H.fn_ H.mem H.named
      ⟨by rw [phase]; rfl, .inr ⟨rfl, phase, atomic⟩⟩ H.stands kind (.inr ⟨rfl, .inl phase⟩)
    have pos_ : f.point.pos = pos := by rw [eq]
    rw [pos_] at names
    have mem : completing name pos 7 8 none ((atomicBindings s0.stmt pos).map fun b => .leave (referentName b.2)) ∈
        symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
      rw [edges, eq, one]
      exact List.mem_singleton.2 rfl
    have row : Code.rowAt (R.code src) f.point f.act = .finish (.atomicEnd { fn := name, pos, phase := 8 }) := by
      rw [row, eq]
      simp only [stmtRow, early7, whole kind, kind, ↓reduceIte]
    refine ⟨ends row, completed_edge h free reach validity others H nonempty
      (fun b inside => by
        obtain ⟨x, eq⟩ := refers b inside
        rw [eq]
        exact DescribeProof.ObjectRoots.own_state h.accepts h.reads h.laws H.state _ x)
      (fun b inside => (refers b inside).imp' _ fun _ eq => eq) held place row mem (leaves_named names)
      rfl rfl rfl rfl rfl ?_ step found on⟩
    have unread : Unread (Code.rowAt (R.code src) { fn := name, pos, phase := 8 } f.act) := by
      refine unread_coded rfl (by simp [runLeavePhase, loopLaunchPhase]) ?_
      obtain ⟨pi, _, _, whole, _, row⟩ := late_stands (prm := R.params src) (sp := R.stateParams src)
        (pt := { fn := name, pos, phase := 8 }) rfl fn_ stands (.inr (.inl rfl))
      rw [row f.act]
      simp only [stmtRow, DescribeProof.Formed.early8, whole kind, kind, ↓reduceIte]
      exact unread_edge
    rw [slots_past (pt := { fn := name, pos, phase := 8 }) unread fn_ stands kind rfl]
    exact fun _ mem => absurd mem List.not_mem_nil
  · obtain ⟨name, pos, eq⟩ : ∃ name pos, f.point = ⟨name, pos, 12, none⟩ := ⟨f.point.fn, f.point.pos, by
      rw [← phase, ← H.caller]⟩
    have stands : stmtAt fn.body pos = some s0 := by simpa [eq] using H.stands
    have fn_ : (R.source src).fn? name = some fn := by simpa [eq] using H.fn_
    have named : name = fn.name := by simpa [eq] using H.named
    rw [edges, eq] at some_
    obtain ⟨z, t0, around, at_, edgeOf⟩ := leaving_edges stands some_
    obtain ⟨atomic, under⟩ := DescribeProof.Formed.around_under stands around
    have kind : t0.stmt.prod = "atomic_stmt" := by
      unfold DescribeProof.Formed.prodAt at atomic
      rw [at_, Option.map_some] at atomic
      exact Option.some.inj atomic
    have around' : atomicAround fn.body f.point.pos = some z := by
      rw [eq]
      exact around
    obtain ⟨bs, nonempty, names, refers, held, place⟩ := held_named h covered free so H.ready H.at_ H.fn_ H.mem H.named
      ⟨by rw [phase]; rfl, .inl (DescribeProof.AtomicPoints.around_of around')⟩ at_ kind (.inl (by rw [eq]; exact under))
    have mem : completing name pos 12 13 none ((atomicBindings t0.stmt z).map fun b => .leave (referentName b.2)) ∈
        symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
      rw [edges, eq, edgeOf]
      exact List.mem_singleton.2 rfl
    have row : Code.rowAt (R.code src) f.point f.act = .finish (.atomicEnd { fn := name, pos, phase := 13 }) := by
      rw [row, eq]
      simp only [stmtRow, early12, ↓reduceIte]
    obtain ⟨T, state⟩ := H.goes_on h.accepts h.reads mem rfl
    have unread : Unread (Code.rowAt (R.code src) { fn := name, pos, phase := 13 } f.act) :=
      unread_coded rfl (by simp [runLeavePhase, loopLaunchPhase]) (unread_row (sp := R.stateParams src) rfl fn_ stands rfl
        (stated_edges h.accepts h.reads H.mem rfl named stands state))
    refine ⟨ends row, completed_edge h free reach validity others H nonempty
      (fun b inside => by
        obtain ⟨x, eq⟩ := refers b inside
        rw [eq]
        exact DescribeProof.ObjectRoots.own_state h.accepts h.reads h.laws H.state _ x)
      (fun b inside => (refers b inside).imp' _ fun _ eq => eq) held place row mem (leaves_named names)
      rfl rfl rfl rfl rfl ?_ step found on⟩
    rw [row, eq, slots_after (ctl := .atomicEnd { fn := name, pos, phase := 13 }) unread]
    exact fun _ mem => mem

end Completion

end FormsProof

end Kernel
