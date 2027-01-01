module

public import Whitefoot.StatementCover
public import Whitefoot.SiteLaunches

/-!
# The accesses of the functions a member calls, statement by statement (PAR-4)

`StatementsCovered` takes a call of a member for one statement: the callee's
accesses are within the effect row its declaration states. [PAR-4] asks more of a
callee that accumulates a cell through a reference parameter: which of the
callee's own statements touches the cell. `CalleeStatementsCovered` says it, with
the definitions of `StatementCover.lean`: each access made while an activation
stands that the member began, by its own call or through another function, is of
storage of that activation or of one it began, an external immutable read, of a mutable place its results go to, or
is covered by one that the reading tells of the statement that activation is
executing. While it waits for a call, that statement is the call. So an access of
`add` that `forward` called is covered once by the statement of `add` and once by
`forward`'s call.

The operand beside the present value of a cell in such a statement is told apart,
as `OperandCovers` tells a member's (`CalleeOperandCovers`), where the cell is what
one of the function's reference parameters leads to.

A place of a callee's statement is read by the storage before the step that ran
the statement's row (`Begun`), not by the storage at the member's launch, where
the activation has no storage yet and an element the callee appends does not
exist. So a call that changes what a subscript of its own arguments reads still
stands for the places it passed.

`CalleeStatementsCovered` remains open for #2345 using #2347, #2367 and #2368.
`calleeCovers_of_test` proves one step's cover from an evaluated test.
-/

@[expose] public section


namespace Kernel

/-- Storage of activation `a` or of one it began: a binding of an activation
that its strand began no sooner or that a strand started under it began. Of an
object only the strand is known. -/
def ActId.holds (a : ActId) : Root → Bool
  | .binding (o, n) _ => (o == a.1 && a.2 ≤ n) || (o != a.1 && a.1.isPrefixOf o)
  | .state (o, _) | .frozen (o, _) | .word (o, _) => a.1.isPrefixOf o
  | .constant _ => false

/-- A statement begun: the point of its row, the machine before the step that
ran it, and the strand that took the step. -/
structure Begun where
  point : SourcePt
  machine : Machine SourcePt
  strand : StrandId

/-- The row of activation `a` that a strand runs next, as a statement begun. -/
def Machine.beginning? (y : StrandId) (a : ActId) (m : Machine SourcePt) (s : StrandId) : Option Begun :=
  (m.ownRow? y s a).map fun pt => { point := pt, machine := m, strand := s }

/-- The reading of a function's whole body, with no cell. -/
def SiteCode.calleeCtx? (c : SiteCode) (fn : String) : Option MemberCtx :=
  (c.base.source.fn? fn).map fun g => MemberCtx.of c.base.params c.base.source g [] (.statement [] [])

/-! ## The places of a callee's statement -/

/-- The value of an offset of a statement of activation `a`, where the statement
begun evaluates it: what the binding held that the running frame of the
activation, or of a member of a site inside it, names. -/
def Begun.offset (b : Begun) (_y : StrandId) (_a : ActId) : SiteOffset → Option Nat
  | .lit n => some n
  -- The whole body has no enclosing member's launch ledger. Stop at
  -- the known prefix for an offset held at a reference formation or header.
  | .captured .. | .header .. => none
  | .value r here =>
    if b.point.pos != here then none
    else
      (rowFrame? b.machine (.strand b.strand)).bind fun h => countIn b.machine.store h r

/-- Resolve only symbols the row can supply. A captured selector does not
have the value of the variable at the later use. -/
def Begun.symbol (b : Begun) (y : StrandId) (a : ActId) (q : SitePlace) : Sym → Option Nat
  | .at i => q.offsets[i]?.bind (b.offset y a)
  | .header .. => none

/-- Stop before the first step whose selector the row cannot supply.
Known steps, including any failing selection, are evaluated by concretize. -/
def Begun.knownPath (b : Begun) (y : StrandId) (a : ActId) (q : SitePlace) : RPlace String :=
  ⟨q.place.root, q.place.duringCall.steps.takeWhile fun step =>
    step.syms.all fun i => (b.symbol y a q i).isSome⟩

/-- The total valuation below never needs its default on a retained step. -/
theorem Begun.knownSymbol {b : Begun} {y : StrandId} {a : ActId} {q : SitePlace}
    {step : StepR String} {i : Sym} (kept : step ∈ (b.knownPath y a q).steps)
    (used : i ∈ step.syms) : (b.symbol y a q i).isSome = true := by
  let known := fun s : StepR String => s.syms.all fun j => (b.symbol y a q j).isSome
  suffices h : ∀ ss : List (StepR String), step ∈ ss.takeWhile known → known step = true from
    List.all_eq_true.mp (h q.place.duringCall.steps kept) i used
  intro ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.takeWhile_cons]
    split
    next yes =>
      intro mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact yes
      · exact ih rest
    next => simp

/-- Keep the base and ordered slots together until the final selection.
The entry belongs to the function even when a member evaluates its row. -/
def Begun.selection (b : Begun) (y : StrandId) (a : ActId) (q : SitePlace) : Option Sel :=
  concretize siteCells (fun i => (b.symbol y a q i).getD 0) b.machine.store a (b.knownPath y a q)

#print axioms Begun.knownSymbol

def Begun.stands (b : Begun) (y : StrandId) (a : ActId) (write : Bool) (q : SitePlace) : List Place :=
  match b.selection y a q with
  | none => []
  | some sel => sel.accessed write

theorem Begun.reached {b : Begun} {y : StrandId} {a : ActId} {write : Bool} {q : SitePlace} {z : Place}
    (h : z ∈ b.stands y a write q) : z ∈ b.stands y a false q := by
  cases write with
  | false => exact h
  | true =>
    unfold stands at *
    cases hsel : b.selection y a q with
    | none => simp [hsel] at h
    | some sel =>
      rw [hsel] at h
      exact Sel.places_reach (x := sel) h

/-- The locations of the numbers that reaching a place reads on its way, a
window's `head` and `cap` and a segment's bounds (`Loc.positionReads`), as places
of the reading. -/
def SitePlace.positionReads (q : SitePlace) : List SitePlace :=
  (q.loc.positionReads siteCells).filterMap fun
    | .path p => some { q with place := p }
    | _ => none

/-- How the places of a callee's statement are read at the statement begun: each
by what `Begun.stands` gives, and the numbers read on its way in the same
machine. -/
def Begun.reading (b : Begun) (y : StrandId) (a : ActId) : PlaceReading SitePlace :=
  { place := fun _ q z => z ∈ b.stands y a false q,
    words := fun _ q w => ∃ n ∈ q.positionReads, w ∈ b.stands y a false n,
    found := fun _ q z w => z ∈ b.stands y a false q ∧ ∃ n ∈ q.positionReads, w ∈ b.stands y a false n }

/-! ## The premise -/

/-- Outside the activation and those it began, an immutable access must
be a read. A mutable access must lie in a result destination or be
covered by the statement the activation is executing. -/
def CalleeAccessCovered (c : SiteCode) (m : Machine SourcePt) (y : StrandId) (f : Frame SourcePt)
    (now : Option Begun) (a : Access) : Prop :=
  f.act.holds (m.standsFor a.place).root = true ∨
    ExternalAccess (m.standsFor a.place).root a (
      (∃ d ∈ f.dests, (m.standsFor d).covers (m.standsFor a.place) = true) ∨
        ∃ b x, now = some b ∧ c.calleeCtx? b.point.fn = some x ∧
          ∃ u ∈ c.tells x b.point, u.Covers (b.reading y f.act) 0 (m.asCell a))

theorem CalleeAccessCovered.read {c m y f now a} (h : CalleeAccessCovered c m y f now a)
    (outside : f.act.holds (m.standsFor a.place).root = false)
    (imm : (m.standsFor a.place).root.immutableB = true) : a.writes = false :=
  (h.resolve_left (by simp [outside])).read imm

/-- Each access that the step from `m` to `m'` makes for member `y` is so. -/
def CalleeCovers (c : SiteCode) (m m' : Machine SourcePt) (y : StrandId) (f : Frame SourcePt)
    (now : Option Begun) : Prop :=
  ∀ (i : Nat) (e : Event) (a : Access), m.trace.size ≤ i → m'.trace[i]? = some e → e.kind = .access a →
    m'.objectReleaseAt i = false → y <+: e.origin → CalleeAccessCovered c m y f now a

/-- Where strand `s` runs next the row of a statement of activation `f` that
accumulates what the reference parameter `r` leads to, or keeps a result over it,
each access that evaluates the operand beside that value is of storage of the
activation, an external immutable read or told of the statement and not of that referent. -/
def CalleeOperandCovers (c : SiteCode) (m : Machine SourcePt) (y s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ (q : SourcePt) (g : SourceFn) (r : String) (t atom : Tree) (st : Strand SourcePt) (h : Frame SourcePt)
      (fs : List (Frame SourcePt)) (pi : PosInfo) (s' : Store) (evs : List RowEvent) (ctl : Control Held),
    m.ownRow? y s f.act = some q → c.base.source.fn? q.fn = some g → r ∈ g.refParams →
    (MemberCtx.body c.base.params c.base.source g r).stmt? q.pos = some t →
    atom ∈ (MemberCtx.body c.base.params c.base.source g r).operandsAt q.pos t →
    m.strand? s = some st → st.frames = h :: fs → posInfo g q.pos = some pi →
    execRow st.reach (c.operandRow q h.act pi atom) m.store [] = .ok s' evs ctl →
    OperandTold (MemberCtx.body c.base.params c.base.source g r)
      (Begun.reading { point := q, machine := m, strand := s } y f.act) 0 m
      (fun z => f.act.holds z = true) q.pos (RowEvent.accesses evs)

/-- Frame `f` is of a function of the source that member `y` began, by its own
call or through another function, and strand `s` runs under it. -/
def Machine.CalledBy (m : Machine SourcePt) (y s : StrandId) (f : Frame SourcePt) : Prop :=
  f ∈ m.memberLine y s ∧ f.act ≠ (y, 0) ∧ f.point.memberRole = false

/-- All called frames, in stack order. -/
def Machine.calledFrames (m : Machine SourcePt) (y s : StrandId) : List (Frame SourcePt) :=
  (m.memberLine y s).filter fun f => f.act != (y, 0) && !f.point.memberRole

theorem Machine.mem_calledFrames {m : Machine SourcePt} {y s : StrandId} {f : Frame SourcePt} :
    f ∈ m.calledFrames y s ↔ m.CalledBy y s f := by
  simp [calledFrames, CalledBy]

/-- The step and its accumulation operands meet `CalleeCovers` and
`CalleeOperandCovers` for each function called under the member.
`run` says it of members overlapped and in order, `alone` of a member that runs
alone from its launch and of each member it lies in, as `StatementsCovered` does.

Owner: #2345 using #2347, #2367 and #2368. -/
structure CalleeStatementsCovered (c : Started SiteCode) (env : Env) : Prop where
  run : ∀ (y : StrandId) (k : MemberKey) (m m' : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
      (now : StrandId → Option Begun),
    FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True) (Machine.start c) (fun _ => none) m now →
    ¬ Race m.trace → (y, k) ∈ m.members → m.CalledBy y s f → stepBy c env m s = some m' →
    CalleeCovers c.code m m' y f ((m.beginning? y f.act s).or (now s)) ∧ CalleeOperandCovers c.code m y s f
  alone : AfterRaceFree c env fun m => ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt)
      (f : Frame SourcePt) (now : StrandId → Option Begun),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    FollowedRuns c env (Machine.beginning? z f.act) (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : StrandId → Option Begun),
      FollowedRuns c env.solo (Machine.beginning? z f.act) (· = y) start now n at_ →
      n.CalledBy z y f → stepBy c env.solo n y = some n' →
      CalleeCovers c.code n n' z f ((n.beginning? z f.act y).or (at_ y)) ∧ CalleeOperandCovers c.code n z y f

/-! ## The coverage at one step -/

/-- `CalleeStatementsCovered` at the step of `src` from `u` to `m`, as
`StatementsCoveredAt` is for the members' own statements. -/
structure CalleeStatementsCoveredAt (c : Started SiteCode) (env : Env) (u m : Machine SourcePt)
    (src : StepSource) : Prop where
  run : ∀ s, src = .strand s → ∀ (y : StrandId) (k : MemberKey) (f : Frame SourcePt) (now : StrandId → Option Begun),
    FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True) (Machine.start c) (fun _ => none) u now →
    (y, k) ∈ u.members → u.CalledBy y s f →
    CalleeCovers c.code u m y f ((u.beginning? y f.act s).or (now s)) ∧ CalleeOperandCovers c.code u y s f
  alone : ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt) (f : Frame SourcePt)
      (now : StrandId → Option Begun),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    FollowedRuns c env (Machine.beginning? z f.act) (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : StrandId → Option Begun),
      FollowedRuns c env.solo (Machine.beginning? z f.act) (· = y) start now n at_ →
      n.CalledBy z y f → stepBy c env.solo n y = some n' →
      CalleeCovers c.code n n' z f ((n.beginning? z f.act y).or (at_ y)) ∧ CalleeOperandCovers c.code n z y f

/-- The coverage of every execution is that of each of its steps. -/
theorem callees_iff {c : Started SiteCode} {env : Env} :
    CalleeStatementsCovered c env ↔ EveryStep c env (CalleeStatementsCoveredAt c env) := by
  constructor
  · intro all u m src reach free step
    refine ⟨?_, all.alone u m src reach free step⟩
    rintro s rfl y k f now run member called
    exact all.run y k u m s f now run free member called step
  · intro each
    refine ⟨?_, fun u m src reach free step => (each u m src reach free step).alone⟩
    intro y k u m s f now run free member called step
    exact (each u m (.strand s) run.reaches free step).run s rfl y k f now run member called

/-! ## A test of one step -/

/-- Whether an access told, `u`, covers an access of place `p`, where a place of
the reading ranges over the selection `stands` gives. -/
def FootAccess.coversTest (u : FootAccess SitePlace) (stands : Bool → SitePlace → List Place) (a : Access) (p : Place) :
    Bool :=
  !u.own && (!a.writes || u.use.writes) && match u.place with
    | none => true
    | some q => (stands a.writes q).any (·.covers p) ||
        !a.writes && (u.use.cell?.isNone || (stands false q).any (fun _ => true)) &&
          q.positionReads.any fun n => (stands false n).any (·.covers p)

/-- Whether an access is as `CalleeAccessCovered` asks. -/
def calleeAccessCovered (c : SiteCode) (m : Machine SourcePt) (y : StrandId) (f : Frame SourcePt)
    (now : Option Begun) (a : Access) : Bool :=
  let p := m.standsFor a.place
  f.act.holds p.root || if p.root.immutableB then !a.writes else
    f.dests.any (fun d => (m.standsFor d).covers p) ||
    now.any fun b => (c.calleeCtx? b.point.fn).any fun x =>
      (c.tells x b.point).any fun u => u.coversTest (b.stands y f.act) a p

theorem covers_of_coversTest {u : FootAccess SitePlace} {b : Begun} {y : StrandId} {act : ActId}
    {m : Machine SourcePt} {a : Access} (h : u.coversTest (b.stands y act) a (m.standsFor a.place) = true) :
    u.Covers (b.reading y act) 0 (m.asCell a) := by
  simp only [FootAccess.coversTest, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨notOwn, wr⟩, place⟩ := h
  refine ⟨notOwn, fun writes => ?_, ?_⟩
  · have writes : a.writes = true := writes
    simpa [writes] using wr
  · cases named : u.place with
    | none => exact .inl rfl
    | some q =>
      simp only [named, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at place
      rcases place with at_ | ⟨⟨reads, cell⟩, word⟩
      · obtain ⟨z, stands, covers⟩ := List.any_eq_true.mp at_
        exact .inr (.inl ⟨q, z, rfl, Begun.reached stands, covers⟩)
      · obtain ⟨n, among, at_⟩ := List.any_eq_true.mp word
        obtain ⟨w, stands, covers⟩ := List.any_eq_true.mp at_
        refine .inr (.inr ⟨reads, q, w, rfl, ⟨n, among, stands⟩, covers, ?_⟩)
        refine cell.imp Option.isNone_iff_eq_none.mp fun some_ => ?_
        obtain ⟨z, mem, _⟩ := List.any_eq_true.mp some_
        exact ⟨z, mem, mem, n, among, stands⟩

theorem calleeAccessCovered_of_test {c : SiteCode} {m : Machine SourcePt} {y : StrandId} {f : Frame SourcePt}
    {now : Option Begun} {a : Access} (h : calleeAccessCovered c m y f now a = true) :
    CalleeAccessCovered c m y f now a := by
  simp only [calleeAccessCovered, Bool.or_eq_true] at h
  rcases h with own | ext
  · exact .inl own
  right
  unfold ExternalAccess
  split
  · rename_i imm
    simpa [imm] using ext
  rename_i writable
  rw [ite_eq_right writable] at ext
  rcases (Bool.or_eq_true _ _).mp ext with dest | told
  · exact .inl (List.any_eq_true.mp dest)
  · obtain ⟨b, begun, told⟩ := (Option.any_eq_true _ _).mp told
    obtain ⟨x, ctx, told⟩ := (Option.any_eq_true _ _).mp told
    obtain ⟨u, among, covers⟩ := List.any_eq_true.mp told
    exact .inr ⟨b, x, begun, ctx, u, among, covers_of_coversTest covers⟩

/-- Whether each access of the step from `m` to `m'` for member `y` passes. -/
def calleeCoversTest (c : SiteCode) (m m' : Machine SourcePt) (y : StrandId) (f : Frame SourcePt)
    (now : Option Begun) : Bool :=
  (memberStepAccesses m m' y).all (calleeAccessCovered c m y f now)

theorem calleeCovers_of_test {c : SiteCode} {m m' : Machine SourcePt} {y : StrandId} {f : Frame SourcePt}
    {now : Option Begun} (h : calleeCoversTest c m m' y f now = true) : CalleeCovers c m m' y f now :=
  fun _ _ a from_ there kind program inside =>
    calleeAccessCovered_of_test (List.all_eq_true.mp h a (mem_memberStepAccesses from_ there kind program inside))

/-- The separate evaluation can read a position word as well as the data.
Only a non-cell listing can justify such an operand. -/
def calleeOperandTest (x : MemberCtx) (stands : Bool → SitePlace → List Place)
    (m : Machine SourcePt) (own : Root → Bool) (p : SPos) (accs : List Access) : Bool :=
  accs.all fun a => own (m.standsFor a.place).root ||
    if (m.standsFor a.place).root.immutableB then !a.writes else
    (x.statementAccesses p).any fun u =>
      u.use.cell?.isNone && u.coversTest stands a (m.standsFor a.place)

theorem operand_of_calleeTest {x : MemberCtx} {b : Begun} {y : StrandId} {act : ActId}
    {m : Machine SourcePt} {own : Root → Bool} {p : SPos} {accs : List Access}
    (h : calleeOperandTest x (b.stands y act) m own p accs = true) :
    OperandTold x (b.reading y act) 0 m (fun r => own r = true) p accs := by
  intro a mem
  have one := List.all_eq_true.mp h a mem
  rcases (Bool.or_eq_true _ _).mp one with mine | ext
  · exact .inl mine
  right
  unfold ExternalAccess
  split
  · rename_i imm
    simpa [imm] using ext
  rename_i writable
  rw [ite_eq_right writable] at ext
  obtain ⟨u, among, ok⟩ := List.any_eq_true.mp ext
  obtain ⟨noCell, covered⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨u, among, Option.isNone_iff_eq_none.mp noCell, covers_of_coversTest covered⟩

/-- Whether the operands of the statement of activation `f` whose row strand `s`
runs next are as `CalleeOperandCovers` asks. -/
def calleeOperandCoversTest (c : SiteCode) (m : Machine SourcePt) (y s : StrandId) (f : Frame SourcePt) : Bool :=
  match m.ownRow? y s f.act, m.strand? s with
  | some q, some st =>
    match c.base.source.fn? q.fn, st.frames with
    | some g, h :: _ =>
      g.refParams.all fun r =>
        let x := MemberCtx.body c.base.params c.base.source g r
        match x.stmt? q.pos, posInfo g q.pos with
        | some t, some pi =>
          (x.operandsAt q.pos t).all fun atom =>
            match execRow st.reach (c.operandRow q h.act pi atom) m.store [] with
            | .ok _ evs _ =>
              calleeOperandTest x (Begun.stands { point := q, machine := m, strand := s } y f.act) m f.act.holds q.pos
                (RowEvent.accesses evs)
            | .stuck _ => true
        | _, _ => true
    | _, _ => true
  | _, _ => true

theorem calleeOperandCovers_of_test {c : SiteCode} {m : Machine SourcePt} {y s : StrandId} {f : Frame SourcePt}
    (h : calleeOperandCoversTest c m y s f = true) : CalleeOperandCovers c m y s f := by
  intro q g r t atom st top fs pi s' evs ctl own fn param stmt among strand frames info row
  simp only [calleeOperandCoversTest, own, strand, fn, frames] at h
  have one := List.all_eq_true.mp h r param
  simp only [stmt, info] at one
  have one := List.all_eq_true.mp one atom among
  simp only [row] at one
  exact operand_of_calleeTest one

end Kernel
