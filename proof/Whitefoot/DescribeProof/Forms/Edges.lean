import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.Forms.Stores

/-!
# A row that goes on by an edge (part L8, #2000)

A row ends by going to a point, with the roots that leave scope on the way
(`edge`), and the edge ends with the same roots leaving the state (`mkEdge`).
`Went` says that a row went on by one of the edges of its point: that edge's
acts up to those are taken, into a store that holds what the row's does and
with the validity of references the row's records leave. The roots that leave
can then be taken (`taken_leaves`). Its rule
`does_edge` ends the derivation of a form, and `does_goOn` that of one that
tests a value, whose row only chooses the point it goes on at. `AtRow` is what
a form is read by, and `jump_takes` the form of a row that only goes on.
-/

namespace Kernel

namespace FormsProof

/-- The roots that leave scope leave the state one by one. -/
theorem taken_leaves {σ : StateSetting} {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) :
    ∀ (roots : List String) (a : ArrivalAt σ) (st : State σ) (prior : SValuation → Prop),
      ∃ h out, ActsTaken σ st (roots.map Act.leave) a { a with history := h } prior out
  | [], a, st, prior => ⟨a.history, prior, .nil st a prior⟩
  | r :: roots, a, st, prior => by
    obtain ⟨h, one⟩ := taken_leave reads st r a prior
    obtain ⟨h', out, rest⟩ := taken_leaves reads roots { a with history := h } (st.applyAll [.leave r])
      (FromAct st (.leave r) a { a with history := h } prior)
    exact ⟨h', out, one.append rest⟩

theorem normalExit_apart : stuckOwner whyNormalExit ≠ some .operations := by decide +kernel

/-! ## The value an assignment displaces -/

/-- Two stores hold the same but for the temporary in which an assignment's row
keeps the value it displaces until it is released [WIN-4], which no act names. -/
abbrev Beside (act : ActId) (s t : Store) : Prop :=
  StrandLocal.SameOn (fun r => r ≠ .binding act displacedName) s t

/-! ## Where a test goes on -/

theorem through_twice (body : List Tree) (pos : SPos) (phase : Nat) (t : Arrival) :
    throughCompletion body pos phase (throughCompletion body pos phase t) = throughCompletion body pos phase t := by
  by_cases h : (phase != 13 && leavesAtomic body pos t.1.1 t.1.2) = true
  · have one : throughCompletion body pos phase t = ((pos, 12), []) := by
      unfold throughCompletion
      rw [ite_eq_left h]
    rw [one]
    unfold throughCompletion
    split <;> rfl
  · have one : throughCompletion body pos phase t = t := by
      unfold throughCompletion
      rw [ite_eq_right h]
    rw [one, one]

/-- Where a test's row goes on is where its edge arrives: the edge passes no
further completion of an atomic statement. -/
theorem target_through {fn : SourceFn} {pos : SPos} {stmt : Tree} {phase i : Nat} {established : List String}
    {target : Option Arrival} {q : Arrival} (stays : leavesAtomic fn.body pos pos (leavePhase i) = false)
    (h : testTarget posInfo fn pos phase established stmt i target = some q) :
    throughCompletion fn.body pos phase q = q := by
  unfold testTarget at h
  obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.1 h
  dsimp only at eq
  split at eq
  · rw [← eq]
    exact through_twice _ _ _ _
  · rw [← eq]
    simp [throughCompletion, stays]

/-- The row that has tested a value goes on at the point its edge goes to. -/
def goOn (P : SourcePt) (q : Option Arrival) : Row SourcePt :=
  match q with
  | some q => .finish (.goto { fn := P.fn, pos := q.1.1, phase := q.1.2 })
  | none => .outside whyNormalExit

section Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}

/-- The control goes on at `q`, releasing what leaves scope before. -/
def Leads (q : SourcePt) (c : Control SourcePt) : Prop :=
  c = .goto q ∨ ∃ ends rel, c = .scopeExit ends rel q

variable (R src m prior s f st0 inputs) in
/-- The row, which made the records `events`, went on by one of the edges `es`
that makes no call. The edge's acts up to the roots that leave scope at its end
are taken, the arrival they leave counts as valid exactly the references valid
after those records, and its store holds what the row's holds, but for the
value an assignment displaced. -/
def Went (es : List (SymEdge (R.setting src))) (t : Store) (events : List RowEvent) (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ Leads e.dst c ∧
    ∃ (made : List (Act (R.setting src))) (roots : List String) (a : ArrivalAt (R.setting src))
      (out : SValuation → Prop), e.acts = made ++ roots.map Act.leave ∧
      Along R src m prior s f st0 inputs made a out ∧ ValidAs m s f.readAct events (st0.applyAll made) a ∧
      Beside f.readAct a.store t

/-- The store of a row that went on by an edge agrees with what the edge's acts
leave, wherever the state after them reads, which is never the temporary of a
displaced value: the part of `Reader.EdgeTaken` that compares the two stores. -/
theorem Went.untouched (reads : ReadsTrace (R.setting src) (R.history src)) {es : List (SymEdge (R.setting src))}
    {t : Store} {events : List RowEvent} {c : Control SourcePt}
    (went : Went R src m prior s f st0 inputs es t events c) :
    ∃ e ∈ es, e.call = none ∧ Leads e.dst c ∧
      ∃ b out, ActsTaken (R.setting src) st0 e.acts (R.reading src m prior s f) b inputs out ∧
        ∀ v, (∀ q ∈ coverPlaces (R.setting src) (st0.applyAll e.acts) v b, q.root ≠ .binding f.readAct displacedName) →
          Untouched (R.setting src) (st0.applyAll e.acts) v b { b with store := t } := by
  obtain ⟨e, mem, call, leads, made, roots, a, mid, acts, along, _, beside⟩ := went
  obtain ⟨h, out, leaves⟩ := taken_leaves reads roots a (st0.applyAll made) mid
  let b : ArrivalAt (R.setting src) := { a with history := h }
  have beside : Beside f.readAct b.store t := beside
  refine ⟨e, mem, call, leads, b, out, by rw [acts]; exact along.taken.append leaves, fun v apart =>
    ⟨?_, fun _ _ _ _ => (beside.root _ fun same => by cases same).symm⟩⟩
  refine List.all_eq_true.2 fun q read => ?_
  show sameHeld (b.store.get? q) (t.get? q) = true
  have same : t.get? q = b.store.get? q := beside.get? q.path (apart q read)
  rw [same]
  cases b.store.get? q with
  | none => rfl
  | some h => cases h <;> simp [sameHeld, Held.same]

theorem does_edge {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {established : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} {first : List (Place × (Owned → List ObjId))}
    {acc : List RowEvent} (named : pt.fn = fn.name) (along : Along R src m prior s f st0 inputs done a held)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (beside : Beside f.readAct a.store t)
    (made : ∀ e ∈ mkEdge fn pt established k target done none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs es) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase established target first) t acc := by
  unfold edge
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    let e : SymEdge (R.setting src) :=
      { src := pt, k, dst := { fn := pt.fn, pos, phase }, passed,
        acts := done ++ (leavingRootsBy posInfo fn pt.pos pt.phase pos phase established).map Act.leave, owns }
    have mem : e ∈ es := by
      refine made e ?_
      unfold mkEdge
      rw [h]
      exact List.mem_singleton.2 rfl
    have went : ∀ c, Leads { fn := fn.name, pos, phase } c → Went R src m prior s f st0 inputs es t acc c := by
      intro c leads
      refine ⟨e, mem, rfl, ?_, done, leavingRootsBy posInfo fn pt.pos pt.phase pos phase established, a, held, rfl,
        along, valid, beside⟩
      show Leads { fn := pt.fn, pos, phase } c
      rw [named]
      exact leads
    dsimp only
    split
    · exact does_finish (went _ (.inl rfl))
    · exact does_finish (went _ (.inr ⟨_, _, rfl⟩))

/-- A test's row goes on by the edge it chose. -/
theorem does_goOn {r : StrandReach} {Site : Prop} {fn : SourceFn} {P : SourcePt} {stmt : Tree} {k i : Nat}
    {target : Option Arrival} {owns : List (String × String)} {es : List (SymEdge (R.setting src))}
    {acc : List RowEvent} (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (stays : leavesAtomic fn.body P.pos P.pos (leavePhase i) = false)
    (along : Along R src m prior s f st0 inputs done a held)
    (made : ∀ e ∈ mkEdge fn P [] k (testTarget posInfo fn P.pos P.phase [] stmt i target) done none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs es) Site
      (goOn P (testTarget posInfo fn P.pos P.phase [] stmt i target)) a.store acc := by
  cases h : testTarget posInfo fn P.pos P.phase [] stmt i target with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    have fixed := target_through stays h
    rw [h] at made
    let e : SymEdge (R.setting src) :=
      { src := P, k, dst := { fn := P.fn, pos, phase }, passed,
        acts := done ++ (leavingRootsBy posInfo fn P.pos P.phase pos phase []).map Act.leave, owns }
    refine does_finish ⟨e, made e ?_, rfl, .inl rfl, done, leavingRootsBy posInfo fn P.pos P.phase pos phase [], a,
      held, rfl, along, valid, .refl _⟩
    unfold mkEdge
    rw [Option.map_some, fixed]
    exact List.mem_singleton.2 rfl

variable (R src f st0) in
/-- The code has a transfer from the frame's point, whose acts begin as the
edge's do. -/
def EdgeListed (e : SymEdge (R.setting src)) : Prop :=
  ∃ acts, DescribeProof.Formed.Begins e acts ∧
    (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src)

/-- An edge of the point begins with the acts it was made of, none of which
lets a root leave. -/
theorem onEdge_of_made {fn : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {target : Option Arrival}
    {acts : List (Act (R.setting src))} {owns : List (String × String)}
    (listed : ∀ e ∈ mkEdge fn pt established k target acts none owns, EdgeListed R src f st0 e)
    (some_ : mkEdge fn pt established k target acts none owns ≠ [])
    (plain : DescribeProof.Formed.Plain acts) : OnEdge R src f st0 acts := by
  unfold mkEdge at listed some_
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none =>
    rw [h] at some_
    exact absurd rfl some_
  | some q =>
    rw [h] at listed
    obtain ⟨acts', begins, mem⟩ := listed _ (List.mem_singleton.2 rfl)
    obtain ⟨after, eq⟩ := begins.1 acts _ rfl plain
    exact ⟨after, eq ▸ mem⟩

/-! ## What a form is read by -/

section Forms

variable {strand : Strand SourcePt} {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)}
  {fuel : Nat} {written : Tree → Tree}

/-- What a row is read by that evaluates nothing of its statement's trees: the
strand's row at the point of its frame, and the edges of that point. -/
structure AtPoint (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (st0 : State (R.setting src)) (strand : Strand SourcePt) (fn : SourceFn)
    (pt : SourcePt) (pi : PosInfo) (rd : ActReads (R.setting src)) (fuel : Nat) : Prop where
  ready : Ready m s f
  at_ : m.strand? s = some strand
  fn_ : (R.source src).fn? f.point.fn = some fn
  plain : strand.reach.redirect = []
  named : pt.fn = fn.name
  scope : pi.scope = rd.names
  fuels : pi.fuel = fuel
  next : pi.next = followingWith fn.body pt.pos
  laws : StateLaws (R.setting src)
  wellFormed : st0.WellFormed = true
  formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
    st0.actsFormed acts = true
  listed : ∀ e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel,
    EdgeListed R src f st0 e
  some_ : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel ≠ []

/-- What a form is read by: besides, that its walks and its writes take their
acts, and that the trees of the statement `pi.stmt` are typed as those `written`
gives, which the source wrote. -/
structure AtRow (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src)) (strand : Strand SourcePt) (fn : SourceFn)
    (pt : SourcePt) (pi : PosInfo) (rd : ActReads (R.setting src)) (fuel : Nat) (written : Tree → Tree) : Prop
    extends AtPoint R src m s f st0 strand fn pt pi rd fuel where
  expressions : ExpressionsTake R src env m prior
  writes : WritesTake R src env m prior
  reads : (pi.stmt, rd, fuel, f.point.pos, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point

variable (R src m prior s f st0 inputs strand fn pt pi rd fuel) in
/-- The row of the statement goes on by an edge of its point, or it reached an
undefined site. It is the row in the activation the statement belongs to
(`Frame.readAct`), as `exprActs` names its bindings; a member's machine row has
the same operands (`SiteCode.member_row`). -/
abbrev Takes (t : Store) (acc : List RowEvent) : Prop :=
  Does strand.reach
    (Went R src m prior s f st0 inputs
      (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel))
    (R.SiteReached src)
    (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.readAct fn pi) t acc

variable (R src m prior s f st0 inputs strand fn pt pi) in
/-- The strand stands at the start of the statement's row, no act of an edge
taken yet. -/
structure Begun (acc : List RowEvent) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop where
  along : Along R src m prior s f st0 inputs [] a held
  stood : Stood R src m s f st0 strand
    (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.readAct fn pi) acc [] a

/-- A row that only goes on, by the one edge of its point, which has no acts
but the roots that leave. -/
theorem jump_takes (row : AtPoint R src m s f st0 strand fn pt pi rd fuel) {target : Option Arrival}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel =
      mkEdge fn pt [] 0 target [] none [])
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.readAct fn pi =
      edge (fun q _ => q) (R.params src) posInfo fn f.readAct pt.pos pt.phase [] target)
    {acc : List RowEvent} (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  unfold Takes
  rw [edges, steps]
  exact does_edge row.named begun.along begun.stood.valid (.refl _) fun _ mem => mem

end Forms

end Edges

end FormsProof

end Kernel
