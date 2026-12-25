import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.Forms.Stores

/-!
# A row that goes on by an edge (part L8, #2000)

A row ends by going to a point, with the roots that leave scope on the way
(`edge`), and the edge ends with the same roots leaving the state (`mkEdge`).
`Went` says that a row went on by one of the edges of its point: that edge's
acts are taken, into a store that holds what the row's does. Its rule
`does_edge` ends the derivation of a form, and `does_goOn` that of one that
tests a value, whose row only chooses the point it goes on at. `AtRow` is what
a form is read by, and `jump_takes` the form of a row that only goes on.
-/

namespace Kernel

namespace FormsProof

/-- The roots that leave scope leave the state one by one. -/
theorem taken_leaves {σ : StateSetting} (a : ArrivalAt σ) : ∀ (roots : List String) (st : State σ)
    (prior : SValuation → Prop), ∃ out, ActsTaken σ st (roots.map Act.leave) a a prior out
  | [], st, prior => ⟨prior, .nil st a prior⟩
  | r :: roots, st, prior => by
    obtain ⟨out, rest⟩ := taken_leaves a roots (st.applyAll [.leave r]) (FromAct st (.leave r) a a prior)
    exact ⟨out, taken_append (taken_leave st r a prior) rest⟩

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
theorem target_through {fn : SourceFn} {pos : SPos} {phase i : Nat} {established : List String}
    {target : Option Arrival} {q : Arrival} (stays : leavesAtomic fn.body pos pos (leavePhase i) = false)
    (h : testTarget posInfo fn pos phase established i target = some q) :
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

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}

/-- The control goes on at `q`, releasing what leaves scope before. -/
def Leads (q : SourcePt) (c : Control SourcePt) : Prop :=
  c = .goto q ∨ ∃ ends rel, c = .scopeExit ends rel q

variable (R src m prior s f st0 inputs) in
/-- The row went on by one of the edges `es` that makes no call: the edge's
acts are taken, and the store they leave holds what the row's holds, but for
the value an assignment displaced. -/
def Went (es : List (SymEdge (R.setting src))) (t : Store) (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ Leads e.dst c ∧
    ∃ b out, Along R src m prior s f st0 inputs e.acts b out ∧ Beside f.act b.store t

/-- The store of a row that went on by an edge agrees with what the edge's acts
leave, wherever the state after them reads, which is never the temporary of a
displaced value: the part of `Reader.EdgeTaken` that compares the two stores. -/
theorem Went.untouched {es : List (SymEdge (R.setting src))} {t : Store} {c : Control SourcePt}
    (went : Went R src m prior s f st0 inputs es t c) :
    ∃ e ∈ es, e.call = none ∧ Leads e.dst c ∧
      ∃ b out, ActsTaken (R.setting src) st0 e.acts (R.reading src m prior s f) b inputs out ∧
        ∀ v, (∀ q ∈ coverPlaces (R.setting src) (st0.applyAll e.acts) v b, q.root ≠ .binding f.act displacedName) →
          Untouched (R.setting src) (st0.applyAll e.acts) v b { b with store := t } := by
  obtain ⟨e, mem, call, leads, b, out, along, beside⟩ := went
  refine ⟨e, mem, call, leads, b, out, along.taken, fun v apart =>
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
    (named : pt.fn = fn.name) (along : Along R src m prior s f st0 inputs done a held)
    (beside : Beside f.act a.store t)
    (made : ∀ e ∈ mkEdge fn pt established k target done none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs es) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase established target first) t := by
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
    obtain ⟨out, leaves⟩ := taken_leaves a (leavingRootsBy posInfo fn pt.pos pt.phase pos phase established)
      (st0.applyAll done) held
    have went : ∀ c, Leads { fn := fn.name, pos, phase } c → Went R src m prior s f st0 inputs es t c := by
      intro c leads
      refine ⟨e, mem, rfl, ?_, a, out, along.step leaves, beside⟩
      show Leads { fn := pt.fn, pos, phase } c
      rw [named]
      exact leads
    dsimp only
    split
    · exact does_finish (went _ (.inl rfl))
    · exact does_finish (went _ (.inr ⟨_, _, rfl⟩))

/-- A test's row goes on by the edge it chose. -/
theorem does_goOn {r : StrandReach} {Site : Prop} {fn : SourceFn} {P : SourcePt} {k i : Nat}
    {target : Option Arrival} {owns : List (String × String)} {es : List (SymEdge (R.setting src))}
    (stays : leavesAtomic fn.body P.pos P.pos (leavePhase i) = false)
    (along : Along R src m prior s f st0 inputs done a held)
    (made : ∀ e ∈ mkEdge fn P [] k (testTarget posInfo fn P.pos P.phase [] i target) done none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs es) Site
      (goOn P (testTarget posInfo fn P.pos P.phase [] i target)) a.store := by
  cases h : testTarget posInfo fn P.pos P.phase [] i target with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    have fixed := target_through stays h
    rw [h] at made
    obtain ⟨out, leaves⟩ := taken_leaves a (leavingRootsBy posInfo fn P.pos P.phase pos phase [])
      (st0.applyAll done) held
    let e : SymEdge (R.setting src) :=
      { src := P, k, dst := { fn := P.fn, pos, phase }, passed,
        acts := done ++ (leavingRootsBy posInfo fn P.pos P.phase pos phase []).map Act.leave, owns }
    refine does_finish ⟨e, made e ?_, rfl, .inl rfl, a, out, along.step leaves, .refl _⟩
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
  {fuel : Nat}

/-- What a form is read by: the strand's row at the point of its frame, and
the edges of that point. -/
structure AtRow (R : Reader) (src : SourceProgram) (env : Env) (entryStart : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src))
    (strand : Strand SourcePt) (fn : SourceFn) (pt : SourcePt) (pi : PosInfo) (rd : ActReads (R.setting src)) (fuel : Nat) : Prop where
  expressions : ExpressionsTake R src env entryStart m prior
  writes : WritesTake R src env entryStart m prior
  ready : Ready m s f
  at_ : m.strand? s = some strand
  fn_ : (R.source src).fn? f.point.fn = some fn
  reads : (pi.stmt, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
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

variable (R src m prior s f st0 inputs strand fn pt pi rd fuel) in
/-- The row of the statement goes on by an edge of its point, or it reached an
undefined site. -/
abbrev Takes (t : Store) : Prop :=
  Does strand.reach
    (Went R src m prior s f st0 inputs
      (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel))
    (R.SiteReached src)
    (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.act fn pi) t

/-- A row that only goes on, by the one edge of its point, which has no acts
but the roots that leave. -/
theorem jump_takes (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel) {target : Option Arrival}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel =
      mkEdge fn pt [] 0 target [] none [])
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.act fn pi =
      edge (fun q _ => q) (R.params src) posInfo fn f.act pt.pos pt.phase [] target)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store := by
  unfold Takes
  rw [edges, steps]
  exact does_edge row.named begun (.refl _) fun _ mem => mem

end Forms

end Edges

end FormsProof

end Kernel
