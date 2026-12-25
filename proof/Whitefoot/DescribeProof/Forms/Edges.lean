import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Forms.Stores

/-!
# A row that goes on by an edge (part L8, #2000)

A row ends by going to a point, with the roots that leave scope on the way
(`edge`), and the edge ends with the same roots leaving the state (`mkEdge`).
`Went` says that a row went on by one of the edges of its point: that edge's
acts are taken, into a store that holds what the row's does. Its rule
`does_edge` ends the derivation of a form. The forms that evaluate nothing
follow, and an expression evaluated for its effects.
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

section Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}

/-- The control goes on at `q`, releasing what leaves scope before. -/
def Leads (q : SourcePt) (c : Control SourcePt) : Prop :=
  c = .goto q ∨ ∃ ends rel, c = .scopeExit ends rel q

variable (R src m prior s f st0 inputs) in
/-- The row went on by one of the edges `es` that makes no call: the edge's
acts are taken, and the store they leave holds what the row's holds. -/
def Went (es : List (SymEdge (R.setting src))) (t : Store) (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ Leads e.dst c ∧
    ∃ b out, Along R src m prior s f st0 inputs e.acts b out ∧ Alike b.store t

theorem does_edge {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {established : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} (named : pt.fn = fn.name)
    (along : Along R src m prior s f st0 inputs done a held) (alike : Alike a.store t)
    (made : ∀ e ∈ mkEdge fn pt established k target done none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs es) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase established target) t := by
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
      refine ⟨e, mem, rfl, ?_, a, out, along.step leaves, alike⟩
      show Leads { fn := pt.fn, pos, phase } c
      rw [named]
      exact leads
    dsimp only
    split
    · exact does_finish (went _ (.inl rfl))
    · exact does_finish (went _ (.inr ⟨_, _, rfl⟩))

/-- An edge of the point begins with the acts it was made of. -/
theorem onEdge_of_made {fn : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {target : Option Arrival}
    {acts : List (Act (R.setting src))} {owns : List (String × String)}
    (coded : ∀ e ∈ mkEdge fn pt established k target acts none owns, e.call = none → OnEdge R src f st0 e.acts)
    (some_ : mkEdge fn pt established k target acts none owns ≠ []) : OnEdge R src f st0 acts := by
  unfold mkEdge at coded some_
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none =>
    rw [h] at some_
    exact absurd rfl some_
  | some q =>
    rw [h] at coded
    exact OnEdge.before (coded _ (List.mem_singleton.2 rfl) rfl)

/-! ## The forms of a statement that evaluate nothing -/

section Forms

variable {strand : Strand SourcePt} {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)}
  {fuel : Nat}

/-- What a form is read by: the strand's row at the point of its frame, and
the edges of that point. -/
structure AtRow (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src)) (strand : Strand SourcePt) (fn : SourceFn)
    (pt : SourcePt) (pi : PosInfo) (rd : ActReads (R.setting src)) (fuel : Nat) : Prop where
  expressions : ExpressionsTake R src env m prior
  writes : WritesTake R src env m prior
  ready : Ready m s f
  at_ : m.strand? s = some strand
  fn_ : (R.source src).fn? f.point.fn = some fn
  reads : (pi.stmt, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  plain : strand.reach.redirect = []
  named : pt.fn = fn.name
  scope : pi.scope = rd.names
  fuels : pi.fuel = fuel
  next : pi.next = followingWith fn.body pt.pos
  coded : ∀ e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel, e.call = none →
    OnEdge R src f st0 e.acts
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

theorem loop_takes (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel) (kind : pi.stmt.prod = "loop_stmt")
    (phase : pt.phase = 0) (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase
  subst phase
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd fuel =
      mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (enterWith fn.body pos 0) [] none [] := by
    simp only [stmtEdges, test, kind, Option.getD_none]
  unfold Takes
  rw [edges]
  simp only [stmtRow, kind]
  exact does_edge (pt := ⟨name, pos, 0, caller⟩) row.named begun (.refl _) fun _ mem => mem

theorem invariant_takes (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel)
    (kind : pi.stmt.prod = "invariant_stmt") (phase : pt.phase = 0)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase
  subst phase
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd fuel =
      mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos) [] none [] := by
    simp only [stmtEdges, test, kind, Option.getD_none]
  unfold Takes
  rw [edges]
  simp only [stmtRow, kind, next]
  exact does_edge (pt := ⟨name, pos, 0, caller⟩) row.named begun (.refl _) fun _ mem => mem

/-! ## An expression evaluated for its effects -/

theorem expr_takes (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel) (kind : pi.stmt.prod = "expr_stmt")
    (phase : pt.phase = 0) {c : Tree} {rest : List Tree} (kids : pi.stmt.kids = c :: rest)
    (inside : WalkedIn pi.stmt (.node "expr" [c]))
    (call : callOf (R.params src) (R.source src) (.node "expr" [c]) = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) (.node "expr" [c]) = none)
    (spawn : spawnOf (R.params src) (R.source src) (.node "expr" [c]) = none)
    (object : objectOf (R.params src) (R.source src) (.node "expr" [c]) = none)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase
  subst phase
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" (.node "expr" [c]) with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, test, kind, kids, declared, spawn, object, gives, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
  | some found =>
    obtain ⟨acts, x⟩ := found
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos) acts none [] := by
      simp only [stmtEdges, test, kind, kids, declared, spawn, object, gives, Option.getD_none, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
    have edge_ : OnEdge R src f st0 acts :=
      onEdge_of_made (fun e mem => row.coded e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
    unfold Takes
    rw [edges]
    simp only [stmtRow, kind, kids, call, spawn, object, next, row.scope, row.fuels]
    refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside gives begun edge_ ?_
    intro h b out along _
    exact does_edge (pt := ⟨name, pos, 0, caller⟩) row.named along (.refl _) fun _ mem => mem

end Forms

end Edges

end FormsProof

end Kernel
