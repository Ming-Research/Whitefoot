module

public import Whitefoot.CopyNames
public import Whitefoot.DescribeProof.Expressions.HeldOrigins
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.Forms.Stores
public import Whitefoot.DescribeProof.Forms.Unreferred
public import Whitefoot.DescribeProof.Forms.Acts

/-!
# A row that goes on by an edge (part L8, #2000)

A row ends by going to a point, with the roots that leave scope on the way
(`edge`), and the edge ends with the same roots leaving the state (`mkEdge`).
A row can leave its strand releases of owners the state still has, which the
edge makes by acts of its own (`owedConsumes`). `Went` says that a row went on
by one of the edges of its point (`Going`): that edge's acts up to the roots
that leave are taken, into a store that holds what the row's does once those
releases are done, and with the validity of references that the row's records
and those releases leave (`RowLeaves`). The roots that leave can then be taken
(`taken_leaves`). Its rule
`does_edge` ends the derivation of a form, and `does_goOn` that of one that
tests a value, whose row only chooses the point it goes on at. `AtRow` is what
a form is read by, and `jump_takes` the form of a row that only goes on.
-/

@[expose] public section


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

/-- One release a row leaves of a place that is not redirected. -/
theorem owed_one {r : StrandReach} (plain : r.redirect = []) (p : Place) (walk : Owned → List ObjId) :
    owedConsumes r [] [(p, walk)] = [.access { kind := .consume, place := p } none] := by
  show [RowEvent.access { kind := .consume, place := p.redirectBy r.redirect } none] = _
  rw [plain]
  rfl

/-- After the acts that let these roots leave, the state has the others. -/
theorem leaves_roots {σ : StateSetting} : ∀ (gone : List String) (st : State σ),
    (st.applyAll (gone.map Act.leave)).roots = st.roots.filter fun x => !gone.contains x.1
  | [], st => (List.filter_eq_self.2 fun _ _ => rfl).symm
  | r :: gone, st => by
    show ((st.leave r).applyAll (gone.map Act.leave)).roots = _
    rw [leaves_roots gone]
    show (st.roots.filter (·.1 != r)).filter _ = _
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [List.contains_cons, Bool.not_or]
    exact Bool.and_comm _ _

theorem left_roots {σ : StateSetting} {done : List (Act σ)} {gone : List String} {st : State σ} {y : String × String}
    (mem : y ∈ (st.applyAll (done ++ gone.map Act.leave)).roots) : y ∈ (st.applyAll done).roots ∧ y.1 ∉ gone := by
  rw [State.applyAll_append, leaves_roots, List.mem_filter] at mem
  refine ⟨mem.1, fun there => ?_⟩
  have off : (!gone.contains y.1) = true := mem.2
  rw [List.contains_iff_mem.2 there] at off
  cases off

/-! ## What a row leaves for the end of its edge -/

/-- A binding's root ends with its position, so it is no referent's. -/
theorem binder_own (x : String) (pos : SPos) : referentBinding (binderName x pos) = none := by
  obtain ⟨u, eq⟩ := position_closed pos
  have shape : (binderName x pos).toList.reverse = ']' :: ((x ++ "@").toList ++ u).reverse := by
    unfold binderName
    rw [String.toList_append, eq, ← List.append_assoc, List.reverse_append]
    rfl
  unfold referentBinding
  rw [shape]
  simp

/-- The roots only an edge's acts have: a construct keeps in them the value it
tests or takes apart, for which its row has no binding. -/
def ActsOnly (x : String) : Prop :=
  ∃ pos, x = binderName "%scrutinee" pos ∨ x = binderName "%outcome" pos ∨ x = binderName "%results" pos

/-- No reference the source forms selects a place of such a root, by its name. -/
theorem ActsOnly.reserved {x : String} (only : ActsOnly x) : ¬ OpenName x := by
  obtain ⟨pos, rfl | rfl | rfl⟩ := only
  · exact acting_reserved (by decide +kernel) pos
  · exact acting_reserved (by decide +kernel) pos
  · exact acting_reserved (by decide +kernel) pos

/-- It is no reference parameter's referent. -/
theorem ActsOnly.bound {x : String} (only : ActsOnly x) : referentBinding x = none := by
  obtain ⟨pos, rfl | rfl | rfl⟩ := only <;> exact binder_own _ pos

/-- Two stores hold the same but at the bindings `aside` of the activation. -/
abbrev Beside (act : ActId) (aside : List String) (s t : Store) : Prop :=
  StrandLocal.SameOn (fun r => ∀ x ∈ aside, r ≠ .binding act x) s t

/-- The records of the consumptions a strand still makes after a row that ends
with the control `c`, on an edge that leaves the state `st`: those of owners the
state still has, each made by an act of the edge (`Reader.leftView`). -/
def leftOwed {P : Type} {σ : StateSetting} (r : StrandReach) (st : State σ) (act : ActId) : Control P → List RowEvent
  | .scopeExit names rel _ => owedConsumes r (endedIn st act (names.map (Root.binding act))) rel
  | _ => []

/-- What a row that made the records `acc` and left the store `t` leaves of an
arrival `a` in the state `st`, once its strand has made the consumptions `owed`.

- `valid`: the arrival counts as valid exactly the references valid after the
  row's records and those consumptions.
- `beside`: its store holds what the row's holds with the consumed places
  emptied, but at the bindings `aside`.
- `apart`: a binding of `aside` has a name the construct table keeps for itself
  (`OpenName`) and is no root of the state, or is one that only acts have and
  that is among the roots `extra`, which the edge lets leave.
- `owned`: at a root only acts have the arrival's store holds an owned value: the
  outcome a construct tests or the value it takes apart. -/
structure RowLeaves {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc : List RowEvent)
    (t : Store) (st : State σ) (a : ArrivalAt σ) (extra aside : List String) (owed : List RowEvent) : Prop where
  valid : ValidAs m s act (acc ++ owed) st a
  beside : Beside act aside a.store (t.emptied ((RowEvent.accesses owed).map (·.place)))
  apart : ∀ x ∈ aside, (ActsOnly x ∧ x ∈ extra) ∨ ¬ OpenName x ∧ ∀ r ∈ st.roots, r.1 ≠ x
  owned : ∀ x ∈ aside, x ∈ extra → ∀ h, a.store.root? (.binding act x) = some h → h.targets.isNone = true

/-- A row whose store is the arrival's and that owes nothing. -/
theorem RowLeaves.same {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId} {acc : List RowEvent}
    {st : State σ} {a : ArrivalAt σ} (valid : ValidAs m s act acc st a) (extra : List String) :
    RowLeaves m s act acc a.store st a extra [] [] :=
  ⟨by rw [List.append_nil]; exact valid, .refl _, fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Of the releases a row leaves, those of roots that leave scope with the edge
are not owed. -/
theorem owed_first {σ : StateSetting} (r : StrandReach) {st : State σ} {act : ActId} {names : List String}
    {first rel : List (Place × (Owned → List ObjId))}
    (away : ∀ x ∈ first, ∀ n ∈ names, x.1.root ≠ .binding act n)
    (left : ∀ x ∈ rel, ∃ n ∈ names, x.1.root = .binding act n ∧ ∀ y ∈ st.roots, y.1 ≠ n) :
    owedConsumes r (endedIn st act (names.map (Root.binding act))) (first ++ rel) = owedConsumes r [] first := by
  unfold owedConsumes
  rw [List.filter_append]
  have kept : (first.filter fun x => !(endedIn st act (names.map (Root.binding act))).contains x.1.root) =
      first.filter fun x => !([] : List Root).contains x.1.root := by
    refine List.filter_congr fun x mem => congrArg (!·) ?_
    show _ = false
    refine Bool.eq_false_iff.2 fun there => ?_
    obtain ⟨n, hn, eq⟩ := List.mem_map.1 (List.mem_filter.1 (List.contains_iff_mem.1 there)).1
    exact away x mem n hn eq.symm
  have none_ : (rel.filter fun x => !(endedIn st act (names.map (Root.binding act))).contains x.1.root) = [] := by
    refine List.filter_eq_nil_iff.2 fun x mem => ?_
    obtain ⟨n, hn, root, gone⟩ := left x mem
    have there : (endedIn st act (names.map (Root.binding act))).contains x.1.root = true := by
      rw [root]
      exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.mem_map_of_mem hn, List.all_eq_true.2 fun y hy =>
        bne_iff_ne.2 fun e => gone y hy (Root.binding.inj e).2.symm⟩)
    intro kept
    have kept : (!(endedIn st act (names.map (Root.binding act))).contains x.1.root) = true := kept
    rw [there] at kept
    cases kept
  rw [kept, none_, List.append_nil]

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

/-- No root leaves scope where a test's row goes on: a way on which one does is
taken by a row of its own (`leavePhase`). -/
theorem target_quiet {fn : SourceFn} {pos : SPos} {stmt : Tree} {phase i : Nat} {target : Option Arrival} {q : Arrival}
    {established : List String}
    (quiet : leavingRootsBy posInfo fn pos phase pos (leavePhase i) established = [])
    (h : testTarget posInfo fn pos phase established stmt i target = some q) :
    leavingRootsBy posInfo fn pos phase q.1.1 q.1.2 established = [] := by
  unfold testTarget at h
  obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.1 h
  dsimp only at eq
  split at eq
  · rename_i goes
    rw [← eq]
    exact List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 goes).1
  · rw [← eq]
    exact quiet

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

/-- The control goes on at `q`, once the calls the activation started are
joined where it joins them. The bindings `own` and the roots `roots` leave
scope on the way. -/
def Leads (own roots : List String) (q : SourcePt) (c : Control SourcePt) : Prop :=
  ((c = .goto q ∨ c = .join q) ∧ own ++ roots = []) ∨ ∃ rel, c = .scopeExit (own ++ roots) rel q

variable (R src m prior s f st0 inputs) in
/-- The row went on by the edge `e`, whose acts are `made` and then the leaving,
in some order, of the roots `extra` and of `roots`, the bindings that leave
scope. A root of `extra` is one only the acts have (`ActsOnly`), or a binding of
the statement's own that the row took the value of, into which no valid
reference goes any more, as those that hold what a part move saved. The acts `made` are taken to the arrival `a`, which
has every root where the reading before the row has it. It agrees with the
row once the releases the strand owes of owners the state after the edge still
has are done (`RowLeaves`, `leftOwed`): the acts `made` have these releases. With
the roots the row ends the bindings `own`. The state has none of a statement's
hidden bindings as a root, whose names no reference is formed of, and keeps to its end the owners a return releases,
which its postcondition can read [REL-3]. Such an owner is a root of the state
at the next point too, whose other ways in have it as well: a join keeps the
roots its inputs share.

A root can leave among `made`: a failed propagation ends the root that holds its
outcome before it constructs what it returns, and the completion of an atomic
statement ends the root at the object's state. Neither is in scope before any
statement (`early`), and none is a reference parameter's referent (`leaves`). No
root after them is at an object's state (`bound`). -/
structure GoingFrom (origin : Option (ArrivalAt (R.setting src))) (r : StrandReach)
    (e : SymEdge (R.setting src)) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) (made : List (Act (R.setting src))) (own extra roots aside : List String)
    (a : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  acts : ∃ order : List String, e.acts = made ++ order.map Act.leave ∧ order.Perm (extra ++ roots)
  early : ∀ root, .leave root ∈ made → ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ pos, root ∉ rootsBefore fn pos
  leaves : ∀ pre root post, made = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none
  bound : ∀ root ∈ extra ++ roots, referentBinding root = none
  extras : ∀ x ∈ extra, ActsOnly x ∨ x ∉ aside ∧ Unselected (m.afterRow s t events).trace (.binding f.readAct x)
  leads : Leads own roots e.dst c
  hidden : ∀ x ∈ own, (¬ OpenName x ∧ ∀ y ∈ (st0.applyAll made).roots, y.1 ≠ x) ∨
    (∃ y ∈ (st0.applyAll e.acts).roots, y.1 = x) ∧
      ∀ next, R.stateAt src (SPt.of e.dst) = some next → (next.rootVer x).isSome = true
  along : AlongFrom R src m prior s f st0 inputs origin made a out
  places : ∀ r, a.place r = (R.reading src m prior s f).place r
  left : RowLeaves m s f.readAct events t (st0.applyAll made) a extra aside
    (leftOwed r (st0.applyAll e.acts) f.readAct c)

variable (R src m prior s f st0 inputs) in
/-- The row, which made the records `events`, went on by one of the edges `es`
that makes no call and opens no root (`Going`). -/
def WentFrom (origin : Option (ArrivalAt (R.setting src))) (r : StrandReach)
    (es : List (SymEdge (R.setting src))) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ e.exit = none ∧ e.opens = [] ∧ ∃ made own extra roots aside a out,
    GoingFrom R src m prior s f st0 inputs origin r e t events c made own extra roots aside a out

variable (R src m prior s f st0 inputs) in
abbrev Going := GoingFrom R src m prior s f st0 inputs none

variable (R src m prior s f st0 inputs) in
abbrev Went := WentFrom R src m prior s f st0 inputs none

/-- The places a row releases as roots leave scope are of these roots. -/
def ReleasesLeaving (prm : RowParams) (act : ActId) : Prop :=
  ∀ pt gone, ∀ e ∈ prm.release pt act gone, ∃ r ∈ gone, e.1 = Place.binding act r

/-- The roots in scope at the point an edge arrives at, those the statement
there binds left out. -/
def leavingScope (fn : SourceFn) (pos : SPos) (phase : Nat) : List String :=
  if phase == 0 then
    match posInfo fn pos with
    | some i => i.here.filter fun b => !((bindsAfter i.stmt).map (binderName · pos)).contains b
    | none => rootsBefore fn pos
  else pointScopeBy posInfo fn pos phase

/-- The bindings a row established leave scope before the others. -/
theorem leaving_append (fn : SourceFn) (pos : SPos) (phase : Nat) (pos' : SPos) (phase' : Nat) (xs ys : List String) :
    leavingRootsBy posInfo fn pos phase pos' phase' (xs ++ ys) =
      xs.filter (fun b => !(leavingScope fn pos' phase').contains b) ++
        leavingRootsBy posInfo fn pos phase pos' phase' ys := by
  unfold leavingRootsBy leavingScope
  dsimp only
  by_cases own : (pos' == pos && (phase == 0 && phase' == 1 || phase == 12)) = true
  · rw [ite_eq_left own, ite_eq_left own, List.filter_append]
    rfl
  · rw [ite_eq_right own, ite_eq_right own, List.append_assoc, List.filter_append]
    rfl

variable (R src m prior s f st0 inputs) in
/-- The edge as `does_edge` lists it: the roots leave in the order of the acts,
and those of `extra` are only the acts'. A continuation follows the versions
from a call's result through exactly these acts. -/
structure GoingCut (origin : Option (ArrivalAt (R.setting src))) (r : StrandReach)
    (e : SymEdge (R.setting src)) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) (made : List (Act (R.setting src))) (own extra roots aside : List String)
    (a : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop
    extends GoingFrom R src m prior s f st0 inputs origin r e t events c made own extra roots aside a out where
  ordered : e.acts = made ++ (extra ++ roots).map Act.leave
  only : ∀ x ∈ extra, ActsOnly x

variable (R src m prior s f st0 inputs) in
/-- Keep the exact acts before scope exit. A continuation needs this cut
to follow the versions from the call result through those acts. -/
def WentCut (origin : Option (ArrivalAt (R.setting src))) (r : StrandReach)
    (es : List (SymEdge (R.setting src))) (done : List (Act (R.setting src))) (hidden extra : List String)
    (t : Store) (events : List RowEvent) (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ e.exit = none ∧ e.opens = [] ∧ ∃ own roots aside a out,
    (hidden = [] → own = []) ∧
    GoingCut R src m prior s f st0 inputs origin r e t events c done own extra roots aside a out

theorem forget_cut {origin : Option (ArrivalAt (R.setting src))} {r : StrandReach}
    {es : List (SymEdge (R.setting src))} {hidden extra : List String}
    {Site : Prop} {row : Row SourcePt} {t : Store} {acc : List RowEvent}
    (h : Does r (WentCut R src m prior s f st0 inputs origin r es done hidden extra) Site row t acc) :
    Does r (WentFrom R src m prior s f st0 inputs origin r es) Site row t acc := by
  refine ⟨fun t' events c ran => ?_, h.2⟩
  obtain ⟨e, mem, call, exit_, opens, own, roots, aside, b, out, _, going⟩ := h.1 t' events c ran
  exact ⟨e, mem, call, exit_, opens, done, own, extra, roots, aside, b, out, going.toGoingFrom⟩

variable (R src m prior s f st0 inputs) in
/-- Keep the actual prefix and arrival when the next row will use a value
already present there. -/
def WentBy (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (r : StrandReach) (es : List (SymEdge (R.setting src))) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ e.exit = none ∧ e.opens = [] ∧ ∃ own extra roots aside,
    Going R src m prior s f st0 inputs r e t events c done own extra roots aside a held

/-- The end of a row: it goes on by one edge of the point, which begins with the
acts taken and the leaving of the roots `extra`. `first` are the releases the
statement itself owes, of owners that do not leave scope (`away`), and `left`
says what the row leaves once they are done. A root the acts taken let leave is
in scope before no statement (`early`) and no parameter's referent
(`leaves`). -/
theorem does_edge_at {origin : Option (ArrivalAt (R.setting src))}
    {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {hidden established extra aside : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} {first : List (Place × (Owned → List ObjId))}
    {acc : List RowEvent} (named : pt.fn = fn.name) (here : act = f.readAct)
    (released : ReleasesLeaving prm act)
    (own : ∀ x ∈ hidden, ¬ OpenName x ∧ ∀ y ∈ (st0.applyAll done).roots, y.1 ≠ x)
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph (hidden ++ established),
      x.1.root ≠ .binding act n)
    (bound : ∀ q ph, ∀ x ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph established, referentBinding x = none)
    (only : ∀ x ∈ extra, ActsOnly x)
    (early : ∀ root, .leave root ∈ done → ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ pos, root ∉ rootsBefore fn pos)
    (leaves : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none)
    (unopened : ∀ act ∈ done, DescribeProof.Formed.opening act = false)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside (owedConsumes r [] first))
    (made : ∀ e ∈ mkEdge fn pt established k target (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (fun t events c => ∃ e ∈ es, e.call = none ∧ e.exit = none ∧ e.opens = [] ∧ ∃ own roots,
        (hidden = [] → own = []) ∧
          GoingCut R src m prior s f st0 inputs origin r e t events c done own extra roots aside a held) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (hidden ++ established) target first) t acc := by
  subst here
  unfold edge
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    obtain ⟨e, he⟩ : ∃ e : SymEdge (R.setting src), e =
      { src := pt, k, dst := { fn := pt.fn, pos, phase }, passed,
        acts := done ++ extra.map Act.leave ++
          (leavingRootsBy posInfo fn pt.pos pt.phase pos phase established).map Act.leave, owns } := ⟨_, rfl⟩
    have mem : e ∈ es := by
      refine made e ?_
      unfold mkEdge
      rw [h]
      exact List.mem_singleton.2 he
    obtain ⟨gone, goneEq⟩ : ∃ gone, leavingRootsBy posInfo fn pt.pos pt.phase pos phase established = gone := ⟨_, rfl⟩
    obtain ⟨mine, ownEq⟩ : ∃ mine, (hidden.filter fun b => !(leavingScope fn pos phase).contains b) = mine := ⟨_, rfl⟩
    have leaving : leavingRootsBy posInfo fn pt.pos pt.phase pos phase (hidden ++ established) = mine ++ gone := by
      rw [leaving_append, ownEq, goneEq]
    have acts : e.acts = done ++ (extra ++ gone).map Act.leave := by
      rw [he, List.map_append, ← goneEq, List.append_assoc]
    have absent : ∀ x ∈ mine, ¬ OpenName x ∧ ∀ y ∈ (st0.applyAll done).roots, y.1 ≠ x := by
      intro x mem
      rw [← ownEq] at mem
      exact own x (List.mem_filter.1 mem).1
    have owed : ∀ rel, (∀ x ∈ rel, ∃ n ∈ mine ++ gone, x.1 = Place.binding f.readAct n) →
        owedConsumes r (endedIn (st0.applyAll e.acts) f.readAct ((mine ++ gone).map (Root.binding f.readAct)))
          (first ++ rel) = owedConsumes r [] first := by
      intro rel ofGone
      refine owed_first r (fun x mem n hn => away x mem pos phase n (by rw [leaving]; exact hn)) fun x mem => ?_
      obtain ⟨n, hn, eq⟩ := ofGone x mem
      refine ⟨n, hn, by rw [eq]; rfl, fun y hy => ?_⟩
      rw [acts] at hy
      obtain ⟨before, off⟩ := left_roots hy
      rcases List.mem_append.1 hn with hn | hn
      · exact (absent n hn).2 y before
      · exact fun same => off (List.mem_append_right _ (same ▸ hn))
    have went : ∀ c, Leads mine gone { fn := fn.name, pos, phase } c →
        leftOwed r (st0.applyAll e.acts) f.readAct c = owedConsumes r [] first →
        ∃ e ∈ es, e.call = none ∧ e.exit = none ∧ e.opens = [] ∧ ∃ own roots, (hidden = [] → own = []) ∧
          GoingCut R src m prior s f st0 inputs origin r e t acc c done own extra roots aside a held := by
      intro c leads same
      have empty : hidden = [] → mine = [] := by
        intro no
        rw [← ownEq, no, List.filter_nil]
      refine ⟨e, mem, by rw [he], by rw [he], DescribeProof.Formed.opens_leaves unopened acts, mine, gone, empty, {
        early, leaves, along, places, only
        acts := ⟨_, acts, .refl _⟩
        ordered := acts
        extras := fun x mem => .inl (only x mem)
        bound := fun root mem => ?_
        leads := ?_
        hidden := fun x mem => .inl (absent x mem)
        left := by rw [same]; exact left }⟩
      · rcases List.mem_append.1 mem with mem | mem
        · exact (only root mem).bound
        · exact bound pos phase root (by rw [goneEq]; exact mem)
      · rw [he]
        show Leads _ _ { fn := pt.fn, pos, phase } c
        rw [named]
        exact leads
    dsimp only
    rw [leaving]
    simp only [List.nil_append]
    split
    · rename_i none_ quiet
      refine does_finish (went _ (.inl ⟨.inl rfl, none_⟩) ?_)
      rw [(List.append_eq_nil_iff.1 quiet).1]
      rfl
    · refine does_finish (went _ (.inr ⟨_, rfl⟩) ?_)
      exact owed _ (released _ _)

/-- Without a cut of the acts, for the values a later row takes from this arrival. -/
theorem does_edge_by {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {hidden established extra aside : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} {first : List (Place × (Owned → List ObjId))}
    {acc : List RowEvent} (named : pt.fn = fn.name) (here : act = f.readAct)
    (released : ReleasesLeaving prm act)
    (own : ∀ x ∈ hidden, ¬ OpenName x ∧ ∀ y ∈ (st0.applyAll done).roots, y.1 ≠ x)
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph (hidden ++ established),
      x.1.root ≠ .binding act n)
    (bound : ∀ q ph, ∀ x ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph established, referentBinding x = none)
    (only : ∀ x ∈ extra, ActsOnly x)
    (early : ∀ root, .leave root ∈ done → ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ pos, root ∉ rootsBefore fn pos)
    (leaves : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none)
    (unopened : ∀ act ∈ done, DescribeProof.Formed.opening act = false)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside (owedConsumes r [] first))
    (made : ∀ e ∈ mkEdge fn pt established k target (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (WentBy R src m prior s f st0 inputs done a held r es) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (hidden ++ established) target first) t acc := by
  have at_ := does_edge_at (Site := Site) (pt := pt) (hidden := hidden) (established := established)
    (extra := extra) (first := first) (aside := aside) named here released own away bound only early leaves unopened
    places along left made
  refine ⟨?_, at_.2⟩
  intro t' events c ran
  obtain ⟨e, mem, call, exit, opens, mine, roots, _, going⟩ := at_.1 t' events c ran
  exact ⟨e, mem, call, exit, opens, mine, extra, roots, aside, going.toGoingFrom⟩

/-- Forget which arrival supplied the values when only the edge is needed. -/
theorem does_edge_past {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {hidden established extra aside : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} {first : List (Place × (Owned → List ObjId))}
    {acc : List RowEvent} (named : pt.fn = fn.name) (here : act = f.readAct)
    (released : ReleasesLeaving prm act)
    (own : ∀ x ∈ hidden, ¬ OpenName x ∧ ∀ y ∈ (st0.applyAll done).roots, y.1 ≠ x)
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph (hidden ++ established),
      x.1.root ≠ .binding act n)
    (bound : ∀ q ph, ∀ x ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph established, referentBinding x = none)
    (only : ∀ x ∈ extra, ActsOnly x)
    (early : ∀ root, .leave root ∈ done → ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ pos, root ∉ rootsBefore fn pos)
    (leaves : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none)
    (unopened : ∀ act ∈ done, DescribeProof.Formed.opening act = false)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside (owedConsumes r [] first))
    (made : ∀ e ∈ mkEdge fn pt established k target (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs r es) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (hidden ++ established) target first) t acc := by
  have byEdge := does_edge_by (Site := Site) (pt := pt) (hidden := hidden) (established := established)
    (extra := extra) (first := first) (aside := aside) named here released own away bound only early leaves unopened
    places along left made
  refine ⟨?_, byEdge.2⟩
  intro t' events c ran
  obtain ⟨e, mem, call, exit, opens, mine, more, roots, names, going⟩ := byEdge.1 t' events c ran
  exact ⟨e, mem, call, exit, opens, done, mine, more, roots, names, a, held, going⟩

/-- The same where no act taken lets a root leave, from any arrival, with the
acts before the scope exit kept. -/
theorem does_edge_cut {origin : Option (ArrivalAt (R.setting src))} {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {hidden established extra aside : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} {first : List (Place × (Owned → List ObjId))}
    {acc : List RowEvent} (named : pt.fn = fn.name) (here : act = f.readAct)
    (released : ReleasesLeaving prm act) (own : ∀ x ∈ hidden, ¬ OpenName x ∧ ∀ y ∈ (st0.applyAll done).roots, y.1 ≠ x)
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph (hidden ++ established),
      x.1.root ≠ .binding act n)
    (bound : ∀ q ph, ∀ x ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph established, referentBinding x = none)
    (only : ∀ x ∈ extra, ActsOnly x)
    (within : DescribeProof.Formed.Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside (owedConsumes r [] first))
    (made : ∀ e ∈ mkEdge fn pt established k target (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (WentCut R src m prior s f st0 inputs origin r es done hidden extra) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (hidden ++ established) target first) t acc := by
  have at_ := does_edge_at (Site := Site) (pt := pt) (hidden := hidden) (established := established)
    (extra := extra) (first := first) (aside := aside) named here released own away bound only
    (fun _ mem => (within.leaves mem).elim)
    (fun _ root _ eq => (within.leaves (root := root) (by rw [eq]; simp)).elim) within.unopened places along left made
  refine ⟨?_, at_.2⟩
  intro t' events c ran
  obtain ⟨e, mem, call, exit, opens, mine, roots, empty, going⟩ := at_.1 t' events c ran
  exact ⟨e, mem, call, exit, opens, mine, roots, aside, a, held, empty, going⟩

/-- The same where no act taken lets a root leave. -/
theorem does_edge {r : StrandReach} {Site : Prop} {prm : RowParams} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {hidden established extra aside : List String} {k : Nat} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store} {first : List (Place × (Owned → List ObjId))}
    {acc : List RowEvent} (named : pt.fn = fn.name) (here : act = f.readAct)
    (released : ReleasesLeaving prm act) (own : ∀ x ∈ hidden, ¬ OpenName x ∧ ∀ y ∈ (st0.applyAll done).roots, y.1 ≠ x)
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph (hidden ++ established),
      x.1.root ≠ .binding act n)
    (bound : ∀ q ph, ∀ x ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph established, referentBinding x = none)
    (only : ∀ x ∈ extra, ActsOnly x)
    (within : DescribeProof.Formed.Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside (owedConsumes r [] first))
    (made : ∀ e ∈ mkEdge fn pt established k target (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs r es) Site
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (hidden ++ established) target first) t acc :=
  does_edge_past named here released own away bound only (fun _ mem => (within.leaves mem).elim)
    (fun _ root _ eq => (within.leaves (root := root) (by rw [eq]; simp)).elim) within.unopened places
    along left made

/-- A test's row goes on by the edge it chose. -/
theorem does_goOn {r : StrandReach} {Site : Prop} {fn : SourceFn} {P : SourcePt} {stmt : Tree} {k i : Nat}
    {target : Option Arrival} {owns : List (String × String)} {es : List (SymEdge (R.setting src))}
    {acc : List RowEvent} (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (stays : leavesAtomic fn.body P.pos P.pos (leavePhase i) = false)
    (quiet : leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase i) [] = [])
    (within : DescribeProof.Formed.Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs done a held)
    (made : ∀ e ∈ mkEdge fn P [] k (testTarget posInfo fn P.pos P.phase [] stmt i target) done none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs r es) Site
      (goOn P (testTarget posInfo fn P.pos P.phase [] stmt i target)) a.store acc := by
  cases h : testTarget posInfo fn P.pos P.phase [] stmt i target with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    have fixed := target_through stays h
    have empty := target_quiet quiet h
    rw [h] at made
    let e : SymEdge (R.setting src) :=
      { src := P, k, dst := { fn := P.fn, pos, phase }, passed,
        acts := done ++ (leavingRootsBy posInfo fn P.pos P.phase pos phase []).map Act.leave, owns }
    have acts : e.acts = done ++ ([] ++ []).map Act.leave := by
      show done ++ (leavingRootsBy posInfo fn P.pos P.phase pos phase []).map Act.leave = _
      simp only [empty, List.append_nil]
    refine does_finish ⟨e, made e ?_, rfl, rfl, within.opens acts, done, [], [], [], [], a, held, {
      along, places
      acts := ⟨_, acts, .refl _⟩
      early := fun _ mem => (within.leaves mem).elim
      leaves := fun _ root _ eq => (within.leaves (root := root) (by rw [eq]; simp)).elim
      bound := fun _ h => by simp at h
      extras := fun _ h => by cases h
      leads := .inl ⟨.inl rfl, rfl⟩
      hidden := fun _ h => by cases h
      left := .same valid _ }⟩
    unfold mkEdge
    rw [Option.map_some, fixed]
    exact List.mem_singleton.2 rfl

variable (R src f st0) in
/-- The code has a transfer from the frame's point, whose acts begin as the
edge's do (`Formed.Begins`). They go on past those of an edge that passes
nothing where the edge is one of a statement's first row and the point is that
of its second, whose edges let what the first held leave last. -/
def EdgeListed (e : SymEdge (R.setting src)) : Prop :=
  ∃ acts, ((∀ xs ys, e.acts = xs ++ ys → DescribeProof.Formed.Plain xs → ∃ after, acts = xs ++ after) ∧
      (e.passed = [] → ∃ after, acts = e.acts ++ after)) ∧ st0.temporariesKept [] acts = true ∧
    (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src)

/-- An edge of the point begins with the acts it was made of, none of which
lets a root leave. -/
theorem kept_onEdge_of_made {fn : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {target : Option Arrival}
    {acts : List (Act (R.setting src))} {owns : List (String × String)}
    (listed : ∀ e ∈ mkEdge fn pt established k target acts none owns, EdgeListed R src f st0 e)
    (some_ : mkEdge fn pt established k target acts none owns ≠ [])
    (plain : DescribeProof.Formed.Plain acts) :
    (∃ after, st0.temporariesKept [] (acts ++ after) = true) ∧ OnEdge R src f st0 acts := by
  unfold mkEdge at listed some_
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none =>
    rw [h] at some_
    exact absurd rfl some_
  | some q =>
    rw [h] at listed
    obtain ⟨acts', begins, kept, mem⟩ := listed _ (List.mem_singleton.2 rfl)
    obtain ⟨after, eq⟩ := begins.1 acts _ rfl plain
    exact ⟨⟨after, eq ▸ kept⟩, after, eq ▸ mem⟩

theorem onEdge_of_made {fn : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {target : Option Arrival}
    {acts : List (Act (R.setting src))} {owns : List (String × String)}
    (listed : ∀ e ∈ mkEdge fn pt established k target acts none owns, EdgeListed R src f st0 e)
    (some_ : mkEdge fn pt established k target acts none owns ≠ [])
    (plain : DescribeProof.Formed.Plain acts) : OnEdge R src f st0 acts := by
  exact (kept_onEdge_of_made listed some_ plain).2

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
  pos : pt.pos = f.point.pos
  released : ReleasesLeaving (R.params src) f.readAct
  bindings : ∀ q ph, ∀ x ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph [],
    referentBinding x = none ∧ x ≠ displacedName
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
structure AtRow (R : Reader) (src : SourceProgram) (env : Env) (entryStart : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src))
    (strand : Strand SourcePt) (fn : SourceFn) (pt : SourcePt) (pi : PosInfo) (rd : ActReads (R.setting src))
    (fuel : Nat) (written : Tree → Tree) : Prop
    extends AtPoint R src m s f st0 strand fn pt pi rd fuel where
  opening : pt.phase = 0 → written = id ∨ f.point.phase = afterPartMove ∧
    ∃ move, (none, move) ∈ heldRows (R.params src) (R.source src) fn f.point.pos ∧
      f.point.pos ∈ fnPositions fn ∧ pi.stmt = move.stmt ∧ written = move.written
  expressions : ExpressionsTake R src env entryStart m prior
  writes : WritesTake R src env entryStart m prior
  reads : (pi.stmt, rd, fuel, f.point.pos, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point

section Origins

open DescribeProof

theorem AtRow.whole (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (localPhase : pt.phase = 0) (first : f.point.phase = 0) : written = id := by
  rcases row.opening localPhase with direct | ⟨second, _⟩
  · exact direct
  · rw [first] at second
    exact absurd second (by decide)

/-- Use only evaluated nodes of the selected statement. In particular, a
subscript from another item with the same held name cannot be used here. -/
theorem AtRow.origin (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (first : pt.phase = 0) {e : Tree} (inside : RootTypes.Each (HeldOrigin.Contains pi.stmt) e) :
    RowOrigin R src f fn rd f.point.pos written e := by
  have source : HeldOrigin.FromRow (R.params src) (R.source src) fn f.point pi.stmt written e := by
    rcases row.opening first with direct | ⟨_, move, mem, pos, stmt, back⟩
    · exact .inl direct
    · exact .inr ⟨(none, move), mem, (fun _ eq => nomatch eq), pos, back, stmt, inside⟩
  exact source.origin row.reads

theorem AtRow.nodeOrigin (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (first : pt.phase = 0) {e : Tree} (mem : e ∈ ownNodes true (pi.stmt.size + 1) pi.stmt)
    (kind : ["call", "expr", "place"].contains e.prod = true) :
    RowOrigin R src f fn rd f.point.pos written e :=
  row.origin first fun _ below _ => ⟨e, mem, kind, below⟩

theorem AtRow.childOrigin (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (first : pt.phase = 0) (live : Listed.erased true pi.stmt.prod = false)
    {e : Tree} (mem : e ∈ pi.stmt.kids) (kind : e.prod = "expr" ∨ e.prod = "call" ∨ e.prod = "place") :
    RowOrigin R src f fn rd f.point.pos written e := by
  refine row.nodeOrigin first (RootTypes.own_child (Nat.le_succ _) (Listed.own_self live) mem ?_ ?_) ?_
  · rcases kind with eq | eq | eq <;> rw [eq] <;> decide
  · rcases kind with eq | eq | eq <;> simp [Listed.nestedIn, eq]
  · rcases kind with eq | eq | eq <;> rw [eq] <;> decide

theorem AtRow.sideOrigin (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (first : pt.phase = 0) (kind : pi.stmt.prod = "let_stmt") {rhs e : Tree} (mem : rhs ∈ pi.stmt.kids)
    (tag : rhs.prod = "ordinary_let_rhs" ∨ rhs.prod = "propagate_let_rhs" ∨
      rhs.prod = "value_if" ∨ rhs.prod = "value_match")
    (expr : rhs.kids.find? (·.prod == "expr") = some e) :
    RowOrigin R src f fn rd f.point.pos written e := by
  have own : rhs ∈ ownNodes true (pi.stmt.size + 1) pi.stmt := by
    refine RootTypes.own_child (Nat.le_succ _) (Listed.own_self (by rw [kind]; decide)) mem ?_ ?_
    · rcases tag with eq | eq | eq | eq <;> rw [eq] <;> decide
    · rcases tag with eq | eq | eq | eq <;> rw [kind] <;> simp [Listed.nestedIn, eq]
  have value := RootTypes.found_prod expr
  exact row.nodeOrigin first (RootTypes.own_child (Nat.le_succ _) own (List.mem_of_find?_eq_some expr)
    (by rw [value]; decide) (by simp [Listed.nestedIn, value])) (by rw [value]; decide)

end Origins

variable (R src m prior s f st0 inputs strand fn pt pi rd fuel) in
/-- The row of the statement goes on by an edge of its point, or it reached an
undefined site. It is the row in the activation the statement belongs to
(`Frame.readAct`), as `exprActs` names its bindings; a member's machine row has
the same operands (`SiteCode.member_row`). -/
abbrev Takes (t : Store) (acc : List RowEvent) : Prop :=
  Does strand.reach
    (Went R src m prior s f st0 inputs strand.reach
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

/-- Every root an act gave no place is where the reading before the row has
it. -/
theorem AtPoint.places (row : AtPoint R src m s f st0 strand fn pt pi rd fuel)
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 done)
    (rootless : DescribeProof.Formed.Rootless done) (r : String) :
    a.place r = (R.reading src m prior s f).place r := by
  obtain ⟨after, mem⟩ := edge
  have formed := row.formed done after mem
  exact (acts_keep row.laws along.taken row.wellFormed formed along.admits).2.2 r (unplaced rootless r)

/-- The end of a row whose acts are taken: it goes on by an edge with these
acts, and leaves the releases `first` of owners that do not leave scope. -/
theorem AtPoint.goesBy {base : State (R.setting src)} {origin : Option (ArrivalAt (R.setting src))}
    (row : AtPoint R src m s f base strand fn pt pi rd fuel) {k : Nat} {target : Option Arrival}
    {owns : List (String × String)} {t : Store} {first : List (Place × (Owned → List ObjId))} {acc : List RowEvent}
    {aside : List String}
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph [], x.1.root ≠ .binding f.readAct n)
    (within : DescribeProof.Formed.Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a [] aside (owedConsumes strand.reach [] first)) :
    Does strand.reach (WentCut R src m prior s f st0 inputs origin strand.reach (mkEdge fn pt [] k target done none owns)
      done [] [])
      (RowSite R src origin)
      (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pt.pos pt.phase [] target first) t acc :=
  does_edge_cut (hidden := []) (established := []) (extra := []) (k := k) (owns := owns) row.named rfl row.released
    (fun _ h => by cases h) away (fun q ph x mem => (row.bindings q ph x mem).1) (fun _ h => by cases h) within places
    along left fun e mem => by
      rw [List.map_nil, List.append_nil] at mem
      exact mem

theorem AtPoint.goesWith {base : State (R.setting src)} {origin : Option (ArrivalAt (R.setting src))}
    (row : AtPoint R src m s f base strand fn pt pi rd fuel) {k : Nat} {target : Option Arrival}
    {owns : List (String × String)} {t : Store} {first : List (Place × (Owned → List ObjId))} {acc : List RowEvent}
    {aside : List String}
    (away : ∀ x ∈ first, ∀ q ph, ∀ n ∈ leavingRootsBy posInfo fn pt.pos pt.phase q ph [], x.1.root ≠ .binding f.readAct n)
    (within : DescribeProof.Formed.Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a [] aside (owedConsumes strand.reach [] first)) :
    Does strand.reach (WentFrom R src m prior s f st0 inputs origin strand.reach (mkEdge fn pt [] k target done none owns))
      (RowSite R src origin)
      (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pt.pos pt.phase [] target first) t acc :=
  forget_cut (row.goesBy (k := k) (target := target) (owns := owns) away within places along left)

/-- The same of a row that holds the arrival's store and leaves no release of
its own. -/
theorem AtPoint.goes {base : State (R.setting src)} {origin : Option (ArrivalAt (R.setting src))}
    (row : AtPoint R src m s f base strand fn pt pi rd fuel) {k : Nat} {target : Option Arrival}
    {owns : List (String × String)} {acc : List RowEvent} (within : DescribeProof.Formed.Within done)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    Does strand.reach (WentFrom R src m prior s f st0 inputs origin strand.reach (mkEdge fn pt [] k target done none owns))
      (RowSite R src origin)
      (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pt.pos pt.phase [] target) a.store acc :=
  row.goesWith (first := []) (fun _ h => by cases h) within places along (.same valid [])

/-- A row that only goes on, by the one edge of its point, which has no acts
but the roots that leave. The row may end hidden bindings of the statement
besides, which are no roots of the state. -/
theorem jump_takes (row : AtPoint R src m s f st0 strand fn pt pi rd fuel) {target : Option Arrival}
    {hidden : List String} (own : ∀ x ∈ hidden, ¬ OpenName x ∧ ∀ y ∈ st0.roots, y.1 ≠ x)
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt pi.stmt rd fuel =
      mkEdge fn pt [] 0 target [] none [])
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.readAct fn pi =
      edge (fun q _ => q) (R.params src) posInfo fn f.readAct pt.pos pt.phase hidden target)
    {acc : List RowEvent} (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  unfold Takes
  rw [edges, steps]
  have goes := does_edge (r := strand.reach) (Site := R.SiteReached src) (done := []) (hidden := hidden)
    (established := []) (extra := []) (first := []) (fn := fn) (pt := pt) (k := 0) (target := target) (owns := [])
    (es := mkEdge fn pt [] 0 target [] none []) row.named rfl row.released own (fun _ h => by cases h)
    (fun q ph x mem => (row.bindings q ph x mem).1) (fun _ h => by cases h) DescribeProof.Formed.within_nil
    (fun r => by rw [begun.along.begins]) begun.along (.same begun.stood.valid []) fun _ mem => mem
  rw [List.append_nil] at goes
  exact forget_cut goes

end Forms

end Edges

end FormsProof

end Kernel
