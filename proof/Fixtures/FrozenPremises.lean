import Whitefoot.Attempts
import Whitefoot.SafetyProof.Assembly
import Whitefoot.OwnProofs.PlaceReads

/-! # The attempt and guard checks on main's access lists (#2121) -/

namespace Kernel.FrozenPremises

variable {Ty : Type}

def Plain (ss : List (SAccess Ty)) : Prop :=
  ∀ a ∈ ss, ∀ p i, a.subject ≠ some (.crossing p i)

@[local simp] theorem plain_nil : Plain ([] : List (SAccess Ty)) :=
  fun _ mem => (List.not_mem_nil mem).elim

@[local simp] theorem plain_cons (a : SAccess Ty) (ss : List (SAccess Ty)) :
    Plain (a :: ss) ↔ (∀ p i, a.subject ≠ some (.crossing p i)) ∧ Plain ss := by
  simp [Plain]

@[local simp] theorem plain_append (as bs : List (SAccess Ty)) :
    Plain (as ++ bs) ↔ Plain as ∧ Plain bs := by
  constructor
  · exact fun h => ⟨fun a m => h a (List.mem_append_left _ m),
      fun a m => h a (List.mem_append_right _ m)⟩
  · exact fun h a m => (List.mem_append.mp m).elim (h.1 a) (h.2 a)

@[local simp] theorem plain_if (b : Prop) [Decidable b] (as : List (SAccess Ty)) :
    Plain (if b then as else []) ↔ (b → Plain as) := by
  by_cases h : b <;> simp [h]

theorem symbols (b : Body Ty) (i : Sym) : Plain (symRead b i) := by
  unfold symRead
  split <;> simp

private theorem use_plain {a : SAccess Ty} {ss : List (SAccess Ty)} (mem : a ∈ ss)
    (h : Plain ss) : ∀ p i, a.subject ≠ some (.crossing p i) := h a mem

@[local simp] theorem keys (kw : ReadWidths) (b : Body Ty) (st : AState Ty) (i : Sym) :
    Plain (keyAccesses kw b st i) := by
  unfold keyAccesses
  split
  · refine (plain_cons _ _).mpr ⟨by simp, ?_⟩
    intro a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    simp
  · exact plain_nil

theorem resolution (offset : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty)
    (st : AState Ty) (p : RPlace Ty) (ordinary : StepR.content ∉ p.steps)
    (child : ∀ i, Plain (offset i)) : Plain (resolveWith offset kw c st p) := by
  unfold resolveWith
  rcases written : writtenSteps c p with ⟨d, below⟩
  refine (plain_append _ _).mpr ⟨?_, ?_⟩
  · cases holderOf c p <;> cases p.root <;> simp
  · intro a mem
    obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp mem
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some step =>
      have ms : step ∈ p.steps :=
        PlaceReads.written_sub (c := c) (by rw [written]; exact List.mem_of_getElem? hs)
      refine use_plain inside ?_
      cases step with
      | content => exact (ordinary ms).elim
      | _ => simp [hs, child, wordRead]

def PlainOffsets (b : Body Ty) : Prop :=
  ∀ i p sp, b.offset? i = some (p, sp) → StepR.content ∉ p.steps

@[local simp] theorem values (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Plain (valueRead kw c st p) := by
  rcases valueRead_cases kw c st p with h | h <;> rw [h] <;> simp

theorem nested {c : Ctx Ty} (offsets : PlainOffsets c.body) (st : AState Ty) (i : Sym)
    (kw : ReadWidths) : Plain (nestedReads c st i kw) := by
  unfold nestedReads
  cases i with
  | header => rw [Body.foldOffset]; exact plain_nil
  | «at» n =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Body.foldOffset]
      cases get : c.body.offset? (.at n) with
      | none => exact plain_nil
      | some pair =>
        obtain ⟨p, sp⟩ := pair
        dsimp only
        refine (plain_append _ _).mpr ⟨resolution _ kw c st p (offsets _ p sp get) ?_, values kw c st p⟩
        intro j
        refine (plain_append _ _).mpr ⟨symbols c.body j, ?_⟩
        cases j with
        | header => exact plain_nil
        | «at» m =>
          by_cases lt : m < n
          · simpa only [dite_eq_left lt] using ih m lt
          · simp only [dite_eq_right lt, plain_nil]

theorem resolved {c : Ctx Ty} (offsets : PlainOffsets c.body) (kw : ReadWidths)
    (st : AState Ty) (p : RPlace Ty) (h : StepR.content ∉ p.steps) :
    Plain (resolveAccesses kw c st p) :=
  resolution _ kw c st p h fun i =>
    (plain_append _ _).mpr ⟨symbols c.body i, nested offsets st i kw⟩

private theorem flatten {α : Type} {xs : List α} {f : α → List (SAccess Ty)}
    (h : ∀ x ∈ xs, Plain (f x)) : Plain (xs.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp mem
  exact h x hx a ha

private theorem leaves {c : Ctx Ty} (offsets : PlainOffsets c.body) (kw : ReadWidths)
    (st : AState Ty) (xs : List (Leaf Ty))
    (h : ∀ p ∈ xs.filterMap (fun | .use p _ => some p | .lit _ => none), StepR.content ∉ p.steps) :
    Plain (xs.flatMap (leafAccesses kw c st)) := by
  apply flatten
  intro l hl
  cases l with
  | lit => exact plain_nil
  | use p sp =>
    have ok := resolved offsets kw st p (h p (List.mem_filterMap.mpr ⟨_, hl, rfl⟩))
    cases sp <;> simp [leafAccesses, ok]

private theorem arguments {c : Ctx Ty} (offsets : PlainOffsets c.body) (kw : ReadWidths)
    (st : AState Ty) (xs : List (Arg Ty))
    (h : ∀ p ∈ xs.filterMap (fun | .ref p => some p | .own (.use p _) => some p | _ => none),
      StepR.content ∉ p.steps) :
    Plain (xs.flatMap fun
      | .own l => leafAccesses kw c st l
      | .ref p => resolveAccesses kw c st p) := by
  apply flatten
  intro a ha
  cases a with
  | ref p => exact resolved offsets kw st p (h p (List.mem_filterMap.mpr ⟨_, ha, rfl⟩))
  | own l =>
    cases l with
    | lit => exact plain_nil
    | use p sp =>
      have ok := resolved offsets kw st p (h p (List.mem_filterMap.mpr ⟨_, ha, rfl⟩))
      cases sp <;> simp [leafAccesses, ok]

@[local simp] private theorem mapped {α : Type} (xs : List α) (f : α → SAccess Ty) :
    Plain (xs.map f) ↔ ∀ x ∈ xs, ∀ p i, (f x).subject ≠ some (.crossing p i) := by
  constructor
  · exact fun h x hx => h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h a mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact h x hx

variable [DecidableEq Ty]

theorem event {c : Ctx Ty} (offsets : PlainOffsets c.body) (kw : ReadWidths)
    (st : AState Ty) (k : Nat) (e : Ev Ty)
    (h : ∀ p ∈ e.places, StepR.content ∉ p.steps) :
    Plain (evAccesses kw c st k e) := by
  have route := fun s p hp => resolved offsets kw s p (h p hp)
  cases e with
  | share _ s _ => exact leaves offsets kw st s.leaves h
  | init x s =>
    exact (plain_append _ _).mpr ⟨leaves offsets kw st s.leaves h, by simp⟩
  | assign p s =>
    have src := leaves offsets kw st s.leaves (fun q m => h q (List.mem_cons_of_mem _ m))
    have dst := fun st' => route st' p List.mem_cons_self
    simp only [evAccesses]
    split <;> simp [src, dst]
  | update p f args ws =>
    have dst := route st p (by simp [Ev.places])
    have rest := arguments offsets kw st args (fun q m => h q (by
      simp only [Ev.places]
      exact List.mem_append_right _ m))
    simp only [evAccesses]
    refine (plain_append _ _).mpr ⟨?_, rest⟩
    simp [dst]
  | call f args ws dst tail =>
    exact arguments offsets kw st args (fun q m => h q (List.mem_append_right _ m))
  | ret ss r =>
    exact leaves offsets kw st _ (fun q m => h q (List.mem_append_left _ (Src.mem_places.mpr m)))
  | start _ args _ => exact leaves offsets kw st args h
  | swap p q | formEntries _ p q _ =>
    have first := route st p (by simp [Ev.places])
    have second := route st q (by simp [Ev.places])
    simp [evAccesses, first, second]
  | formRange _ p lo hi =>
    have base := h p (by simp [Ev.places])
    simp only [evAccesses]
    split
    · refine (plain_append _ _).mpr ⟨resolved offsets kw st _ ?_, by simp⟩
      simp [RPlace.extend, base]
    · exact plain_nil
  | select l _ _ _ | destructure l _ _ =>
    cases l with
    | lit => simp [evAccesses, leafAccesses]
    | use p sp =>
      have ok := route st p (by simp [Ev.places])
      cases sp <;> simp [evAccesses, leafAccesses, ok]
  | atomicBegin x p g =>
    refine (plain_append _ _).mpr ⟨flatten ?_, by simp⟩
    intro y hy
    exact (plain_append _ _).mpr ⟨route st y.2 (List.mem_map.mpr ⟨y, hy, rfl⟩), by simp⟩
  | read p | formRef _ p | test p _ | branch p | selectRef p _ _ | pop p _
  | handle _ p | decide p _ =>
    have ok := route st p (by simp [Ev.places])
    simp [evAccesses, ok, wordRead]
  | _ => simp [evAccesses]

theorem node {c : Ctx Ty} (offsets : PlainOffsets c.body) (kw : ReadWidths)
    (st : AState Ty) (es : List (Ev Ty))
    (h : ∀ e ∈ es, ∀ p ∈ e.places, StepR.content ∉ p.steps) :
    Plain (nodeAccesses kw c st es) := by
  unfold nodeAccesses
  generalize (0 : Nat) = k
  induction es generalizing st k with
  | nil => exact plain_nil
  | cons e es ih =>
    rw [nodeAccessesFrom, plain_append]
    refine ⟨event offsets kw st k e (h e List.mem_cons_self), ?_⟩
    apply ih
    exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem guard {c : Ctx Ty} (offsets : PlainOffsets c.body) (kw : ReadWidths)
    (st : AState Ty) (node : Node Ty)
    (h : ∀ e ∈ node.evs, ∀ p ∈ e.guardPlaces, StepR.content ∉ p.steps) :
    Plain (guardReads kw c st node) := by
  unfold guardReads
  split
  · rename_i e eq
    have ok := h e (by simp [eq])
    cases e <;> try exact plain_nil
    apply flatten
    intro p hp
    exact (plain_append _ _).mpr ⟨resolved offsets kw _ p (ok p hp), values kw c _ p⟩
  · exact plain_nil

theorem completed (c : Ctx Ty) (val : Valuation) (entry : Store)
    (before : Nat → Option Store) (act : ActId) (accs : List Access)
    {ss : List (SAccess Ty)} (plain : Plain ss) (attempt : Option Store) :
    completedCrossings c val entry before act accs ss attempt = true := by
  have cut : ∀ n now, crossingAt c val entry before act accs ss n now = true := by
    intro n now
    unfold crossingAt crossingUse
    split
    · rfl
    cases last : previousPlaced (ss.take n) with
    | none => rfl
    | some pair =>
      obtain ⟨a, k⟩ := pair
      have mem : (a, k) ∈ (ss.take n).zipIdx :=
        List.mem_reverse.mp (List.mem_of_find?_eq_some last)
      have safe := plain a (List.mem_of_mem_take
        (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)))
      obtain ⟨kind, locs, target, place, subject⟩ := a
      cases subject with
      | none => rfl
      | some sub =>
        cases sub with
        | crossing p i => exact (safe p i rfl).elim
        | _ => rfl
  unfold completedCrossings
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩
  · intro n _
    rw [cut, Bool.true_and]
    split
    · rename_i p i hit
      obtain ⟨a, get, subject⟩ := Option.bind_eq_some_iff.mp hit
      exact (plain a (List.mem_of_getElem? get) p i subject).elim
    · rfl
  · cases attempt with
    | none => rfl
    | some now => exact cut _ _

theorem held (c : Ctx Ty) (val : Valuation) (entry : Store) (before : Nat → Option Store)
    (rt : Store → Root → Option Ty) (act : ActId) (evs : List RowEvent) (ss : List (SAccess Ty))
    (plain : Plain ss) :
    accessesHeld c val entry before rt act evs ss =
      accessesHeldFrom c val entry before rt act [] evs ss := by
  simp only [accessesHeld, completed _ _ _ _ _ _ plain, Bool.and_true]

theorem attemptRealizes_eq {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (r : StrandReach) (frames : List (Frame P)) (val : Valuation) (entry : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty)
    (row : Row P) (now : Store) (acc : List RowEvent)
    (offsets : PlainOffsets c.body)
    (paths : ∀ e ∈ node.evs, ∀ p ∈ e.places, StepR.content ∉ p.steps) :
    attemptRealizes c prog nodeOf r frames val entry act before st0 node row now acc = (
      let accs := RowEvent.accesses acc
      let rt := stackRootTy prog nodeOf frames
      recordsFollow c.tc val entry act (nodeCaptures c val act before st0 node.evs) acc &&
        rowSourcesTo c prog val entry rt act before accs.length ⟨st0, 0, 0, []⟩ node.evs &&
        variantsHeldTo (keyWidths val) c before accs 0 0 st0 node.evs &&
        match row.attempt r with
        | .finish => true
        | .outside why => stuckOwner why != some .ownership
        | .access a value =>
          ((nodeAccesses (keyWidths val) c st0 node.evs)[accs.length]?).any fun sa =>
            (!a.claim || sa.isWord) && accessMatches c.tc val entry now act [a.place] a sa && accessHeld c val entry now (rt now) act acc a sa &&
              (value.all fun v =>
                (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)) &&
              (row.claimed r now).all fun v =>
                (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)) := by
  have plain := FrozenPremises.node offsets (keyWidths val) st0 node.evs paths
  simp only [attemptRealizes, completed _ _ _ _ _ _ plain, Bool.and_true]
  cases h : row.attempt r <;> rfl

theorem guardRealizes_eq {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (now : Store) (act : ActId) (st0 : AState Ty)
    (node : Node Ty) (t : Test) (acc : List Access)
    (plain : Plain (guardReads (keyWidths val) c st0 node)) :
    guardRealizes c prog nodeOf frames val now act st0 node t acc = (
      match t with
      | .read p _ =>
        let a : Access := { kind := .read, place := p }
        ((guardReads (keyWidths val) c st0 node)[acc.length]?).any fun sa =>
          accessMatches c.tc val now now act [p] a sa &&
            accessHeld c val now now (stackRootTy prog nodeOf frames now) act [] a sa
      | .outside why => stuckOwner why != some .ownership
      | .result _ => true) := by
  simp only [guardRealizes, completed _ _ _ _ _ _ plain, Bool.true_and]
  cases t <;> rfl

def originalTests (holding : List ObjId) (check : Test → List Access → Bool) :
    Test → Store → List Access → Bool
  | .read p k, s, acc =>
    check (.read p k) acc &&
      let a : Access := { kind := .read, place := p }
      match p.root, a.defined s holding, s.get? p with
      | .word _, _, _ => true
      | _, true, some h => originalTests holding check (k h) s (acc ++ [a])
      | _, _, _ => true
  | .result _, _, _ => true
  | .outside why, _, acc => check (.outside why) acc

theorem tests_eq {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (now : Store) (act : ActId) (st0 : AState Ty)
    (node : Node Ty) (holding : List ObjId) (t : Test) (acc : List Access)
    (offsets : PlainOffsets c.body)
    (paths : ∀ e ∈ node.evs, ∀ p ∈ e.guardPlaces, StepR.content ∉ p.steps) :
    t.attemptsAll holding (guardRealizes c prog nodeOf frames val now act st0 node) now acc =
      originalTests holding (fun t acc =>
        match t with
        | .read p _ =>
          let a : Access := { kind := .read, place := p }
          ((guardReads (keyWidths val) c st0 node)[acc.length]?).any fun sa =>
            accessMatches c.tc val now now act [p] a sa &&
              accessHeld c val now now (stackRootTy prog nodeOf frames now) act [] a sa
        | .outside why => stuckOwner why != some .ownership
        | .result _ => true) t now acc := by
  have plain := guard offsets (keyWidths val) st0 node paths
  induction t generalizing acc with
  | result | outside =>
    simp only [Test.attemptsAll, originalTests, guardRealizes_eq _ _ _ _ _ _ _ _ _ _ _ plain]
  | read p k ih =>
    simp only [Test.attemptsAll, originalTests, guardRealizes_eq _ _ _ _ _ _ _ _ _ _ _ plain, ih]
    cases root : p.root <;> cases defn : (Access.defined { kind := .read, place := p } now holding) <;>
      cases get : now.get? p <;> rfl

/-- The body and all three sources of written paths at a node use
only the steps available before frozen content was introduced. -/
def OldNodes (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool) : Prop :=
  ∀ fn j c a n, nodeAt? tc prog pr fn j = some (c, a, n) →
    PlainOffsets c.body ∧ (∀ e ∈ n.evs, ∀ p ∈ e.places, StepR.content ∉ p.steps) ∧
      (∀ e ∈ n.evs, ∀ p ∈ e.guardPlaces, StepR.content ∉ p.steps)

def oldAttempt {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (r : StrandReach) (frames : List (Frame P)) (val : Valuation) (entry : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty)
    (row : Row P) (now : Store) (acc : List RowEvent) : Bool :=
  let accs := RowEvent.accesses acc
  let rt := stackRootTy prog nodeOf frames
  recordsFollow c.tc val entry act (nodeCaptures c val act before st0 node.evs) acc &&
    rowSourcesTo c prog val entry rt act before accs.length ⟨st0, 0, 0, []⟩ node.evs &&
    variantsHeldTo (keyWidths val) c before accs 0 0 st0 node.evs &&
    match row.attempt r with
    | .finish => true
    | .outside why => stuckOwner why != some .ownership
    | .access a value =>
      ((nodeAccesses (keyWidths val) c st0 node.evs)[accs.length]?).any fun sa =>
        (!a.claim || sa.isWord) && accessMatches c.tc val entry now act [a.place] a sa && accessHeld c val entry now (rt now) act acc a sa &&
          (value.all fun v =>
            (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)) &&
          (row.claimed r now).all fun v =>
            (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)

def oldGuard {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (now : Store) (act : ActId) (st0 : AState Ty)
    (node : Node Ty) (t : Test) (acc : List Access) : Bool :=
  match t with
  | .read p _ =>
    let a : Access := { kind := .read, place := p }
    ((guardReads (keyWidths val) c st0 node)[acc.length]?).any fun sa =>
      accessMatches c.tc val now now act [p] a sa &&
        accessHeld c val now now (stackRootTy prog nodeOf frames now) act [] a sa
  | .outside why => stuckOwner why != some .ownership
  | .result _ => true

variable {C P : Type} [Code C P]

def OldRows [PointReading P] (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (oldAttempt c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct
        (rowStoreBefore R.code m st f) a node) m.store [] = true ∧
      (Code.rowAt R.code f.point f.act).attemptsAll st.reach
        (fun row now _ => savesPrepared f.readAct node row now) m.store [] = true

def OldHeaders [PointReading P] (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId)
    (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    OrderedAt R.code R.env m → m.ended = none → m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    h.readOnly = readOnlyStatement c node ∧ originalTests (h.held o)
      (oldGuard c R.prog R.nodeOf (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct a node)
      (h.test (seen.map (·.1))) m.store [] = true

theorem OldRows.current [PointReading P] {R : Realized C P Ty}
    (rows : OldRows R) (old : OldNodes R.tc R.prog R.pr) : RowsAttemptTheirNode R := by
  intro m s st f fn j c a n run point found
  obtain ⟨offsets, paths, _⟩ := old fn j c a n found
  have same : attemptRealizes c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames)
      (R.val m f) m.store f.readAct (rowStoreBefore R.code m st f) a n =
      oldAttempt c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames)
        (R.val m f) m.store f.readAct (rowStoreBefore R.code m st f) a n := by
    funext row now acc
    rw [attemptRealizes_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ offsets paths]
    unfold oldAttempt
    cases h : row.attempt st.reach <;> rfl
  rw [same]
  exact rows m s st f fn j c a n run point found

theorem OldHeaders.current [PointReading P] {R : Realized C P Ty}
    (headers : OldHeaders R) (old : OldNodes R.tc R.prog R.pr) : HeadersMatchTheirStatements R := by
  intro m s st f callers o h seen next fn j c a n path live found due mode words free frames point atNode
  obtain ⟨offsets, _, places⟩ := old fn j c a n atNode
  obtain ⟨readonly, reads⟩ :=
    headers m s st f callers o h seen next fn j c a n path live found due mode words free frames point atNode
  refine ⟨readonly, ?_⟩
  rw [tests_eq _ _ _ _ _ _ _ _ _ _ _ _ offsets places]
  have same : oldGuard c R.prog R.nodeOf (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct a n =
      (fun t acc => match t with
        | .read p _ =>
          let x : Access := { kind := .read, place := p }
          ((guardReads (keyWidths (R.val m f)) c a n)[acc.length]?).any fun sa =>
            accessMatches c.tc (R.val m f) m.store m.store f.readAct [p] x sa &&
              accessHeld c (R.val m f) m.store m.store (stackRootTy R.prog R.nodeOf
                (readFrames R.nodeOf st.frames) m.store) f.readAct [] x sa
        | .outside why => stuckOwner why != some .ownership
        | .result _ => true) := by
    funext t acc
    cases t <;> rfl
  rw [same] at reads
  exact reads

#print axioms OldRows.current
#print axioms OldHeaders.current
#print axioms tests_eq
#print axioms attemptRealizes_eq

end Kernel.FrozenPremises

namespace Kernel.SafetyAssembly
open PrefixInduction ReadyArrivalsProof FrozenPremises

variable {R : Reader}

namespace Input
variable (i : Input R) (d : Reading R)

/-- The effects of one reading on f46ca5f214, expanding the two
comparisons that gained checks of a completed crossing. -/
structure OriginalEffects : Prop where
  afterOverlap : RaceFreeRuns i.code i.env →
    OwnershipStopsIn i.code i.env MembersOverlapped
  counted : RaceFreeRuns i.code i.env →
    RangesCounted (P := SourcePt) i.code i.env
  constants : constantsHeld (R.cells i.src) (R.bodies i.src)
    (Machine.start i.code : Machine SourcePt).store = true
  attempts : RaceFreeRuns i.code i.env → OldRows (i.real d)
  keys : RaceFreeRuns i.code i.env →
    KeysFollowTheirNode i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src)
      d.nodes d.types d.ownVal d.keyOrigins
  borrows : RaceFreeRuns i.code i.env →
    BorrowsFollowTheirNode i.src (i.real d)
  headers : RaceFreeRuns i.code i.env → OldHeaders (i.real d)
  named : programPlacesNamed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  invariantReads : InvariantReadsListed (R.symbolic i.src) (R.stateAt i.src) (R.source i.src).fns d.nodes (R.bodies i.src)
  certifiedSteps : CertifiedStepsWritten (R.stateParams i.src) (R.source i.src).fns (R.certified i.src)
  states : readOnlyStatesKept (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  results : resultsReceived (R.cells i.src) (R.bodies i.src) = true
  owners : programReleasesOwners (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  copies : RaceFreeRuns i.code i.env → ReturnedCopiesOwnNothing (i.real d)
  handles : RaceFreeRuns i.code i.env → RowsKeepHandles (i.real d)
  quiet : RaceFreeRuns i.code i.env → HostValuesHoldNoHandle (i.real d)
  walks : RaceFreeRuns i.code i.env → ExitsWalkTheirType (i.real d)
  starts : RaceFreeRuns i.code i.env → StartsWalkTheirType (i.real d)
  edges : RaceFreeRuns i.code i.env → EdgeInputs (i.real d)
  waits : ∃ waits, WaitsFormed waits (R.bodies i.src)
  types : RaceFreeRuns i.code i.env → RowsKeepHandleTypes (i.real d)
  literals : literalsWithoutHandles (R.bodies i.src) = true

theorem OriginalEffects.current {i : Input R} {d : Reading R} (h : i.OriginalEffects d)
    (old : OldNodes (i.real d).tc (i.real d).prog (i.real d).pr) : i.Effects d where
  afterOverlap := h.afterOverlap
  counted := h.counted
  constants := h.constants
  attempts := fun free => (h.attempts free).current old
  keys := h.keys
  borrows := h.borrows
  headers := fun free => (h.headers free).current old
  named := h.named
  invariantReads := h.invariantReads
  certifiedSteps := h.certifiedSteps
  states := h.states
  results := h.results
  owners := h.owners
  copies := h.copies
  handles := h.handles
  quiet := h.quiet
  walks := h.walks
  starts := h.starts
  edges := h.edges
  waits := h.waits
  types := h.types
  literals := h.literals

end Input

/-- For a launch, use just this input's chapter evidence, with the old
attempts and headers at nodes whose paths have no content step. -/
theorem launch_of_original_checks (i : Input R) (d : Reading R)
    (launch : ¬ LaunchesNone i.code i.env)
    (old : OldNodes (i.real d).tc (i.real d).prog (i.real d).pr)
    (covered : StepStaysCovered) (typed : TypedRowsEnd)
    (ordered : OrderedLaunchParts) (taken : LaunchParts true)
    (s : i.Static d) (h : i.Local d i.sourceStore) (f : i.Formation d)
    (effects : i.OriginalEffects d) (b : i.Members d) (t : i.Stops d) (r : i.RowInputs d) :
    R.NeverStuckAt i.src i.env i.start ∧ R.FactsHoldAt i.src i.env i.start ∧ R.RaceFreeAt i.src i.env i.start := by
  have chapters := Input.chapters covered s h f (effects.current old) b t r (frozenFit_of_launch i d launch)
  exact chaptersGiveSafety ownershipStepsProgress CallProof.callStepsProgress covered HolderOrder.chapterTwelveRaceFree
    typed (inOrder (ordered.parts typed)) (afterOverlap taken) R i.src i.permits i.env i.start i.base
    i.accepts ⟨d.witness, chapters⟩

#print axioms launch_of_original_checks

end Kernel.SafetyAssembly
