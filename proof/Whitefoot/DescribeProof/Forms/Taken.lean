module

public import Whitefoot.DescribeProof.Runs
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Walks
public import Whitefoot.StateProof.Basics
public import Whitefoot.RowActsStatements.Evaluation

/-!
# A row beside the acts of its edge (part L8, #2000)

A statement's row is executed from the store of an arrival, and the acts of
its edge are taken from the same arrival. `Along` is a point part of the way:
some acts of the edge are taken, and the row has executed as far. `Does` says
what the rest of the row comes to from there: a control the caller names, or a
stop, which is at an undefined site where its reason is an operation's. `Stood`
says how the row came there: by which records, and that the arrival counts as
valid the references they leave valid. Its
rules follow the row, one for a walk (`does_expr`, `does_place`) and one for a
write (`does_write`), each taking the acts of its part; so a
form of a statement is these rules in the order of its row.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

/-- A place reached through no reference is the storage its paths lead to: the
number of selected entries has no root. -/
theorem _root_.Kernel.PlaceAt.Reads.at_root {σ : StateSetting} {q : PlaceAt} {st : State σ} {a : ArrivalAt σ}
    {v : SValuation} {p : KeyedPlace} (reads : q.Reads st a v p) {r : String} (root : q.root = some r) :
    q.Is st a v p.place := by
  rcases reads with is | ⟨_, _, _, none_, _⟩
  · exact is
  · rw [root] at none_
    cases none_

/-! ## Acts after acts -/

section Acts

variable {σ : StateSetting}

theorem taken_split {st : State σ} (xs : List (Act σ)) {ys : List (Act σ)} {a c : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken σ st (xs ++ ys) a c prior out) :
    ∃ b mid, ActsTaken σ st xs a b prior mid ∧ ActsTaken σ (st.applyAll xs) ys b c mid out := by
  induction xs generalizing st a prior with
  | nil => exact ⟨a, prior, .nil st a prior, h⟩
  | cons x xs ih =>
    cases h with
    | @cons _ _ _ _ a' _ _ _ permit here rest =>
      obtain ⟨b, mid, one, two⟩ := ih rest
      exact ⟨b, mid, .cons st x xs a a' b prior mid (permit := permit) here one, two⟩
    | @known _ _ _ _ a' _ _ y h _ permit value here rest =>
      obtain ⟨b, mid, one, two⟩ := ih rest
      exact ⟨b, mid, .known st x xs a a' b prior y h mid (permit := permit) value here one, two⟩

/-- The first act apart from the others. The run past it admits only valuations
that the act leads to, whether or not it knows the content of a value the act made. -/
theorem taken_cons {st : State σ} {act : Act σ} {acts : List (Act σ)} {a c : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken σ st (act :: acts) a c prior out) :
    ∃ b mid, (∀ w, mid w → FromAct st act a b prior w) ∧ ActsTaken σ (st.perform act) acts b c mid out := by
  cases h with
  | cons _ _ _ _ _ _ _ _ _ rest => exact ⟨_, _, fun _ from_ => from_, rest⟩
  | known _ _ _ _ _ _ _ _ _ _ _ _ rest => exact ⟨_, _, fun _ from_ => from_.1, rest⟩

/-- What an act leads to from fewer valuations it leads to from more. -/
theorem fromAct_mono {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior prior' : SValuation → Prop}
    (more : ∀ v, prior v → prior' v) {w : SValuation} (h : FromAct st act a b prior w) :
    FromAct st act a b prior' w := by
  obtain ⟨v, batch, holds, rest⟩ := h
  exact ⟨v, batch, more v holds, rest⟩

/-- One act, taken under every valuation admitted so far. Only a write through a
reference needs a permit of its own. -/
theorem taken_one {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    (here : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act)
    (permit : ExchangeOrigin.Permit st act a b prior := by exact .ordinary trivial) :
    ActsTaken σ st [act] a b prior (FromAct st act a b prior) :=
  .cons st act [] a b b prior _ (permit := permit) here (.nil _ b _)

/-- What is admitted after one act is admitted by the act. -/
theorem from_one {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (h : ActsTaken σ st [act] a b prior out) : ∀ w, out w → FromAct st act a b prior w := by
  cases h with
  | cons _ _ _ _ _ _ _ _ _ rest =>
    cases rest
    exact fun _ admitted => admitted
  | known _ _ _ _ _ _ _ _ _ _ _ _ rest =>
    cases rest
    exact fun _ admitted => admitted.1

/-- Even when a run knows a particular content after an act, the act
has to run from every valuation admitted before it. -/
theorem prepare_one {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (h : ActsTaken σ st [act] a b prior out) :
    ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act := by
  cases h with
  | cons _ _ _ _ _ _ _ _ here rest =>
    cases rest
    exact here
  | known _ _ _ _ _ _ _ _ _ _ _ here rest =>
    cases rest
    intro v holds covers
    obtain ⟨batch, fresh, one, _⟩ := here v holds covers
    exact ⟨batch, fresh, one⟩

/-! ### The places the acts leave alone -/

/-- What an act without inputs of its own admits after it covers what it
admitted before, with the same contents of the nodes that were there. -/
theorem fromAct_keeps {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop} {w : SValuation}
    (h : FromAct st act a b prior w) : ∃ v, prior v ∧ CoversUnder σ st a v ∧ KeepsInputs st v w := by
  obtain ⟨v, batch, holds, covers, fresh, _, keeps, _⟩ := h
  refine ⟨v, holds, covers, fun n mem => ?_⟩
  rw [← keeps n mem, StateProof.evalAll_supply v st batch fresh]

/-- The root an act gives a place of its own. -/
def placed : Act σ → Option String
  | .declare _ root _ _ => some root
  | .atomic root _ _ _ => some root
  | _ => none

theorem act_keeps {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {v : SValuation}
    (taken : ActTaken σ st v a b act) :
    b.entry = a.entry ∧ b.took = a.took ∧ ∀ r, placed act ≠ some r → b.place r = a.place r := by
  have same : b = a → b.entry = a.entry ∧ b.took = a.took ∧ ∀ r, placed act ≠ some r → b.place r = a.place r := by
    rintro rfl
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  cases act with
  | write root place w ver =>
    obtain ⟨_, _, _, _, _, _, ⟨entry, place, took, _⟩, _⟩ := taken
    exact ⟨entry, took, fun r _ => by rw [place]⟩
  | through ref place w ver =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨entry, place, took, _⟩, _⟩ := taken
    exact ⟨entry, took, fun r _ => by rw [place]⟩
  | declare x root y ver =>
    obtain ⟨_, _, _, entry, took, place, _⟩ := taken
    exact ⟨entry, took, fun r ne => place r fun e => ne (by rw [e]; rfl)⟩
  | atomic root ver ty site =>
    obtain ⟨_, _, _, entry, took, place, _⟩ := taken
    exact ⟨entry, took, fun r ne => place r fun e => ne (by rw [e]; rfl)⟩
  | branch c truth site => exact same taken.2.2
  | leave root =>
    have left := taken.1
    exact ⟨congrArg (·.entry) left, congrArg (·.took) left, fun r _ => congrArg (·.place r) left⟩
  | _ => exact same taken.1

/-- Where a run admits a valuation after the acts it admitted one before them,
and the arrival has kept its entry, its joins and the places the acts do not
give. -/
theorem acts_back {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) :
    (∃ v, prior v ∧ CoversUnder σ st a v) ∧ b.entry = a.entry ∧ b.took = a.took ∧
      ∀ r, (∀ act ∈ acts, placed act ≠ some r) → b.place r = a.place r := by
  induction taken with
  | nil => exact ⟨some_, rfl, rfl, fun _ _ => rfl⟩
  | cons st act acts a a' a'' prior out here rest ih =>
    obtain ⟨⟨w, from_, _⟩, entry', took', place'⟩ := ih some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_
    obtain ⟨batch, _, one⟩ := here v holds covers
    obtain ⟨entry, took, place⟩ := act_keeps one
    exact ⟨⟨v, holds, covers⟩, entry'.trans entry, took'.trans took, fun r off =>
      (place' r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans (place r (off act List.mem_cons_self))⟩
  | known st act acts a a' a'' prior x h out _ here rest ih =>
    obtain ⟨⟨w, from_, _⟩, entry', took', place'⟩ := ih some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_.1
    obtain ⟨batch, _, one, _⟩ := here v holds covers
    obtain ⟨entry, took, place⟩ := act_keeps one
    exact ⟨⟨v, holds, covers⟩, entry'.trans entry, took'.trans took, fun r off =>
      (place' r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans (place r (off act List.mem_cons_self))⟩

theorem unplaced {acts : List (Act σ)} (h : DescribeProof.Formed.Rootless acts) (r : String) :
    ∀ act ∈ acts, placed act ≠ some r := by
  intro act mem
  have rootless := h act mem
  revert rootless
  cases act <;> simp [DescribeProof.Formed.rooting, placed]

/-- Acts that place no root leave the places where they were, where the run admits a
valuation after them. -/
theorem places_stay {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (rootless : DescribeProof.Formed.Rootless acts)
    (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) : b.place = a.place :=
  funext fun r => (acts_back taken some_).2.2.2 r (unplaced rootless r)

end Acts

/-! ## Part of the way along an edge -/

section Way

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}

theorem standing_run {act : ActId} {p : SPt} (h : R.Standing src m prior s act p a inputs) :
    R.Run src p a inputs := by
  obtain ⟨a0, traced, same | ⟨g, _, _, _, took, keeps, _⟩⟩ := h
  · rw [same]
    exact traced_run traced
  · exact .others p a0 a inputs (traced_run traced) keeps.1 keeps.2.1 took keeps.2.2

variable {origin : Option (ArrivalAt (R.setting src))}

variable (R src m prior s f st0 inputs) in
/-- The acts already taken start either at the frame's reading or at
the arrival just after an operation. Only the former needs a run to the
point and a covering valuation there. The latter comes from a completed
row and uses the operation's own `EdgeFrom` evidence. -/
structure AlongFrom (origin : Option (ArrivalAt (R.setting src))) (done : List (Act (R.setting src)))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop where
  basis : match origin with
    | none => R.stateAt src (SPt.of f.point) = some st0 ∧
        R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧
        ∃ v, inputs v ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v
    | some b => EdgeFrom R src m prior s f st0 b inputs
  taken : ActsTaken (R.setting src) st0 done (origin.getD (R.reading src m prior s f)) a inputs held
  placed : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v → RootsPlaced R src m prior s f a

variable (R src m prior s f st0 inputs) in
/-- A statement whose acts start at the point of its frame. -/
abbrev Along := AlongFrom R src m prior s f st0 inputs none

theorem AlongFrom.state (h : AlongFrom R src m prior s f st0 inputs none done a held) :
    R.stateAt src (SPt.of f.point) = some st0 := h.basis.1

theorem AlongFrom.walk (h : AlongFrom R src m prior s f st0 inputs none done a held) :
    R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs := h.basis.2.1

theorem AlongFrom.stands (h : AlongFrom R src m prior s f st0 inputs none done a held) :
    R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs := h.walk.standing

theorem AlongFrom.admits (h : AlongFrom R src m prior s f st0 inputs none done a held) :
    ∃ v, inputs v ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v := h.basis.2.2

theorem AlongFrom.edgeFrom (h : AlongFrom R src m prior s f st0 inputs origin done a held) :
    EdgeFrom R src m prior s f st0 (origin.getD (R.reading src m prior s f)) inputs := by
  cases origin with
  | none => exact .point _ _ h.basis.1 h.basis.2.1.standing
  | some _ => exact h.basis

variable (R src) in
/-- A row known to have succeeded cannot witness a stop. Proving that
an actual stop after a call reached its site is a separate obligation. -/
def RowSite (origin : Option (ArrivalAt (R.setting src))) : Prop :=
  match origin with
  | none => R.SiteReached src
  | some _ => True

variable (R src f st0) in
/-- The acts of an edge from the point begin with `acts`. -/
def OnEdge (acts : List (Act (R.setting src))) : Prop :=
  ∃ after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src)

theorem OnEdge.before {xs ys : List (Act (R.setting src))} (h : OnEdge R src f st0 (xs ++ ys)) :
    OnEdge R src f st0 xs := by
  obtain ⟨after, edge⟩ := h
  exact ⟨ys ++ after, by rw [← List.append_assoc]; exact edge⟩

theorem Along.start (state : R.stateAt src (SPt.of f.point) = some st0)
    (walk : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (admits : ∃ v, inputs v ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    Along R src m prior s f st0 inputs [] (R.reading src m prior s f) inputs :=
  ⟨⟨state, walk, admits⟩, .nil _ _ _, fun _ _ _ _ => .inl rfl⟩

/-- Before any act the arrival is the reading of the newest machine. -/
theorem AlongFrom.begins (h : AlongFrom R src m prior s f st0 inputs none [] a held) : a = R.reading src m prior s f := by
  cases h.taken
  rfl

theorem AlongFrom.step (h : AlongFrom R src m prior s f st0 inputs origin done a held) {acts : List (Act (R.setting src))}
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (more : ActsTaken (R.setting src) (st0.applyAll done) acts a b held out)
    (stay : (∃ v, out v ∧ CoversUnder (R.setting src) ((st0.applyAll done).applyAll acts) b v) → b.place = a.place) :
    AlongFrom R src m prior s f st0 inputs origin (done ++ acts) b out := by
  refine ⟨h.basis, h.taken.append more, fun v holds covers => ?_⟩
  rw [State.applyAll_append] at covers
  obtain ⟨⟨u, before, covers'⟩, _⟩ := acts_back more ⟨v, holds, covers⟩
  unfold RootsPlaced
  rw [stay ⟨v, holds, covers⟩]
  exact h.placed u before covers'

/-- A name of a content of its node's type is one of its value and its type. -/
theorem valued_at {σ : StateSetting} {st : State σ} {v : SValuation} {x : String} {h : Held} {t : σ.Ty}
    (content : contentIn (evalAll σ v st) (st.canon x) = some h) (type : st.tyOf (st.canon x) = some t)
    (typed : typedHeld σ h t = true) :
    contentIn (evalAll σ v st) (st.canon x) = some h ∧ ValueTyped st v x := by
  refine ⟨content, fun h' t' content' type' => ?_⟩
  rw [content] at content'
  rw [type] at type'
  cases content'
  cases type'
  exact typed

theorem _root_.Kernel.ValidAs.validWith {st : State (R.setting src)} {act : ActId} {acc : List RowEvent}
    (h : ValidAs m s act acc st a) : ValidWith m s act acc st a := by
  unfold ValidWith keepsValid
  refine List.all_eq_true.2 fun r mem => ?_
  show (!Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act r.1) ||
    (R.setting src).refValid a.history (.binding act r.1)) = true
  rw [h r mem, Bool.not_or_self]

theorem AlongFrom.inRow (h : AlongFrom R src m prior s f st0 inputs origin done a held) {acts : List (Act (R.setting src))}
    {acc : List RowEvent} (valid : ValidWith m s f.readAct acc (st0.applyAll done) a)
    (edge : OnEdge R src f st0 (done ++ acts)) : InRow R src m prior s f acc acts (st0.applyAll done) a held := by
  obtain ⟨after, edge⟩ := edge
  exact ⟨⟨st0, _, done, after, inputs, edge, rfl, h.edgeFrom, h.taken⟩, valid, h.placed⟩

variable (R src m s f st0) in
/-- The strand's row came to stand before `row` with the store of the arrival
`a` and the records `acc`, and the arrival counts as valid exactly the
references valid after them, among those the roots hold and those they were
passed on entry. -/
structure Stood (strand : Strand SourcePt) (row : Row SourcePt) (acc : List RowEvent)
    (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) : Prop where
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row a.store acc
  valid : ValidAs m s f.readAct acc (st0.applyAll done) a
  entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a

/-- The strand's row stands at its start. -/
theorem Stood.start {strand : Strand SourcePt} (reads : ReadsTrace (R.setting src) (R.history src)) :
    Stood R src m s f st0 strand (Code.rowAt (R.code src) f.point f.act) [] [] (R.reading src m prior s f) := by
  have same : (m.emit s (([] : List RowEvent).map RowEvent.toEvKind)).trace = m.trace := by
    unfold Machine.emit
    split
    · simp
    · rfl
  refine ⟨.entry, fun r _ => ?_, fun r _ => ?_⟩
  · rw [same]
    exact (reads m.trace (.binding f.readAct r.1)).1
  · rw [same]
    exact (reads m.trace (.binding f.readAct (entryName r.1))).1

theorem keepsComplete_refl (t : Store) : KeepsComplete t t :=
  ⟨fun _ _ h _ => h, fun _ _ h _ => h, fun _ _ _ h h' _ => Option.some.inj (h.symm.trans h'),
    fun _ _ _ h h' => by cases h.symm.trans h'; rfl⟩

theorem keepsReferences_refl {σ : StateSetting} (st : State σ) (act : ActId) (t : Store) :
    KeepsReferences st act t t := fun _ _ _ h _ => h

/-- An act of the edge that no store admits after those taken is a site the
program reaches, whatever the acts `rest` between them are. -/
theorem AlongFrom.site (h : AlongFrom R src m prior s f st0 inputs origin done a held) {rest : List (Act (R.setting src))}
    {act : Act (R.setting src)} (edge : OnEdge R src f st0 (done ++ rest ++ [act]))
    (undefined : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      UndefinedBefore (R.setting src) (st0.applyAll done) v done rest act) : RowSite R src origin := by
  cases origin with
  | some _ => exact True.intro
  | none =>
    obtain ⟨after, edge⟩ := edge
    exact ⟨SPt.of f.point, st0, _, done, rest, after, act, R.reading src m prior s f, a, inputs, held, edge, h.basis.1,
      standing_run h.basis.2.1.standing, by simp, h.taken, undefined⟩

/-! ## What the rest of a row comes to -/

/-- Executed from the store `t` after the records `acc`, the row ends in a
store, all its records and a control of which `Post` holds, or stops; where it
stops for a reason of an operation's, `Site` holds. -/
def Does {P : Type} (r : StrandReach) (Post : Store → List RowEvent → Control P → Prop) (Site : Prop) (row : Row P)
    (t : Store) (acc : List RowEvent) : Prop :=
  (∀ t' events c, execRow r row t acc = .ok t' events c → Post t' events c) ∧
    ∀ why, execRow r row t acc = .stuck why → stuckOwner why = some .operations → Site

variable {P : Type} {r : StrandReach} {Post : Store → List RowEvent → Control P → Prop} {Site : Prop} {t : Store}
  {acc : List RowEvent}

theorem does_finish {c : Control P} (h : Post t acc c) : Does r Post Site (.finish c) t acc := by
  refine ⟨fun t' events c' eq => ?_, fun why eq => ?_⟩
  · simp only [execRow, RowResult.ok.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact h
  · simp [execRow] at eq

theorem does_outside {why : String} (h : stuckOwner why = some .operations → Site) :
    Does r Post Site (.outside why) t acc := by
  refine ⟨fun t' events c' eq => ?_, fun why' eq => ?_⟩
  · simp [execRow] at eq
  · simp only [execRow, RowResult.stuck.injEq] at eq
    rw [← eq]
    exact h

/-- A walk, then what the rest of the row does with the value. -/
theorem does_walk {α : Type} {W : (α → Row P) → Row P} {k : α → Row P} {fin : WalkEnd α} (walk : Walks r t W fin)
    (rest : ∀ t' events x, fin = .gives t' events x → Does r Post Site (k x) t' (acc ++ events))
    (stop : ∀ why, fin = .stops why → stuckOwner why = some .operations → Site) :
    Does r Post Site (W k) t acc := by
  unfold Does
  cases fin with
  | gives t' events x =>
    have walk : ∀ k acc, execRow r (W k) t acc = execRow r (k x) t' (acc ++ events) := walk
    rw [walk]
    exact rest t' events x rfl
  | stops why =>
    have walk : ∀ k acc, execRow r (W k) t acc = .stuck why := walk
    rw [walk]
    refine ⟨fun _ _ _ eq => (by cases eq), fun why' eq => ?_⟩
    cases eq
    exact stop why rfl

/-- A row that executes is what it does. -/
theorem Does.ok {row : Row P} (h : Does r Post Site row t acc) {t' : Store} {events : List RowEvent} {c : Control P}
    (eq : execRow r row t acc = .ok t' events c) : Post t' events c :=
  h.1 t' events c eq

/-! ## The rules -/

section Rules

variable {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {pos : SPos} {w : Tree → Tree}
  {acts : List (Act (R.setting src))} {Post : Store → List RowEvent → Control SourcePt → Prop} {acc : List RowEvent}

/-- What a walk's end says of its acts, for the edge they are on: a value,
with the acts taken in the store the walk left, or a site. -/
theorem walked {α : Type} {leaves : List RowEvent → ArrivalAt (R.setting src) → Prop}
    {says : ArrivalAt (R.setting src) → SValuation → α → Prop} {target : List ActPath}
    {fin : WalkEnd α} (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (rootless : DescribeProof.Formed.Rootless acts) (edge : OnEdge R src f st0 (done ++ acts))
    (uses : target ≠ [] → ∃ act p, p ∈ target ∧ act.place? = some p ∧ OnEdge R src f st0 (done ++ acts ++ [act]))
    (took : WalkTaken (st0.applyAll done) acts a held leaves says target fin) :
    (∀ t' events x, fin = .gives t' events x → ∃ b out, AlongFrom R src m prior s f st0 inputs origin (done ++ acts) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) acts a b held out ∧ b.store = t' ∧ leaves events b ∧
          ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v → says b v x) ∧
      ∀ why, fin = .stops why → stuckOwner why = some .operations → RowSite R src origin := by
  refine ⟨fun t' events x eq => ?_, fun why eq owner => ?_⟩
  · subst eq
    obtain ⟨b, out, taken, store, left, value⟩ := took
    exact ⟨b, out, along.step taken (places_stay taken rootless), taken, store, left, by rw [State.applyAll_append]; exact value⟩
  · subst eq
    rcases took owner with ⟨pre, rest, act, post, b, out, rfl, taken, undefined⟩ |
        ⟨pre, rest, b, out, rfl, taken, ne, undefined⟩
    · refine (along.step taken (places_stay taken fun x mem => rootless x (by simp [mem]))).site (rest := rest)
        (act := act) ?_ (by
        rw [State.applyAll_append]
        exact fun v holds covers => (undefined v holds covers).later done)
      exact OnEdge.before (ys := post) (by simpa using edge)
    · obtain ⟨act, p, mem, place, used⟩ := uses ne
      refine (along.step taken (places_stay taken fun x mem => rootless x (by simp [mem]))).site (rest := rest)
        (act := act) (by simpa using used) ?_
      rw [State.applyAll_append]
      exact fun v holds covers => (undefined v holds covers act p mem place).later done

/-- A statement that uses the reference returned by an expression supplies
its target in the store at that use. This concerns no earlier stop. -/
def RowBorrowPresent (R : Reader) (src : SourceProgram) (strand : Strand SourcePt) (f : Frame SourcePt)
    (rd : ActReads (R.setting src)) (fuel : Nat) (e : Tree) (t : Store) : Prop :=
  borrowedOutright e ≠ none → ∀ u events p keys, Walks (Q := SourcePt) strand.reach t
    (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) (.gives u events (.ref p keys)) →
      u.borrowedThere p = true

/-- An expression of the statement, evaluated: its acts are taken, and the name
they give its value stands for it, a value of the expression's type. -/
theorem does_expr_typed (expressions : ExpressionsTake R src env entryStart m prior)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel, pos, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (inside : (pos, w e) ∈ typedExprs fn) (sourceRow : RowOrigin R src f fn rd pos w e) {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e =
      some (acts, x))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (edge : OnEdge R src f st0 (done ++ acts))
    {k : Held → Row SourcePt}
    (stood : Stood R src m s f st0 strand (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc done a)
    (present : RowBorrowPresent R src strand f rd fuel e a.store)
    (rest : ∀ h b out acc, AlongFrom R src m prior s f st0 inputs origin (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      Stood R src m s f st0 strand (k h) acc (done ++ acts) b →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        StandsFor rd (st0.applyAll (done ++ acts)) e x v h) →
      Does strand.reach Post (RowSite R src origin) (k h) b.store acc) :
    Does strand.reach Post (RowSite R src origin) (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k)
      a.store acc := by
  obtain ⟨fin, walk, passes⟩ := ends_expr (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names fuel e a.store
  have target : BorrowAtEnd e fin := by
    rintro borrow t events p keys rfl
    exact present borrow t events p keys walk
  obtain ⟨value, stop⟩ := walked along (DescribeProof.Formed.expr_rootless gives) edge (fun ne => absurd rfl ne)
    ((expressions.values s f strand ready at_ fn fn_ tree rd fuel pos w reads e inside sourceRow name acts x gives _ a held
      acc (along.inRow stood.valid.validWith edge)).2 ordinary ⟨k, a.store, stood.path, keepsComplete_refl _⟩ fin walk target)
  refine does_walk walk (fun t' events h eq => ?_) stop
  obtain ⟨b, out, along', taken, store, left, says⟩ := value t' events h eq
  subst eq
  subst store
  have passes : ∀ k, RowPrefix strand.reach
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) a.store (k h) b.store events := passes
  have left : ValidOn m s f.readAct acc events (st0.applyAll done) a ((st0.applyAll done).applyAll acts) b := left
  exact rest h b out (acc ++ events) along' taken
    ⟨prefix_after stood.path (passes k), by rw [State.applyAll_append]; exact left.2.1 stood.valid,
      by rw [State.applyAll_append]; exact left.2.2 stood.entries⟩
    (by rw [State.applyAll_append] at says ⊢; exact says)

/-- A place of the statement, whose walk may have less fuel than the statement:
an atom hands its place one less. -/
theorem does_place_near (expressions : ExpressionsTake R src env entryStart m prior)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel, pos, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {near : Nat}
    (le : near ≤ fuel) {p : Tree}
    (inside : Walked fn pos w p) (sourceRow : RowOrigin R src f fn rd pos w p) (place : p.prod = "place") {name : String} {q : PlaceAt}
    (gives : placeActs rd name near p = some (acts, q)) (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    {later : List (Act (R.setting src))} (edge : OnEdge R src f st0 (done ++ acts ++ later))
    (uses : q.paths ≠ [] → ∃ act path, path ∈ q.paths ∧ act.place? = some path ∧
      OnEdge R src f st0 (done ++ acts ++ [act]))
    {k : KeyedPlace → Row SourcePt}
    (stood : Stood R src m s f st0 strand (withPlace (R.params src) (R.source src) f.readAct rd.names near p k) acc done a)
    (rest : ∀ h b out acc, AlongFrom R src m prior s f st0 inputs origin (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      Stood R src m s f st0 strand (k h) acc (done ++ acts) b →
      (∃ events, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names near p) (.gives b.store events h)) →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        b.store.placeExists h.place = true → q.InUse (st0.applyAll (done ++ acts)) later →
          q.Reads (st0.applyAll (done ++ acts)) b v h) →
      Does strand.reach Post (RowSite R src origin) (k h) b.store acc) :
    Does strand.reach Post (RowSite R src origin) (withPlace (R.params src) (R.source src) f.readAct rd.names near p k)
      a.store acc := by
  obtain ⟨fin, walk, passes⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names near p a.store
  obtain ⟨value, stop⟩ := walked along (DescribeProof.Formed.place_rootless gives) edge.before uses
    (expressions.places s f strand ordinary ready at_ fn fn_ tree rd fuel pos w reads near le p place inside sourceRow
      name acts q gives later _ a held acc
      (along.inRow (acts := acts ++ later) stood.valid.validWith (by rw [← List.append_assoc]; exact edge))
      ⟨k, a.store, stood.path, keepsComplete_refl _⟩ fin walk)
  refine does_walk walk (fun t' events h eq => ?_) stop
  obtain ⟨b, out, along', taken, store, left, says⟩ := value t' events h eq
  subst eq
  subst store
  have passes : ∀ k, RowPrefix strand.reach
      (withPlace (R.params src) (R.source src) f.readAct rd.names near p k) a.store (k h) b.store events := passes
  have left : ValidOn m s f.readAct acc events (st0.applyAll done) a ((st0.applyAll done).applyAll acts) b := left
  exact rest h b out (acc ++ events) along' taken
    ⟨prefix_after stood.path (passes k), by rw [State.applyAll_append]; exact left.2.1 stood.valid,
      by rw [State.applyAll_append]; exact left.2.2 stood.entries⟩ ⟨events, walk⟩
    (by rw [State.applyAll_append] at says ⊢; exact says)

/-- An expression of the statement, evaluated: its acts are taken, and the name
they give its value has it, one of its type where the reading types the
expression. -/
theorem does_expr (expressions : ExpressionsTake R src env entryStart m prior)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel, pos, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (inside : (pos, w e) ∈ typedExprs fn) (sourceRow : RowOrigin R src f fn rd pos w e) {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e =
      some (acts, x))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (edge : OnEdge R src f st0 (done ++ acts))
    {k : Held → Row SourcePt}
    (stood : Stood R src m s f st0 strand (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc done a)
    (present : RowBorrowPresent R src strand f rd fuel e a.store)
    (rest : ∀ h b out acc, AlongFrom R src m prior s f st0 inputs origin (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      Stood R src m s f st0 strand (k h) acc (done ++ acts) b →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ acts))) ((st0.applyAll (done ++ acts)).canon x) =
          some h ∧ ((rd.exprTy e).isSome = true → ValueTyped (st0.applyAll (done ++ acts)) v x)) →
      Does strand.reach Post (RowSite R src origin) (k h) b.store acc) :
    Does strand.reach Post (RowSite R src origin) (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k)
      a.store acc := by
  have node := (expressions.values s f strand ready at_ fn fn_ tree rd fuel pos w reads e inside sourceRow name acts x
    gives _ a held acc (along.inRow stood.valid.validWith edge)).1
  refine does_expr_typed expressions ordinary ready at_ fn_ reads inside sourceRow gives along edge stood present
    fun h b out acc along taken stood says => rest h b out acc along taken stood fun v holds covers => ?_
  obtain ⟨here, typed⟩ := says v holds covers
  refine ⟨here, fun given => ?_⟩
  obtain ⟨t, given⟩ := Option.isSome_iff_exists.1 given
  have node := node t given
  rw [← State.applyAll_append] at node
  exact (valued_at here node (typed t given)).2

/-- A place of the statement, found: its acts are taken, and it is the storage
they name where the store has one there and the acts `later`, which follow on
the edge, use it. The act after them does. -/
theorem does_place (expressions : ExpressionsTake R src env entryStart m prior)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel, pos, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {p : Tree}
    (inside : Walked fn pos w p) (sourceRow : RowOrigin R src f fn rd pos w p) (place : p.prod = "place") {name : String} {q : PlaceAt}
    (gives : placeActs rd name fuel p = some (acts, q)) (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    {later : List (Act (R.setting src))} (edge : OnEdge R src f st0 (done ++ acts ++ later))
    (uses : q.paths ≠ [] → ∃ act path, path ∈ q.paths ∧ act.place? = some path ∧
      OnEdge R src f st0 (done ++ acts ++ [act]))
    {k : KeyedPlace → Row SourcePt}
    (stood : Stood R src m s f st0 strand (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc done a)
    (rest : ∀ h b out acc, AlongFrom R src m prior s f st0 inputs origin (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      Stood R src m s f st0 strand (k h) acc (done ++ acts) b →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        b.store.placeExists h.place = true → q.InUse (st0.applyAll (done ++ acts)) later →
          q.Reads (st0.applyAll (done ++ acts)) b v h) →
      Does strand.reach Post (RowSite R src origin) (k h) b.store acc) :
    Does strand.reach Post (RowSite R src origin) (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k)
      a.store acc :=
  does_place_near expressions ordinary ready at_ fn_ reads (Nat.le_refl _) inside sourceRow place gives along edge uses stood
    fun h b out acc along taken stood _ => rest h b out acc along taken stood

/-- A write whose act names its place, where the store has one there, and its
content, which has the place's type. What follows is given the act taken by
itself too, over which the values named before it are kept. -/
theorem does_write_taken (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (plain : strand.reach.redirect = []) {act : Act (R.setting src)} {p : Place} {h : Held} {next : Row SourcePt}
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (edge : OnEdge R src f st0 (done ++ [act]))
    (typed : act.WritesTyped (st0.applyAll done))
    (written : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act ∧ WriteStands (st0.applyAll done) v a act)
    (stood : Stood R src m s f st0 strand (.write p h next) acc done a)
    (rest : ∀ b out acc, AlongFrom R src m prior s f st0 inputs origin (done ++ [act]) b out →
      ActsTaken (R.setting src) (st0.applyAll done) [act] a b held out →
      Stood R src m s f st0 strand next acc (done ++ [act]) b → a.store.put p (some h) = some b.store →
      b.place = a.place →
      Does strand.reach Post (RowSite R src origin) next b.store acc) :
    Does strand.reach Post (RowSite R src origin) (.write p h next) a.store acc := by
  have same : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
  have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → RowSite R src origin := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .write, place := p } : Access).defined a.store strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unowned why (RowResult.stuck.inj eq)
  | true =>
    have exists_ : a.store.placeExists p = true := by
      simp only [Access.defined, Bool.and_eq_true] at hd
      exact hd.1.1
    cases hp : a.store.put p (some h) with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · cases eq
      · exact unowned why (RowResult.stuck.inj eq)
    | some store =>
      have move : RowAdvance strand.reach (.write p h next) a.store { kind := .write, place := p }
          (RowEvent.ofWrite { kind := .write, place := p } p h) next store :=
        .write (by rw [same]) hd hp
      obtain ⟨b, out, taken, eqs, placed, left⟩ := writes.takes s f strand ready at_ act (st0.applyAll done) a held acc
        (along.inRow stood.valid.validWith edge) typed p (some h) store (written exists_)
        (fun _ => ⟨_, .inl ⟨_, _, _, _, stood.path, move⟩⟩) hp
      have valid := left store (Or.inl ⟨_, _, _, _, stood.path, move⟩) (keepsReferences_refl _ _ _)
      have rest := rest b out (acc ++ RowEvent.ofWrite { kind := .write, place := p } p h)
        (along.step taken fun _ => placed) taken
        ⟨by rw [eqs]; exact .step stood.path move, by rw [State.applyAll_append]; exact valid.2.1 stood.valid,
          by rw [State.applyAll_append]; exact valid.2.2 stood.entries⟩
        (by rw [eqs]; exact hp) placed
      rw [eqs] at rest
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · exact rest.1 t' events c eq
      · exact rest.2 why eq

/-- The same where nothing is asked of the act by itself. -/
theorem does_write (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (plain : strand.reach.redirect = []) {act : Act (R.setting src)} {p : Place} {h : Held} {next : Row SourcePt}
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (edge : OnEdge R src f st0 (done ++ [act]))
    (typed : act.WritesTyped (st0.applyAll done))
    (written : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act ∧ WriteStands (st0.applyAll done) v a act)
    (stood : Stood R src m s f st0 strand (.write p h next) acc done a)
    (rest : ∀ b out acc, AlongFrom R src m prior s f st0 inputs origin (done ++ [act]) b out →
      Stood R src m s f st0 strand next acc (done ++ [act]) b → a.store.put p (some h) = some b.store →
      b.place = a.place →
      Does strand.reach Post (RowSite R src origin) next b.store acc) :
    Does strand.reach Post (RowSite R src origin) (.write p h next) a.store acc :=
  does_write_taken writes ready at_ plain along edge typed written stood fun b out acc along' _ stood put place =>
    rest b out acc along' stood put place

end Rules

end Way

end FormsProof

end Kernel
