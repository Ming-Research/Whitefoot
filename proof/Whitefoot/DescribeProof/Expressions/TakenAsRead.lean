import Whitefoot.ConcurrencyProof.ReplayChildWrites
import Whitefoot.DescribeProof.Expressions.Atoms
import Whitefoot.DescribeProof.Expressions.MovedTarget
import Whitefoot.DescribeProof.Expressions.Operands
import Whitefoot.DescribeProof.RootTypes.Trees

/-!
# The target of an update, taken by the row and read by its acts (part L8, #2154)

An in-place update that moves its target takes the target's value, where its
acts read it: the target keeps its version until the result replaces it. The
walk of the target is the one of an atom that reads the place, but for its last
access. `takingWalk` walks such an atom: it stands beside an arrival where the
row stands before the same accesses, or before the take that the read is for
(`Seen`). So what the induction over atoms says of a read (`PlacesTo.reads`)
holds of the target the row takes (`target_read`).

What the row takes there is an owned value (`taken_owned`), so after the take
its store still has each reference and each complete value it had elsewhere,
and the row goes on beside the arrival of the read.

Where the row uses `RowParams.measure`, it has no field index for that
step (`measured_stops`). MSR-1 treats a measure declared by a readonly
field as the field itself.
-/

namespace Kernel

/-! ## What the row takes -/

namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a row takes as the target of an in-place update is an owned value. -/
theorem taken_owned (d : RowPart C P Ty) (headers : HeadersMatchTheirStatements d.R)
    (transfers : transfersFollowTailCalls d.R.prog = true) (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) {acc : Access} {value : Option Held}
    (starts : d.row.attempt d.st.reach = .access acc value) (kind : acc.kind = .consume)
    (mark : acc.updateTarget = true) : ∃ w, d.store.get? acc.place = some (.owned w) := by
  obtain ⟨plain, sa, index, matched, held, stores⟩ := d.next starts
  have T : Tries d acc value sa := ⟨starts, plain, matched, held, stores⟩
  have marks := matched
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at marks
  have kind' : sa.kind = .consume := marks.1.1.1.symm.trans kind
  have mark' : sa.updateTarget = true := marks.1.1.2.symm.trans mark
  cases ordinary : d.node.transfers with
  | true =>
    -- a transfer marks nothing
    exfalso
    have mem := List.mem_of_getElem? index
    rw [RowPart.transfer_accesses d ordinary] at mem
    obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp mem
    unfold AttemptsRealized.passAccesses at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · cases mark'
    · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      · rcases mem with rfl | rfl <;> cases mark'
      · subst mem
        cases mark'
      · subst mem
        cases mark'
  | false =>
    obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
      nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
    rw [Nat.zero_add] at inside
    have eq : accs d pre e = left ++ sa :: right := inside
    have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length := count
    obtain ⟨I⟩ := inside_at d headers transfers named states ordinary
      (partBoundariesHold C P Ty d transfers named ordinary) split (by omega)
    have mem : sa ∈ accs d pre e := by rw [eq]; simp
    obtain ⟨p, f, args, ws, rfl⟩ := marked_update (e := e) (c := d.context) (st := d.after pre) (k := pre.length)
      (kw := d.widths) (s := sa) mem kind' mark'
    have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p ::
        args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
      rw [← eq]
      exact (List.append_assoc _ [targetAccess d.context (d.after pre) p] _).symm
    rcases split_append _ _ whole with ⟨r, first⟩ | ⟨l, before, rest⟩
    · have read := resolveAccesses_read (show sa ∈ resolveAccesses d.widths d.context (d.after pre) p by
        rw [first]; simp)
      rw [kind'] at read
      cases read
    · cases l with
      | cons x l =>
        -- no operand's access is marked
        exfalso
        rw [List.cons_append, List.cons.injEq] at rest
        have inside : sa ∈ args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) := by
          rw [rest.2]
          simp
        obtain ⟨y, _, inside⟩ := List.mem_flatMap.mp inside
        have plain := (operand_takes inside (by rw [kind']; simp)).2
        rw [mark'] at plain
        cases plain
      | nil =>
        rw [List.nil_append, List.cons.injEq] at rest
        obtain ⟨rfl, _⟩ := rest
        have ok := RowShares.update_checked (d.clean I.split)
        have quiet : ∀ s ∈ left, s.kind = .read := by
          intro s hs
          rw [before, List.append_nil] at hs
          exact resolveAccesses_read hs
        have U := bare_usable I eq count quiet (FirstEvent.access ok) (no_part ok) (I.typed.2 p List.mem_cons_self)
        exact (U.itself (I.under mem) T.matched T.held (by simp)).2.1

end EventCut

namespace DescribeProof

/-! ## Validity after more accesses -/

section Valid

open OtherSteps

theorem valid_before_more (s o : StrandId) (r : Root) : ∀ (evs : List RowEvent) (t : History),
    (∀ e ∈ evs, ∃ a v, e = .access a v) →
      refValid (Creation.appendEvents t s o (evs.map RowEvent.toEvKind)) r = true → refValid t r = true
  | [], t, _, valid => by rwa [List.map_nil, Creation.append_nil] at valid
  | e :: rest, t, only, valid => by
    obtain ⟨a, v, rfl⟩ := only e List.mem_cons_self
    rw [List.map_cons, Creation.append_cons] at valid
    have quiet : Unbinding (⟨s, RowEvent.toEvKind (.access a v), o, false⟩ : Event) := fun _ _ _ h => by cases h
    exact valid_before (last_unbinding quiet)
      (valid_before_more s o r rest _ (fun e h => only e (List.mem_cons_of_mem _ h)) valid)

/-- An arrival that has the references valid after some records has those valid
after more accesses, which end some. -/
theorem validWith_more {P : Type} {m : Machine P} {s : StrandId} {acc evs : List RowEvent} {σ : StateSetting}
    {act : ActId} {st : State σ} {a : ArrivalAt σ} (only : ∀ e ∈ evs, ∃ x v, e = .access x v)
    (valid : ValidWith m s act acc st a) : ValidWith m s act (acc ++ evs) st a := by
  unfold ValidWith keepsValid at valid ⊢
  refine List.all_eq_true.mpr fun r mem => ?_
  have kept := List.all_eq_true.mp valid r mem
  rw [Bool.or_eq_true, Bool.not_eq_true'] at kept ⊢
  refine kept.imp_left fun ended => Bool.eq_false_iff.mpr fun still => ?_
  rw [Bool.eq_false_iff] at ended
  refine ended ?_
  revert still
  unfold Machine.emit
  split
  · rw [List.map_append]
    show refValid (Creation.appendEvents m.trace s (m.originOf s) (_ ++ _)) _ = true →
      refValid (Creation.appendEvents m.trace s (m.originOf s) _) _ = true
    rw [Creation.append_more]
    exact valid_before_more s _ _ evs _ only
  · exact id

end Valid

/-! ## A place that names a measure -/

section Measured

variable {P : Type} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}

/-- A row that never ends. -/
abbrev NoEnd (row : Row P) : Prop := RowFinishes (fun _ : Control P => False) row

theorem noEnd_operands : OperandRelation (P := P) (P' := P) (fun row _ => NoEnd row) where
  outside := fun why => .outside why
  read := fun p _ _ rest => .read p _ rest
  consume := fun p _ _ _ rest => .consume p _ rest

theorem NoEnd.run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P} (rest : ∀ h, NoEnd (k h)) :
    NoEnd (withRun sub? base lo hi k) :=
  noEnd_operands.run sub? base lo hi k k rest

/-- The rows go on from no place whose last step is a name they have no field
for. -/
theorem last_stops {s : Tree} {o n : Tok} (two : s.kids = [.leaf o, .leaf n]) (none_ : prm.step src s = none) :
    ∀ fuel : Nat,
      (∀ (p : KeyedPlace) (ss : List Tree) (k : KeyedPlace → Row P), ss.getLast? = some s →
        NoEnd (withSteps prm src act scope fuel p ss k)) ∧
      (∀ (h : Held) (s' : Tree) (ss : List Tree) (k : KeyedPlace → Row P), (s' :: ss).getLast? = some s →
        NoEnd (withRangeStep prm src act scope fuel h s' ss k)) ∧
      ∀ (h : Held) (ss : List Tree) (k : KeyedPlace → Row P), ss.getLast? = some s →
        NoEnd (withElement prm src act scope fuel h ss k)
  | 0 => by
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩
    · rw [withSteps]
      exact .outside _
    · rw [withRangeStep]
      exact .outside _
    · rw [withElement]
      exact .outside _
  | fuel + 1 => by
    obtain ⟨steps, range, element⟩ := last_stops two none_ fuel
    refine ⟨fun p ss k last => ?_, fun h s' ss k last => ?_, fun h ss k last => ?_⟩
    · cases ss with
      | nil => cases last
      | cons s' rest =>
        cases rest with
        | nil =>
          obtain rfl : s' = s := Option.some.inj last
          rw [withSteps, two]
          dsimp only
          rw [none_]
          exact .outside _
        | cons s2 more =>
          have last' : (s2 :: more).getLast? = some s := by rwa [List.getLast?_cons_cons] at last
          simp only [withSteps, withSlot]
          repeat' first
            | exact .outside _
            | exact steps _ _ _ last'
            | exact range _ _ _ _ last'
            | exact range _ _ _ _ last
            | exact element _ _ _ last'
            | exact range _ _ _ _ (by rename_i same _; rw [← same]; exact last')
            | exact element _ _ _ (by rename_i same _; rw [← same]; exact last')
            | (refine RowFinishes.read _ _ ?_; intro)
            | (refine RowFinishes.of_withAtom ?_; intro)
            | split
    · cases ss with
      | nil =>
        obtain rfl : s' = s := Option.some.inj last
        have none_ : rangeEnds? s' = none := by
          unfold rangeEnds?
          rw [two]
          rfl
        rw [withRangeStep, none_]
        exact .outside _
      | cons s2 more =>
        have last' : (s2 :: more).getLast? = some s := by rwa [List.getLast?_cons_cons] at last
        rw [withRangeStep]
        split
        · exact RowFinishes.of_withAtom fun lo => RowFinishes.of_withAtom fun hi =>
            NoEnd.run fun run => element _ _ _ last'
        · exact .outside _
    · cases ss with
      | nil => cases last
      | cons s' rest =>
        cases rest with
        | nil =>
          obtain rfl : s' = s := Option.some.inj last
          rw [withElement, two]
          dsimp only
          rw [ite_eq_left (show ((Tree.leaf n).prod != "atom") = true from by
            show (("" : String) != "atom") = true
            decide)]
          exact .outside _
        | cons s2 more =>
          have last' : (s2 :: more).getLast? = some s := by rwa [List.getLast?_cons_cons] at last
          rw [withElement]
          repeat' first
            | exact .outside _
            | exact steps _ _ _ last'
            | (refine RowFinishes.of_withAtom ?_; intro)
            | split

/-- A step read by `RowParams.measure` gives no field to `withPlace`. -/
theorem measured_stops (measures : ∀ s how, prm.measure src s = some how → prm.step src s = none) {p : Tree}
    (some_ : measured? prm src p ≠ none) {fuel : Nat} (k : KeyedPlace → Row P) :
    NoEnd (withPlace prm src act scope fuel p k) := by
  cases fuel with
  | zero =>
    rw [withPlace]
    exact .outside _
  | succ fuel =>
    rw [withPlace]
    split
    · next x steps kids =>
      split
      · obtain ⟨⟨b, how⟩, found⟩ := Option.ne_none_iff_exists'.mp some_
        unfold measured? at found
        obtain ⟨⟨b', s⟩, named, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨how', cell, _⟩ := Option.map_eq_some_iff.mp found
        unfold namedLast? at named
        split at named
        · next s' last =>
          split at named
          · next o n two =>
            cases named
            refine (last_stops two (measures _ _ cell) fuel).1 _ _ _ ?_
            rw [kids] at last
            cases steps with
            | nil =>
              have only : Tree.node "pbase" [.leaf x] = _ := Option.some.inj last
              rw [← only] at two
              simp [Tree.kids] at two
            | cons s2 more => rwa [List.getLast?_cons_cons] at last
          · cases named
        · cases named
      · exact .outside _
    · exact .outside _

/-- A walk that gives a value lets the row end. -/
theorem gives_ends {r : StrandReach} {α : Type} {W : (α → Row P) → Row P} {t t' : Store} {evs : List RowEvent} {x : α}
    (walk : Walks r t W (.gives t' evs x)) (none_ : ∀ k, NoEnd (W k)) : False := by
  have ran := walk (fun _ => .finish (.ret [])) []
  exact own_execRow_finishes r (none_ _) (ran.trans rfl)

end Measured

/-! ## The atom that reads what the row takes -/

/-- The second row makes the accesses of the first, but for its last, a read
where the first takes a target. -/
inductive Seen {P : Type} : Row P → Row P → Prop
  | outside (why : String) : Seen (.outside why) (.outside why)
  | read (p : Place) {k l : Held → Row P} : (∀ h, Seen (k h) (l h)) → Seen (.read p k) (.read p l)
  | consume (p : Place) (mark : Bool) {k l : Held → Row P} : (∀ h, Seen (k h) (l h)) →
      Seen (.consume p k mark) (.consume p l mark)
  | done (row : Row P) : Seen row (.outside "")
  | taken (p : Place) (k : Held → Row P) : Seen (.consume p k true) (.read p fun _ => .outside "")

theorem Seen.operands {P : Type} : OperandRelation (P := P) (P' := P) Seen where
  outside := .outside
  read := fun p _ _ rest => .read p rest
  consume := fun p _ _ mark rest => .consume p mark rest

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt}

/-- What a row takes as an update's target is no reference. -/
theorem row_takes_owned (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) {p : Place} {k : Held → Row SourcePt} {u : Store}
    {acc : List RowEvent} (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.consume p k true) u acc) {x : Held}
    (there : u.get? (p.redirectBy strand.reach.redirect) = some x) : x.targets = none := by
  obtain ⟨good, run⟩ := row_runs h free reach ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  obtain ⟨v, owned⟩ := EventCut.taken_owned
    (RowPart.ofPrefix good (h.ownership.attempts free) run point body atNode state path)
    (h.ownership.headers free) h.ownership.transfers h.ownership.named h.ownership.states
    (acc := { kind := .consume, place := p.redirectBy strand.reach.redirect, updateTarget := true }) (value := none)
    rfl rfl rfl
  have owned : u.get? (p.redirectBy strand.reach.redirect) = some (.owned v) := owned
  rw [there] at owned
  obtain rfl := Option.some.inj owned
  rfl

/-- A row takes a value where its store admits it. -/
theorem take_defined {P : Type} {r : StrandReach} {p : Place} {k : Held → Row P} {mark : Bool} {t t' : Store}
    {a : Access} {added : List RowEvent} {next : Row P} (step : RowAdvance r (.consume p k mark) t a added next t') :
    ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } : Access).defined t
      r.writeHolding = true := by
  cases step with
  | consume is defined _ _ => exact is ▸ defined

/-- Where a row takes a value, a read finds it. -/
theorem read_where_takes {P : Type} {r : StrandReach} {p : Place} {k : Held → Row P} {mark : Bool} {t t' : Store}
    {a : Access} {added : List RowEvent} {next : Row P} {x : Held}
    (step : RowAdvance r (.consume p k mark) t a added next t') (there : t.get? (p.redirectBy r.redirect) = some x) :
    Walks (Q := P) r t (fun k => .read p k)
      (.gives t [.access { kind := .read, place := p.redirectBy r.redirect } none] x) := by
  have ok : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined t r.holding = true := by
    have defined := take_defined step
    unfold Access.defined at defined ⊢
    simp only [Bool.and_eq_true] at defined ⊢
    refine ⟨⟨defined.1.1, defined.1.2⟩, ?_⟩
    have admits := defined.2
    unfold Access.admitted at admits ⊢
    dsimp only at admits ⊢
    generalize (p.redirectBy r.redirect).root = root at admits ⊢
    cases root with
    | state o =>
      exact List.contains_iff_mem.mpr (ChildWrites.writeHolding_sub (List.contains_iff_mem.mp admits))
    | word o => exact absurd (show false = true from admits) (by decide)
    | _ => rfl
  intro k' acc
  simp [execRow, ok, there]

/-- The walk of an atom beside a row stands at an arrival of its acts: the row
comes to stand before the same accesses, or before the take the atom's last read
is for, or the atom has been read. -/
structure TakingAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (strand : Strand SourcePt) (row : Row SourcePt) (acc : List RowEvent) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) : Prop where
  valid : ValidWith m s f.readAct acc st a
  row : row = .outside "" ∨ ∃ real, Seen real row ∧ RowAt R src m s f strand True real acc st a

/-- The walk of an atom that reads the target a row takes. -/
def takingWalk (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (writes : WritesTake R src env start m prior) :
    Walking (R.setting src) SourcePt f.readAct True where
  Ends := fun t W e => Walks strand.reach t W e
  Stands := TakingAt R src m s f strand
  Left := fun acc evs st a st1 a1 => ValidOn m s f.readAct acc evs st a st1 a1
  Edge := EdgeOf R src m prior s f
  where_ := fun p => p.redirectBy strand.reach.redirect
  here := (rowWalking h free reach ready found plain writes True).here
  outside := (rowWalking h free reach ready found plain writes True).outside
  bind := (rowWalking h free reach ready found plain writes True).bind
  bind_stops := (rowWalking h free reach ready found plain writes True).bind_stops
  stands_kept := fun row roots => ⟨validWith_kept row.valid roots,
    row.row.imp_right fun ⟨real, seen, at_⟩ => ⟨real, seen, at_.stands, validWith_kept at_.valid roots⟩⟩
  left_kept := fun row roots => validOn_reads (fun _ mem => by cases mem) row.valid roots rfl
  left_after := validOn_after
  edge_after := EdgeOf.after
  edge_first := EdgeOf.first
  own := (rowWalking h free reach ready found plain writes True).own
  read := by
    intro p k acc st a row
    obtain ⟨real, seen, at_⟩ := row.row.resolve_left fun eq => by cases eq
    cases seen with
    | read _ rest =>
      rcases (rowWalking h free reach ready found plain writes True).read at_ with
        stop | ⟨evs, x, y, there, walk, alike, next, left, valid⟩
      · exact .inl stop
      · exact .inr ⟨evs, x, y, there, walk, alike, ⟨next.valid, .inr ⟨_, rest y, next⟩⟩, left, valid⟩
    | taken _ real =>
      obtain ⟨u, path, _, same⟩ := at_.stands
      obtain rfl := same trivial
      obtain ⟨x, t, there, _, step⟩ := row_consumes h free reach ready found path
      have owned := row_takes_owned h free reach ready found path there
      have reads : ∀ e ∈ [RowEvent.access { kind := .read, place := p.redirectBy strand.reach.redirect } none],
          e.IsRead := fun e mem => by
        rw [List.mem_singleton] at mem
        subst mem
        rfl
      refine .inr ⟨_, x, x, there, read_where_takes step there, .refl x,
        ⟨(validWith_reads reads).mpr at_.valid, .inl rfl⟩, fun st1 roots => validOn_reads reads row.valid roots rfl,
        fun root below where_ _ place => ?_⟩
      have where_ : p.redirectBy strand.reach.redirect = _ := where_
      rw [where_] at there
      unfold holderValid
      rw [place, Option.all_some]
      cases now : a.store.get? (Place.binding f.readAct root) with
      | none => rfl
      | some other =>
        have none_ : other.targets = none := by
          cases below with
          | nil =>
            obtain rfl := Option.some.inj (now.symm.trans there)
            exact owned
          | cons i rest =>
            have now : a.store.root? (.binding f.readAct root) = some other := now
            cases other with
            | owned _ => rfl
            | _ => simp [Store.get?, now] at there
        rw [Option.all_some, Bool.or_eq_true]
        exact .inl (by rw [none_]; rfl)
  consume := by
    intro p k acc st a row
    obtain ⟨real, seen, at_⟩ := row.row.resolve_left fun eq => by cases eq
    cases seen with
    | consume _ _ rest =>
      rcases (rowWalking h free reach ready found plain writes True).consume at_ with
        stop | ⟨evs, x, y, t, there, walk, alike, valid, makes⟩
      · exact .inl stop
      · refine .inr ⟨evs, x, y, t, there, walk, alike, valid, fun st1 held taken roots edge typed written => ?_⟩
        obtain ⟨b, out, acts, store, left, stands⟩ := makes st1 held taken roots edge typed written
        exact ⟨b, out, acts, store, left, stands.valid, .inr ⟨_, rest y, stands⟩⟩

variable {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- At the last access both ways of passing the old value perform the
same read for the acts. A move also empties the target in the row. -/
private theorem target_step (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {moves : Bool} {p : Place} {k : Held → Row SourcePt} {u : Store} {acc : List RowEvent}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (if moves then .consume p k true else .read p k) u acc) :
    ∃ y t a v, Walks (Q := SourcePt) strand.reach u (fun k => .read p k)
        (.gives u [.access { kind := .read, place := p.redirectBy strand.reach.redirect } none] y) ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (k y) t (acc ++ [.access a v]) ∧
      KeepsComplete t u ∧ (u = t ∨ Took p (acc ++ [.access a v]) ∧ SameOff p u t) := by
  cases moves with
  | false =>
    obtain ⟨added, next, t, step⟩ : ∃ added next t, RowAdvance strand.reach (.read p k) u
        { kind := .read, place := p.redirectBy strand.reach.redirect } added next t :=
      row_goes h free reach ready found (row := .read p k) path
    cases step with
    | read _ defined holds =>
      refine ⟨_, u, _, none, ?_, .step path (.read rfl defined holds), FormsProof.keepsComplete_refl _, .inl rfl⟩
      intro k' acc'
      simp [execRow, defined, holds]
  | true =>
    have path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.consume p k true) u acc := path
    obtain ⟨y, t, there, put, step⟩ := row_consumes h free reach ready found path
    have owned := row_takes_owned h free reach ready found path there
    refine ⟨y, t, _, some y, read_where_takes step there, .step path step,
      KeepsComplete.of_consume put fun v get => ?_, .inr ⟨?_, ?_⟩⟩
    · obtain rfl := Option.some.inj (there.symm.trans get)
      exact owned
    · unfold Took
      rw [RowEvent.accesses_append]
      refine ⟨{ kind := .consume, place := p.redirectBy strand.reach.redirect, updateTarget := true },
        List.mem_append_right _ List.mem_cons_self, rfl, rfl, ?_⟩
      change p.redirectBy strand.reach.redirect = p
      rw [plain]
      rfl
    · have eq : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
      rw [eq] at put
      exact SameOff.of_put put

/-- A row stops while finding the target, or passes the value its read
names. The remaining row starts at a cut that records whether it took the
target and how its store compares to the arrival's. -/
theorem target_read {h : DescribePremises w permits src env start received}
    {free : RaceFreeRuns (R.started src start received) env}
    {reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m}
    {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
    {writes : WritesTake R src env start m prior}
    (reads : ∀ n, PlacesTo (takingWalk h free reach ready found plain writes) fn rd q written n) {fuel fuel' : Nat}
    {p : Tree} (is : p.prod = "place") (unmeasured : measured? (R.params src) (R.source src) p = none)
    (typed : (q, written (placeExpr p)) ∈ typedExprs fn) {name x : String} {acts : List (Act (R.setting src))}
    (gives : atomActs rd name fuel' (.node "atom" [p]) = some (acts, x)) {later : List (Act (R.setting src))}
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
    (edge : EdgeOf R src m prior s f (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    {enter : Place → Held → Row SourcePt} {moves : Bool}
    (row : RowAt R src m s f strand True (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z =>
      if moves then .consume z.place (enter z.place) true else .read z.place (enter z.place)) acc st b) :
    (∃ why, Walks (Q := SourcePt) strand.reach b.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) (.stops why) ∧
      WalkTaken (α := Held) st acts b held (fun _ _ => True) (fun _ _ _ => True) [] (.stops why)) ∨
    ∃ (own : List RowEvent) (p' : Place) (y : Held) (t : Store) (b1 : ArrivalAt (R.setting src))
        (out : SValuation → Prop),
      ActsTaken (R.setting src) st acts b b1 held out ∧
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b1 v →
        StandsFor rd (st.applyAll acts) (placeExpr p) x v y) ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (enter p' y) t own ∧
      (b1.store = t ∨ Took p' own ∧ SameOff p' b1.store t) ∧
      RowAt R src m s f strand False (enter p' y) own (st.applyAll acts) b1 := by
  obtain ⟨ps, rfl⟩ := RootTypes.node_of is (by decide)
  have walkEq : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      (.node "atom" [.node "place" ps]) : (Held → Row SourcePt) → Row SourcePt) = fun k =>
        withPlace (R.params src) (R.source src) f.readAct rd.names fuel (.node "place" ps) fun z => .read z.place k :=
    funext fun k => withAtom_place rfl unmeasured k
  have here := (reads (fuel + 1)).reads (fuel + 1) (Nat.le_refl _) _ rfl typed fuel' name acts x gives later st b held acc
    (fun _ => .outside "") edge placed (by
      rw [walkEq]
      refine ⟨row.valid, .inr ⟨_, ?_, row⟩⟩
      refine (Seen.operands.operands _ _ _ _ _).2.1 _ _ _ fun z => ?_
      cases moves
      · exact .read _ fun _ => .done _
      · exact .taken z.place (enter z.place))
  have here := here.resolve_left fun missing => missing.1 rfl
  rw [walkEq] at here
  have asWalk : ∀ {e : WalkEnd Held} {W : (Held → Row SourcePt) → Row SourcePt},
      (takingWalk h free reach ready found plain writes).Ends b.store W e → Walks strand.reach b.store W e :=
    fun walk => walk
  obtain ⟨u, path, _, same⟩ := row.stands
  obtain rfl := same trivial
  obtain ⟨fin, one, pass⟩ := FormsProof.ends_place (P := SourcePt) (r := strand.reach) (R.params src)
    (R.source src) f.readAct rd.names fuel (.node "place" ps) b.store
  cases fin with
  | stops why =>
    have whole := Walks.bind_stops (V := fun (z : KeyedPlace) (k : Held → Row SourcePt) => .read z.place k) one
    cases here with
    | stops why' walk undefined =>
      have walk := asWalk walk
      cases Walks.unique walk whole
      exact .inl ⟨_, one, undefined⟩
    | gives _ _ _ _ _ walk _ _ _ _ _ =>
      have walk := asWalk walk
      cases Walks.unique walk whole
  | gives s1 evs z =>
    have path := FormsProof.prefix_after path (pass _)
    obtain ⟨y, t, a, v, read, rest, keeps, off⟩ :=
      target_step h free reach ready found plain (moves := moves) (p := z.place) (k := enter z.place) path
    have whole := Walks.bind (V := fun (z : KeyedPlace) (k : Held → Row SourcePt) => .read z.place k) one read
    cases here with
    | stops _ walk _ =>
      have walk := asWalk walk
      exact absurd (Walks.unique walk whole) (by simp [WalkEnd.after])
    | gives events y' _ b1 out walk taken left value _ _ =>
      have walk := asWalk walk
      have left : ValidOn m s f.readAct acc events st b (st.applyAll acts) b1 := left
      have ends := Walks.unique walk whole
      simp only [WalkEnd.after, WalkEnd.gives.injEq] at ends
      obtain ⟨rfl, rfl, rfl⟩ := ends
      refine .inr ⟨_, z.place, _, t, b1, out, taken, value, rest, off, ⟨t, rest, keeps, False.elim⟩, ?_⟩
      have valid := left.1
      rw [← List.append_assoc] at valid
      refine validWith_more (fun e mem => ⟨_, _, List.mem_singleton.mp mem⟩)
        ((validWith_reads fun e mem => ?_).mp valid)
      rw [List.mem_singleton] at mem
      subst mem
      rfl

end Rows

end DescribeProof
end Kernel
