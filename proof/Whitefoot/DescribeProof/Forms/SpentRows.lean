module

public import Whitefoot.DescribeProof.Forms.BoundRoots
public import Whitefoot.DescribeProof.Forms.SecondOperands
public import Whitefoot.DescribeProof.Forms.SecondValues

/-!
# A second row leaves its held bindings unselected (part L8, #2122)

The second row of a part move evaluates one expression, writes what it gives,
and lets the bindings that held the operands leave. A compound expression
gives an owned value, so nothing the row records after the consumption binds a
reference. A single atom may be a borrow whose offset is a held value. Then the
row writes the reference it formed (`ClosesOff`), and `spent_by_write` puts its
places at bindings that still hold values.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

/-! ## What the parts of the row record -/

section Records

variable {P : Type} {r : StrandReach} {s t : Store} {acc events : List RowEvent} {c : Control P}

theorem read_move {p : Place} {k : Held → Row P} (ran : execRow r (.read p k) s acc = .ok t events c) :
    ∃ a h, a.kind = .read ∧ RowAdvance r (.read p k) s a [.access a none] (k h) s ∧
      execRow r (k h) s (acc ++ [.access a none]) = .ok t events c := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i hd hg
    exact ⟨_, _, rfl, .read rfl hd hg, ran⟩
  · cases ran

theorem consume_move {p : Place} {k : Held → Row P} {mark : Bool}
    (ran : execRow r (.consume p k mark) s acc = .ok t events c) :
    ∃ a h v s', a.kind = .consume ∧ RowAdvance r (.consume p k mark) s a [.access a v] (k h) s' ∧
      execRow r (k h) s' (acc ++ [.access a v]) = .ok t events c := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i hd hg hp
    exact ⟨_, _, _, _, rfl, .consume rfl hd hg hp, ran⟩
  · cases ran

theorem write_move {p : Place} {v : Held} {next : Row P} (straight : r.redirect = [])
    (ran : execRow r (.write p v next) s acc = .ok t events c) :
    ∃ s', RowAdvance r (.write p v next) s { kind := .write, place := p }
        (RowEvent.ofWrite { kind := .write, place := p } p v) next s' ∧
      execRow r next s' (acc ++ RowEvent.ofWrite { kind := .write, place := p } p v) = .ok t events c := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i hd hp
    rw [straight] at hd hp ran
    exact ⟨_, .write (by rw [straight]; rfl) hd hp, ran⟩
  · cases ran

variable (r) in
/-- However the row runs from here, it writes nothing. -/
def Dry (row : Row P) : Prop := ∀ s acc t events c, execRow r row s acc = .ok t events c →
  ∃ more, events = acc ++ more ∧ ∀ a v, RowEvent.access a v ∈ more → a.kind ≠ .write

theorem dry_finish (c : Control P) : Dry r (.finish c) := by
  intro s acc t events c' ran
  rw [execRow] at ran
  injection ran with _ same _
  exact ⟨[], by rw [List.append_nil, same], fun _ _ mem => absurd mem List.not_mem_nil⟩

theorem dry_operands : OperandRelation (fun (row _ : Row P) => Dry r row) where
  outside why := fun s acc t events c ran => absurd ran (stops_outside why s acc t events c)
  read := by
    intro p k _ next s acc t events c ran
    obtain ⟨a, h, kind, _, rest⟩ := read_move ran
    obtain ⟨more, eq, dry⟩ := next h _ _ _ _ _ rest
    refine ⟨.access a none :: more, by rw [eq, List.append_assoc]; rfl, fun b v mem => ?_⟩
    rcases List.mem_cons.1 mem with is | mem
    · injection is with is _
      rw [is, kind]
      decide
    · exact dry b v mem
  consume := by
    intro p k _ mark next s acc t events c ran
    obtain ⟨a, h, w, s', kind, _, rest⟩ := consume_move ran
    obtain ⟨more, eq, dry⟩ := next h _ _ _ _ _ rest
    refine ⟨.access a w :: more, by rw [eq, List.append_assoc]; rfl, fun b v mem => ?_⟩
    rcases List.mem_cons.1 mem with is | mem
    · injection is with is _
      rw [is, kind]
      decide
    · exact dry b v mem

end Records

/-! ## The end of a row -/

section Ends

variable {P : Type} {r : StrandReach} {X : Root}

variable (r X) in
/-- However the row runs from here, its last access is a write, after which it
ends in a control that writes nothing more. Before it the row writes only to
other roots than `X`, and references only to machine names. -/
def ClosesOff (row : Row P) : Prop := ∀ u acc t events c, execRow r row u acc = .ok t events c →
  ∃ q v ctl u' more, RowPrefix r row u (.write q v (.finish ctl)) u' more ∧
    (∀ {Ty : Type} (n : Node Ty), ctl.waitingBinder n = []) ∧ ctl.pendingDest = [] ∧ ∀ ev ∈ more, KeepsOff X ev

/-- What a row does after its last write. -/
def LeavesRow (next : Row P) : Prop :=
  (∃ why, next = .outside why) ∨ ∃ ctl, next = .finish ctl ∧
    (∀ {Ty : Type} (n : Node Ty), ctl.waitingBinder n = []) ∧ ctl.pendingDest = []

theorem leaves_edge {prm : RowParams} {fn : SourceFn} {act : ActId} {pos : SPos} {phase : Nat}
    {established : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {own : List String} :
    LeavesRow (edge (fun q _ => q) prm posInfo fn act pos phase established target first own) := by
  unfold edge
  split
  · exact .inl ⟨_, rfl⟩
  · dsimp only
    split <;> exact .inr ⟨_, rfl, fun _ => rfl, rfl⟩

theorem closes_write (straight : r.redirect = []) {q : Place} {v : Held} {next : Row P} (leaves : LeavesRow next) :
    ClosesOff r X (.write q v next) := by
  intro u acc t events c ran
  rcases leaves with ⟨why, rfl⟩ | ⟨ctl, rfl, ordinary, holes⟩
  · obtain ⟨s', _, rest⟩ := write_move straight ran
    exact absurd rest (stops_outside why _ _ _ _ _)
  · exact ⟨q, v, ctl, u, [], .entry, ordinary, holes, fun _ mem => absurd mem List.not_mem_nil⟩

theorem closes_operands : OperandRelation (fun (row _ : Row P) => ClosesOff r X row) where
  outside why := fun u acc t events c ran => absurd ran (stops_outside why u acc t events c)
  read := by
    intro p k _ next u acc t events c ran
    obtain ⟨a, h, kind, move, rest⟩ := read_move ran
    obtain ⟨q, v, ctl, u', more, path, ordinary, holes, aside⟩ := next h _ _ _ _ _ rest
    refine ⟨q, v, ctl, u', [.access a none] ++ more, prefix_after (prefix_one move) path, ordinary, holes,
      fun ev mem => ?_⟩
    rcases List.mem_append.1 mem with here | later
    · rw [List.mem_singleton.1 here]
      intro written
      rw [kind] at written
      cases written
    · exact aside ev later
  consume := by
    intro p k _ mark next u acc t events c ran
    obtain ⟨a, h, w, s', kind, move, rest⟩ := consume_move ran
    obtain ⟨q, v, ctl, u', more, path, ordinary, holes, aside⟩ := next h _ _ _ _ _ rest
    refine ⟨q, v, ctl, u', [.access a w] ++ more, prefix_after (prefix_one move) path, ordinary, holes,
      fun ev mem => ?_⟩
    rcases List.mem_append.1 mem with here | later
    · rw [List.mem_singleton.1 here]
      intro written
      rw [kind] at written
      cases written
    · exact aside ev later

/-- A value kept in a machine binding on the way. -/
theorem closes_temporary (straight : r.redirect = []) {act : ActId} {n : String} (machine : machineName n = true)
    (apart : Root.binding act n ≠ X) {v : Held} {next : Row P} (closes : ClosesOff r X next) :
    ClosesOff r X (.write (.binding act n) v next) := by
  intro u acc t events c ran
  obtain ⟨s', move, rest⟩ := write_move straight ran
  obtain ⟨q, w, ctl, u', more, path, ordinary, holes, aside⟩ := closes _ _ _ _ _ rest
  refine ⟨q, w, ctl, u', _, prefix_after (prefix_one move) path, ordinary, holes, fun ev mem => ?_⟩
  rcases List.mem_append.1 mem with here | later
  · rcases ofWrite_mem here with rfl | ⟨ts, rfl⟩
    · exact fun _ => apart
    · exact ⟨act, n, rfl, machine⟩
  · exact aside ev later

end Ends

/-! ## The value of the row -/

section Spent

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {f : Frame SourcePt}
  {strand : Strand SourcePt} {s : StrandId} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {k : Held → Row SourcePt} {y : String} {t : Store}
  {events : List RowEvent} {c : Control SourcePt}

/-- Of a walk that consumes a whole binding and writes nothing, followed by a
row that closes with a write, no valid reference goes into the binding. -/
theorem spent_walk (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {W : (Held → Row SourcePt) → Row SourcePt} (walks : Ends strand.reach W)
    (spends : ∀ ctl, Spends strand.reach (.binding f.readAct y) (W fun _ => .finish ctl))
    (dry : ∀ ctl, Dry strand.reach (W fun _ => .finish ctl))
    (closes : ∀ h, ClosesOff strand.reach (.binding f.readAct y) (k h))
    (row : Code.rowAt (R.code src) f.point f.act = W k)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c) :
    Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y) := by
  obtain ⟨fin, walk, pass⟩ := walks m.store
  have ran' := ran
  rw [row] at ran'
  cases fin with
  | stops why =>
    have walk : ∀ k acc, execRow strand.reach (W k) m.store acc = .stuck why := walk
    rw [walk] at ran'
    cases ran'
  | gives u records x =>
    have walk : ∀ k acc, execRow strand.reach (W k) m.store acc = execRow strand.reach (k x) u (acc ++ records) := walk
    have pass : ∀ k, RowPrefix strand.reach (W k) m.store (k x) u records := pass
    rw [walk, List.nil_append] at ran'
    obtain ⟨q, v, ctl, u', more, path, ordinary, holes, aside⟩ := closes x _ _ _ _ _ ran'
    have alone : execRow strand.reach (W fun _ => .finish ctl) m.store [] = .ok u records ctl := by
      rw [walk, List.nil_append]
      rfl
    obtain ⟨pre, z, after, split, silent⟩ := spends ctl _ _ _ _ _ alone
    obtain ⟨all, same, none_⟩ := dry ctl _ _ _ _ _ alone
    rw [List.nil_append] at same
    subst same
    have whole := prefix_after (pass k) path
    rw [← row] at whole
    refine spent_by_write h free reach ready found plain whole ran ordinary holes (pre := pre) (more := after ++ more)
      (a := { kind := .consume, place := .binding f.readAct y }) (z := z) (by rw [split]; simp) rfl rfl rfl ?_ ?_
    · intro b z' mem written
      rcases List.mem_append.1 mem with early | late
      · exact absurd written (none_ b z' early)
      · exact aside _ late written
    · intro ev mem
      rcases List.mem_append.1 mem with early | late
      · cases ev with
        | access b z' =>
          intro written
          exact absurd written (none_ b z' (by rw [split]; simp [early]))
        | refBind _ _ _ => exact (silent _ early trivial).elim
      · exact aside ev late

/-- **A row that evaluates an expression over a held binding and closes with a
write leaves no valid reference into the binding.** -/
theorem spent_expression (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {names : List (String × String)} {fuel : Nat} {value : Tree} {x : String} (there : names.lookup x = some y)
    (used : ∃ a ∈ operandsOf value, UsesSlot x a)
    (noExchange : ∀ ck, value.kids = [.node "call" ck] →
      resolveCall (R.params src) (R.source src) (.node "call" ck) ≠ .exchange)
    (quiet : ∀ v, Quiet strand.reach (k (.owned v)))
    (closes : ∀ h, ClosesOff strand.reach (.binding f.readAct y) (k h))
    (row : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct names fuel value k)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c) :
    Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y) := by
  by_cases single : ∃ ak, value.kids = [.node "atom" ak]
  · obtain ⟨ak, kids⟩ := single
    have one : withExpr (R.params src) (R.source src) f.readAct names fuel value k =
        withAtom (R.params src) (R.source src) f.readAct names fuel (.node "atom" ak) k := by
      simp only [withExpr, kids]
    have operands : operandsOf value = [.node "atom" ak] := by
      simp only [operandsOf, kids]
    rw [operands] at used
    obtain ⟨a, mem, uses⟩ := used
    rw [List.mem_singleton.1 mem] at uses
    exact spent_walk h free reach ready found plain
      (ends_atom (R.params src) (R.source src) f.readAct names fuel (.node "atom" ak))
      (fun ctl => spends_slot plain there uses fun _ => quiet_finish ctl)
      (fun ctl => (dry_operands.operands (R.params src) (R.source src) f.readAct names fuel).1 _ _
        (fun _ => .outside "") fun _ => dry_finish ctl)
      closes (row.trans one) ran
  · have spends : Spends strand.reach (.binding f.readAct y)
        (withExpr (R.params src) (R.source src) f.readAct names fuel value k) :=
      spends_expression plain there used noExchange quiet fun ak kids => absurd ⟨ak, kids⟩ single
    rw [row] at ran
    obtain ⟨pre, z, more, rfl, silent⟩ := spends _ _ _ _ _ ran
    exact unselected_emit (ExitHistory.recording (row_runs (h.runsAt free reach) ready found).1) rfl rfl rfl rfl silent

end Spent

/-! ## The expression of the second row -/

/-- The statement over the held values has one expression, which moves each of
them and exchanges nothing. -/
theorem second_value {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {result : List (Act σ) × String}
    {s e : Tree} {scope : List (String × String)} {move : PartMove}
    (moves : partMove? scope s = some move) (kids : RowKids e s) (W : DescribeProof.RootTypes.Written e)
    (gives : exprActs prm sp src rd truth fuel tag ((rowExprs move.stmt).headD e) = some result) :
    (∀ z ∈ move.held, ∃ a ∈ operandsOf ((rowExprs move.stmt).headD e), UsesSlot z.1 a) ∧
    ∀ ck, ((rowExprs move.stmt).headD e).kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) ≠ .exchange := by
  refine ⟨second_operands moves kids W, fun ck call => ?_⟩
  obtain ⟨ops, shape, _⟩ := second_uses_slots moves kids.rows W
  have moved : RowKids (withOperands e ops) move.stmt := by
    rw [shape]
    refine kids.moved W.prod fun c eq => ?_
    rw [eq]
    exact withOperands_one c ops
  refine second_no_exchange moves kids W ?_ gives call
  rw [moved.rows]
  exact List.mem_singleton.2 rfl

end Kernel.FormsProof
